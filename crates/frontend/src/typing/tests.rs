use crate::*;

/// The implicitly imported CORE module (defines `to_string` and the `+ - * / %`
/// operator overloads). Injected so a test using arithmetic resolves it, as the
/// driver does for every real program.
const CORE_SRC: &str = include_str!("../../../../library/CORE.ares");

/// Infer the type of a single global `x`, rendered as a string. CORE is parsed
/// and imported first (so arithmetic and other CORE names resolve), as the driver
/// does for every real program.
fn type_of(src: &str, name: &'static str) -> String {
    with_checker(src, |checker, prog| {
        checker.set_inferred(name);
        let results = checker
            .check_program(prog)
            .unwrap_or_else(|e| panic!("{}", e.render(src, "test.ares")));
        let ty = results
            .iter()
            .find(|(n, _)| *n == name)
            .expect("name present")
            .1;
        checker.show(ty)
    })
}

/// Parse `src` after CORE and run `f` on a checker that imports CORE, as the
/// driver sets one up for every real program.
fn with_checker<R>(src: &str, f: impl FnOnce(&mut Checker, &Program) -> R) -> R {
    let (ast, core) = crate::parse_into(Ast::new(), CORE_SRC).expect("parse CORE");
    let (ast, prog) = crate::parse_into(ast, src).expect("parse");
    let types = std::rc::Rc::new(crate::Types::new());
    let mut core_checker = Checker::new(&ast, types.clone());
    core_checker.check_program(&core).expect("check CORE");
    let mut checker = Checker::new(&ast, types.clone());
    checker.import_from(&core_checker);
    f(&mut checker, &prog)
}

fn errors(src: &str) -> String {
    with_checker(src, |checker, prog| match checker.check_program(prog) {
        Ok(_) => String::new(),
        Err(e) => format!("{e}"),
    })
}

/// Like [`errors`], but rendered with a caret against `src`, so a test can
/// assert where the diagnostic points.
fn rendered_errors(src: &str) -> String {
    with_checker(src, |checker, prog| match checker.check_program(prog) {
        Ok(_) => String::new(),
        Err(e) => e.render(src, "test.ares"),
    })
}

#[test]
fn declaration_errors_carry_a_location() {
    // These are raised outside the `infer`/`check` frames that fill a span, so
    // each one has to supply its own; without it they all caret `1:1`, blaming
    // the `@mod` line for an error somewhere else entirely.
    let cases = [
        // a field declared twice
        "$ @mod M
$ P : @Type = @struct a: @Int, a: @Int,
$ x : @Int = 1",
        // a variant declared twice
        "$ @mod M
$ U : @Type = @union A: @Int, A: @Str,
$ x : @Int = 1",
        // an undeclared type parameter
        "$ @mod M
$ P : @Type = @struct v: a,
$ x : @Int = 1",
        // one name defined twice
        "$ @mod M
$ f : @Int = 1
$ f : @Int = 2",
        // a C-repr field that has no C representation
        "$ @mod M
$ P : @Type = @struct @extern \"C\" v: List @Int,
$ x : @Int = 1",
        // a C-repr struct that contains itself by value
        "$ @mod M
$ P : @Type = @struct @extern \"C\" v: P,
$ x : @Int = 1",
        // a blessed interface declared outside CORE
        "$ @mod M
$ @IRange : (a: @Type) -> (b: @Type) -> @Class = @struct range: a -> a -> b,
$ x : @Int = 1",
    ];
    for src in cases {
        let text = rendered_errors(src);
        assert!(!text.is_empty(), "expected an error for {src:?}");
        assert!(
            text.contains("--> test.ares:2:") || text.contains("--> test.ares:3:"),
            "the error should caret the declaration, not the module header:\n{text}"
        );
    }
}

#[test]
fn undeclared_type_param_is_error() {
    // Parameters are mandatory: a free tyvar with no declared list is rejected.
    let e = errors("$ @mod M\n$ Box : @Type = @struct val: t\n$ x : @Int = 0");
    assert!(e.contains("declares no type parameters"), "{e}");
}

#[test]
fn parameterized_alias_expands() {
    // `MapInt` fixes the key to @Int, so `MapInt Bool` elaborates to `Map @Int Bool`.
    let src = "$ @mod M\n\
               $ Map : (k: @Type) -> (v: @Type) -> @Type = @struct key: k, val: v\n\
               $ MapInt : @Type -> @Type = \\v => Map @Int v\n\
               $ m : MapInt Bool = .{ .key = 1, .val = true }";
    assert_eq!(type_of(src, "m"), "Map @Int Bool");
}

#[test]
fn a_mismatch_shows_the_aliases_written() {
    let src = "$ @mod M\n\
               $ Pair : @Type -> @Type = \\a => {a, a}\n\
               $ Matrix : @Nat -> @Nat -> @Type -> @Type = \\m n t => @Tensor m (@Tensor n t)\n\
               $ swap : Pair @Int -> Pair @Int = \\{a, b} => {b, a}\n\
               $ bad : Pair @Int -> @Str = \\p => p\n";
    assert!(errors(src).contains("expected @Str, found Pair @Int"), "{}", errors(src));
    let src = "$ @mod M\n\
               $ Matrix : @Nat -> @Nat -> @Type -> @Type = \\m n t => @Tensor m (@Tensor n t)\n\
               $ flip : Matrix 2 3 @Int -> Matrix 3 2 @Int = \\x => x\n";
    let e = rendered_errors(src);
    assert!(e.contains("expected type `Matrix 3 2 @Int`") && e.contains("found type `Matrix 2 3 @Int`"), "{e}");
}

#[test]
fn monomorphic_arithmetic() {
    assert_eq!(type_of("$ @mod M\n$ x = 1 + 2", "x"), "@Int");
}

#[test]
fn identity_is_polymorphic() {
    // The classic let-generalization test: `id` gets `forall a. a -> a`.
    assert_eq!(type_of("$ @mod M\n$ id = \\x => x", "id"), "a -> a");
}

#[test]
fn polymorphic_id_used_at_two_types() {
    // Using a generalized `id` at @Int and @Str must not conflict.
    let src = "$ @mod M\n\
                   $ id : &{a: @Type} -> a -> a = \\x => x\n\
                   $ pair : {@Int, @Str} = let a = id 1 in let b = id \"s\" in {a, b}";
    assert_eq!(type_of(src, "pair"), "{@Int, @Str}");
}

#[test]
fn a_local_let_is_not_generalized() {
    // See Note [Local lets are monomorphic].
    let src = "$ @mod M\n\
               $ pair : {@Int, @Str} = let id = \\x => x in {id 1, id \"s\"}";
    assert!(errors(src).contains("expected @Int, found @Str"), "{}", errors(src));
}

#[test]
fn function_application_and_arrows() {
    let src = "$ @mod M\n$ apply : &{a: @Type, b: @Type} -> (a -> b) -> a -> b = \\f x => f x";
    // `(A -> B) -> A -> B`.
    assert_eq!(type_of(src, "apply"), "(a -> b) -> a -> b");
}

#[test]
fn if_unifies_branches_and_condition() {
    assert_eq!(
        type_of("$ @mod M\n$ f = \\n => if n == 0 => 1 else n", "f"),
        "@Int -> @Int"
    );
}

#[test]
fn recursion_through_predeclared_globals() {
    let src = "$ @mod M\n$ fib : @Int -> @Int = \\n => if n == 0 => 0 else fib (n - 1) + fib (n - 2)";
    assert_eq!(type_of(src, "fib"), "@Int -> @Int");
}

#[test]
fn tuples_and_lists() {
    assert_eq!(type_of("$ @mod M\n$ p = {1, \"a\"}", "p"), "{@Int, @Str}");
    assert_eq!(type_of("$ @mod M\n$ xs = [1, 2, 3]", "xs"), "@Vec @Int");
}

#[test]
fn signature_is_checked() {
    assert_eq!(
        type_of("$ @mod M\n$ f : @Int -> @Int = \\x => x + 1", "f"),
        "@Int -> @Int"
    );
}

#[test]
fn occurs_check_rejects_self_application() {
    // `\x => x x` has no finite type.
    assert!(errors("$ @mod M\n$ bad = \\x => x x").contains("infinite type"));
}

#[test]
fn type_mismatch_is_reported() {
    assert!(errors("$ @mod M\n$ bad = 1 + \"s\"").contains("TYPE_MISMATCH"));
}

#[test]
fn unbound_name_is_reported() {
    assert!(errors("$ @mod M\n$ bad = nope 1").contains("TYPE_UNBOUND"));
}

#[test]
fn struct_field_access_is_typed() {
    let src = "$ @mod M\n\
                   $ P : @Type = @struct x: @Int, y: @Str\n\
                   $ p : P = P.{ .x = 1, .y = \"s\" }\n\
                   $ gx : @Int = p.x\n\
                   $ gy : @Str = p.y";
    assert_eq!(type_of(src, "gx"), "@Int");
    assert_eq!(type_of(src, "gy"), "@Str");
}

#[test]
fn generic_struct_instantiates_per_use() {
    let src = "$ @mod M\n\
                   $ Box : (t: @Type) -> @Type = @struct val: t\n\
                   $ b : Box @Str = Box.{ .val = \"hi\" }\n\
                   $ out : @Str = b.val";
    assert_eq!(type_of(src, "b"), "Box @Str");
    assert_eq!(type_of(src, "out"), "@Str");
}

#[test]
fn union_constructor_and_match() {
    let src = "$ @mod M\n\
                   $ Maybe : (t: @Type) -> @Type = @union Just: t, None: {}\n\
                   $ m : Maybe @Int = Maybe.Just.{ 7 }\n\
                   $ get : &{a: @Type} -> a -> Maybe a -> a = \\d => \\o => o |> \\ | Maybe.Just.{x} => x | _ => d";
    assert_eq!(type_of(src, "m"), "Maybe @Int");
    assert_eq!(type_of(src, "get"), "a -> Maybe a -> a");
}

#[test]
fn mutually_recursive_globals_via_scc() {
    let src = "$ @mod M\n\
                   $ is_even : @Int -> @Int = \\n => if n == 0 => 1 else is_odd (n - 1)\n\
                   $ is_odd  : @Int -> @Int = \\n => if n == 0 => 0 else is_even (n - 1)";
    assert_eq!(type_of(src, "is_even"), "@Int -> @Int");
    assert_eq!(type_of(src, "is_odd"), "@Int -> @Int");
}

#[test]
fn recursive_let_binding() {
    let src = "$ @mod M\n\
                   $ f : @Int -> @Int = \\m => let go = \\n acc => if n == 0 => acc else go (n - 1) (acc + n) \
                   in go m 0";
    assert_eq!(type_of(src, "f"), "@Int -> @Int");
}

#[test]
fn arithmetic_resolves_its_interface_per_type() {
    assert_eq!(type_of("$ @mod M\n$ a = 1 + 2", "a"), "@Int");
    assert_eq!(type_of("$ @mod M\n$ a = 1.0 + 2.0", "a"), "@Float64");
    // An operator takes ONE type for both operands, and an integer literal never
    // adopts a float type, so mixing the two is an error rather than a silent
    // promotion. Write the float literal instead.
    assert!(errors("$ @mod M\n$ a : @Int = 1 + 2.0").contains("an integer literal cannot be a"));
}

/// One name, one type. Two definitions of a name are rejected where they are
/// written, rather than making the name's printed type a lie.
#[test]
fn a_name_defined_twice_is_an_error() {
    let src = "$ @mod M\n\
                   $ f : @Int -> @Int = \\x => x + 1\n\
                   $ f : @Str -> @Str = \\x => x ++ \"!\"";
    assert!(errors(src).contains("`f` is defined twice"), "{}", errors(src));
}

/// An interface is how one operation covers several types: the wrapper has ONE
/// honest type and each instance carries its own.
#[test]
fn an_interface_covers_several_types() {
    let src = "$ @mod M\n\
                   $ IBump : (t: @Type) -> @Class = @struct bump: t -> t,\n\
                   $ bump : &{t: @Type, d: IBump t} -> t -> t = \\x => d.bump x\n\
                   $ bump_int : IBump @Int = .{ .bump = \\x => x + 1 }\n\
                   $ bump_str : IBump @Str = .{ .bump = \\x => x ++ \"!\" }\n\
                   $ a : @Int = bump 3\n\
                   $ b : @Str = bump \"hi\"";
    assert_eq!(errors(src), "");
    assert_eq!(type_of(src, "a"), "@Int");
    assert_eq!(type_of(src, "b"), "@Str");
    assert_eq!(type_of(src, "bump"), "a -> a");
}

#[test]
fn overload_deferred_until_signature_pins_operands() {
    // `p1.x + p2.x` cannot resolve until the signature makes the params
    // structs; bidirectional checking + the pending fixpoint handle it.
    let src = "$ @mod M\n\
                   $ P : @Type = @struct x: @Int, y: @Int\n\
                   $ add : P -> P -> P = \\p1 p2 => P.{ .x = p1.x + p2.x, .y = p1.y + p2.y }";
    assert_eq!(type_of(src, "add"), "P -> P -> P");
}

#[test]
fn sized_literal_arithmetic_takes_the_result_type() {
    // Two bare literals in a sized-int context resolve to that sized overload,
    // not `@Int`: the result type is propagated onto the operands before they
    // would default to `@Int` (which has no `@Int + @Int -> @Int32`).
    assert_eq!(type_of("$ @mod M\n$ x : @Int32 = 2 + 3", "x"), "@Int32");
    assert_eq!(type_of("$ @mod M\n$ x : @Int64 = 2 + 3 * 4", "x"), "@Int64");
    assert_eq!(type_of("$ @mod M\n$ x : @Nat16 = 7 - 1", "x"), "@Nat16");
    // With no sized context, bare literals still default to `@Int`.
    assert_eq!(type_of("$ @mod M\n$ x = 2 + 3", "x"), "@Int");
}

#[test]
fn a_type_with_no_instance_is_reported() {
    let src = "$ @mod M\n\
                   $ IBump : (t: @Type) -> @Class = @struct bump: t -> t,\n\
                   $ bump : &{t: @Type, d: IBump t} -> t -> t = \\x => d.bump x\n\
                   $ bump_int : IBump @Int = .{ .bump = \\x => x }\n\
                   $ bad = bump 1.0";
    assert!(errors(src).contains("no value of type `IBump @Float64`"), "{}", errors(src));
}

#[test]
fn an_operator_suggests_its_function_form_for_an_explicit_instance() {
    let helps = |src: &str| {
        with_checker(src, |checker, prog| {
            let err = checker.check_program(prog).err().expect("a missing or ambiguous instance");
            err.helps().iter().map(|h| h.msg.clone()).collect::<Vec<_>>().join("\n")
        })
    };
    let m = "$ @mod M\n$ Money : @Type = @struct c: @Int,\n";
    let missing = helps(&format!("{m}$ m : Money = Money.{{1}} + Money.{{2}}"));
    assert!(missing.contains("`(+) &{.d = value} a b`"), "{missing}");
    let several = helps(&format!(
        "{m}$ add_a : IAdd Money = .{{ .add = \\a b => a }}\n\
         $ add_b : IAdd Money = .{{ .add = \\a b => b }}\n\
         $ m : Money = Money.{{1}} + Money.{{2}}"
    ));
    assert!(several.contains("`(+) &{.d = add_a} a b`"), "{several}");
    let named = "$ @mod M\n$ IBump : (t: @Type) -> @Class = @struct bump: t -> t,\n\
                 $ bump : &{t: @Type, b: IBump t} -> t -> t = \\x => b.bump x\n$ y : @Float64 = bump 1.0";
    assert!(helps(named).contains("`bump &{.b = value} ...`"), "{}", helps(named));
}

#[test]
fn a_field_read_waits_for_its_parameters_struct() {
    // See Note [Fields of a type not yet known]. A local helper that reads a
    // field takes the struct it meets, so a second struct with the same fields
    // is a mismatch, and the help offers the record type that takes both.
    let m = "$ @mod M\n$ P : @Type = @struct x: @Int\n$ Q : @Type = @struct x: @Int\n";
    let src = format!("{m}$ both : P -> Q -> @Int = \\p q => let get = \\r => r.x in get p + get q");
    let helps = with_checker(&src, |checker, prog| {
        let err = checker.check_program(prog).err().expect("a mismatch");
        assert!(err.to_string().contains("expected P, found Q"), "{err}");
        err.helps().iter().map(|h| h.msg.clone()).collect::<Vec<_>>().join("\n")
    });
    assert!(helps.contains("`\\(r: {x: @Int}) => ..`"), "{helps}");
    let record = format!("{m}$ both : P -> Q -> @Int = \\p q => let get = \\(r: {{x: @Int}}) => r.x in get p + get q");
    assert_eq!(type_of(&record, "both"), "P -> Q -> @Int");
    // An unannotated global still reads its fields off an open row.
    assert_eq!(type_of("$ @mod M\n$ get = \\r => r.x", "get"), "{ x: a | b } -> a");
}

#[test]
fn cross_module_import_brings_in_types_and_values() {
    let dep_src = "$ @mod OPT\n\
                       $ Option : (t: @Type) -> @Type = @union Some: t, None: {}\n\
                       $ is_some : &{t: @Type} -> Option t -> Bool = \\o => \
                       o |> \\ | Option.Some.{_} => true | _ => false\n\
                       $ unwrap_or : &{t: @Type} -> Option t -> t -> t = \\o d => \
                       o |> \\ | Option.Some.{x} => x | _ => d";
    let use_src = "$ @mod U\n\
                       $ @import OPT\n\
                       $ o : Option @Int = Option.Some.{ 41 }\n\
                       $ present : Bool = is_some o\n\
                       $ value : @Int = unwrap_or o 0";
    // All modules parse into one shared `Ast` so cross-module handles resolve.
    let (ast, core) = crate::parse_into(crate::Ast::new(), CORE_SRC).expect("parse CORE");
    let (ast, dep) = crate::parse_into(ast, dep_src).expect("parse dep");
    let (ast, program) = crate::parse_into(ast, use_src).expect("parse use");
    let types = std::rc::Rc::new(crate::Types::new());
    let mut core_checker = Checker::new(&ast, types.clone());
    core_checker.check_program(&core).expect("check CORE");
    let mut dep_checker = Checker::new(&ast, types.clone());
    dep_checker.import_from(&core_checker);
    dep_checker.check_program(&dep).expect("check dep");
    let mut checker = Checker::new(&ast, types.clone());
    checker.import_from(&core_checker);
    checker.import_from(&dep_checker);
    let results = checker
        .check_program(&program)
        .unwrap_or_else(|e| panic!("{}", e.render(use_src, "U")));
    let ty = |name: &str| checker.show(results.iter().find(|(n, _)| *n == name).unwrap().1);
    assert_eq!(ty("present"), "Bool");
    assert_eq!(ty("value"), "@Int");
}

/// Check `use_src` after importing `dep_src`; returns the rendered error (empty
/// string on success). Both share one `Ast` so cross-module handles resolve.
fn cross_module_errors(dep_src: &str, use_src: &str) -> String {
    let (ast, core) = crate::parse_into(Ast::new(), CORE_SRC).expect("parse CORE");
    let (ast, dep) = crate::parse_into(ast, dep_src).expect("parse dep");
    let (ast, program) = crate::parse_into(ast, use_src).expect("parse use");
    let types = std::rc::Rc::new(crate::Types::new());
    let mut core_checker = Checker::new(&ast, types.clone());
    core_checker.check_program(&core).expect("check CORE");
    let mut dep_checker = Checker::new(&ast, types.clone());
    dep_checker.import_from(&core_checker);
    dep_checker.check_program(&dep).expect("check dep");
    let mut checker = Checker::new(&ast, types.clone());
    checker.import_from(&core_checker);
    checker.import_from(&dep_checker);
    match checker.check_program(&program) {
        Ok(_) => String::new(),
        Err(e) => format!("{e}"),
    }
}

const PRIVATE_DEP: &str = "$ @mod A\n\
    $ api : @Int -> @Int = \\x => helper x + 1\n\
    $ @private\n\
    $ helper : @Int -> @Int = \\x => x * x";

#[test]
fn public_symbol_above_private_marker_is_importable() {
    // `api` sits before `$ @private`, so it exports even though its body calls a
    // private helper.
    assert_eq!(cross_module_errors(PRIVATE_DEP, "$ @mod B\n$ @import A\n$ r : @Int = api 3"), "");
}

#[test]
fn private_symbol_is_not_importable_bare() {
    assert!(cross_module_errors(PRIVATE_DEP, "$ @mod B\n$ @import A\n$ r = helper 3")
        .contains("TYPE_UNBOUND"));
}

#[test]
fn private_symbol_is_not_reachable_qualified() {
    // A private name is withheld from the qualified namespace too, so `A.helper`
    // does not resolve either.
    assert!(!cross_module_errors(PRIVATE_DEP, "$ @mod B\n$ @import A\n$ r = A.helper 3").is_empty());
}

#[test]
fn private_type_is_not_importable() {
    let dep = "$ @mod A\n\
        $ mk : @Int -> Secret = \\n => Secret.{ .v = n }\n\
        $ @private\n\
        $ Secret : @Type = @struct v: @Int";
    // Naming the private type in the importer fails; only its public constructor's
    // result type leaks (opaquely).
    assert!(!cross_module_errors(dep, "$ @mod B\n$ @import A\n$ x : Secret = mk 3").is_empty());
}

#[test]
fn private_extends_to_end_of_file() {
    // `$ @private` has no counterpart, so every declaration below it stays hidden.
    let dep = "$ @mod A\n\
        $ @private\n\
        $ hidden : @Int -> @Int = \\x => x\n\
        $ also_hidden : @Int -> @Int = \\x => x";
    assert!(cross_module_errors(dep, "$ @mod B\n$ @import A\n$ r = hidden 1").contains("TYPE_UNBOUND"));
    assert!(cross_module_errors(dep, "$ @mod B\n$ @import A\n$ r = also_hidden 1")
        .contains("TYPE_UNBOUND"));
}

#[test]
fn public_marker_is_rejected() {
    // There is no `$ @public`; writing one is a parse error.
    let err = crate::parse_into(Ast::new(), "$ @mod M\n$ @public\n$ x = 1")
        .err()
        .map(|e| format!("{e}"))
        .unwrap_or_default();
    assert!(err.contains("no '@public'"), "unexpected error: {err}");
}

#[test]
fn record_parameters_bind_fields_directly() {
    // A record parameter is a real record type; its fields auto-bind in the body.
    assert_eq!(
        type_of("$ @mod M\n$ add : {x: @Int, y: @Int} -> @Int = x + y", "add"),
        "{ x: @Int, y: @Int } -> @Int"
    );
    // A one-field record is a one-field record (no collapse); a scalar promotes
    // to it at the call site.
    assert_eq!(
        type_of("$ @mod M\n$ inc : {x: @Int} -> @Int = x + 1", "inc"),
        "{ x: @Int } -> @Int"
    );
}

#[test]
fn sequence_literal_is_type_directed() {
    // The same `[..]` is an @Array in @Array context, a @Vec otherwise.
    assert_eq!(type_of("$ @mod M\n$ a : @Array = [10, 20]", "a"), "@Array");
    assert_eq!(
        type_of("$ @mod M\n$ a : @Vec @Int = [1, 2, 3]", "a"),
        "@Vec @Int"
    );
    // An @Array-typed parameter directs a `[..]` argument at the call site.
    let src = "$ @mod M\n\
                   $ len : @Array -> @Int = \\a => @array_len a\n\
                   $ n : @Int = len [1, 2]";
    assert_eq!(type_of(src, "n"), "@Int");
}

#[test]
fn effect_operation_is_bound_and_handler_types_result() {
    // `get`/`put` are bound from the effect declaration; `tick` performs State, so
    // its arrow carries the `<State>` row; the `do/is` handler discharges it and
    // types to the clause/`else` bodies' common type.
    let src = "$ @mod M\n\
                   $ State : @Effect = get : {} -> @Int, put : @Int -> {},\n\
                   $ tick : {} -> <State> @Int = let x = get {} in let _ = put (x + 1) in x\n\
                   $ run : @Int = do tick {} is k | get u => k 0 | put n => k {} | x => x";
    assert_eq!(type_of(src, "tick"), "{} -> <State> @Int");
    assert_eq!(type_of(src, "run"), "@Int");
}

#[test]
fn io_is_a_builtin_effect_and_propagates() {
    // `@IO` is a builtin effect, written in `@`-form (unlike Capitalized user
    // effects like `State`) and needing no declaration. A leaf `@extern` carries
    // it in its latent row, and a caller that performs it inherits `@IO`.
    let src = "$ @mod M\n\
               $ write : @Str -> <@IO> @Int = @extern \"C\" \"write\" \"libc\"\n\
               $ p : &{a: @Row} -> @Str -> <@IO | a> {} = \\s => let _ = write s in {}";
    assert_eq!(type_of(src, "write"), "@Str -> <@IO> @Int");
    assert!(type_of(src, "p").contains("<@IO"), "{}", type_of(src, "p"));
}

#[test]
fn io_in_a_pure_typed_function_is_rejected() {
    // A function declared pure that performs `@IO` is a compile error: the latent
    // `<@IO>` cannot be subsumed into the empty ambient.
    let src = "$ @mod M\n\
               $ write : @Str -> <@IO> @Int = @extern \"C\" \"write\" \"libc\"\n\
               $ bad : @Str -> @Int = \\s => write s";
    assert!(errors(src).contains("@IO"), "{}", errors(src));
}

#[test]
fn unknown_type_name_is_rejected() {
    // A bare capitalized name in type position must be a known type; a type
    // variable is a lowercase name. `Itn` is a typo, not a type variable.
    assert!(errors("$ @mod M\n$ x : Itn = 5").contains("unknown type `Itn`"));
}

#[test]
fn numeric_literal_is_not_a_bool_condition() {
    // `if` wants a `Bool`; a bare integer literal is a number, not a truth value,
    // so `if 1` is a type error (it used to silently mean "nonzero").
    assert!(
        errors("$ @mod M\n$ x : @Int = if 1 => 2 else 3").contains("numeric literal"),
        "expected `if 1` to be rejected: {:?}",
        errors("$ @mod M\n$ x : @Int = if 1 => 2 else 3")
    );
    // A real condition (a comparison, or a `Bool`) is fine.
    assert_eq!(errors("$ @mod M\n$ x : @Int = if 1 == 1 => 2 else 3"), "");
    assert_eq!(errors("$ @mod M\n$ x : @Int = if true => 2 else 3"), "");
    // A numeric literal cannot masquerade as a pointer either.
    assert!(errors("$ @mod M\n$ p : @Ptr = 0").contains("numeric literal"));
}

#[test]
fn curried_extern_is_rejected() {
    // A C function has no first-class closure to curry: a multi-parameter extern
    // must group its C parameters into one record, not curry with several arrows.
    let e = errors("$ @mod M\n$ f : @Int -> @Int -> @Int = @extern \"C\" \"f\" \"lib\"");
    assert!(e.contains("takes a single argument"), "{e}");
}

#[test]
fn single_argument_externs_are_accepted() {
    // One record groups several C parameters; a lone value and unit are one
    // argument each, so all three shapes pass the extern-shape check.
    let src = "$ @mod M\n\
               $ f : {a: @Int, b: @Int} -> @Int = @extern \"C\" \"f\" \"lib\"\n\
               $ g : @Str -> @Int = @extern \"C\" \"g\" \"lib\"\n\
               $ h : {} -> @Int = @extern \"C\" \"h\" \"lib\"";
    assert_eq!(errors(src), "");
}

#[test]
fn type_variable_and_sized_and_declared_types_are_accepted() {
    // `a` is a type variable; `@Int8`/`@Ptr` are base types; a declared union
    // name is known. None of these is an "unknown type".
    let src = "$ @mod M\n\
               $ Box : @Type = @union Wrap: { @Int },\n\
               $ id : &{a: @Type} -> a -> a = \\x => x\n\
               $ n : @Int8 = 5\n\
               $ p : @Ptr -> @Ptr = \\x => x\n\
               $ b : Box = Box.Wrap.{ 1 }";
    assert_eq!(errors(src), "");
    assert_eq!(type_of(src, "id"), "a -> a");
    assert_eq!(type_of(src, "n"), "@Int8");
}

#[test]
fn unhandled_effect_is_a_compile_error() {
    // A function that performs an effect but declares a pure (or too-small) type
    // is rejected: the latent `<State>` cannot be subsumed into the empty ambient.
    let src = "$ @mod M\n\
                   $ State : @Effect = get : {} -> @Int, put : @Int -> {},\n\
                   $ bad : {} -> @Int = get {}";
    assert!(
        errors(src).contains("not handled"),
        "expected an unhandled-effect error, got: {:?}",
        errors(src)
    );
}

#[test]
fn top_level_unhandled_effect_is_rejected() {
    // Performing an effect at the top level (no handler in scope) is a compile
    // error, since a top-level body is typed under the empty closed row.
    let src = "$ @mod M\n\
                   $ Yield : @Effect = yield : @Int -> {},\n\
                   $ oops : {} = yield 1";
    assert!(
        errors(src).contains("not handled"),
        "expected an unhandled-effect error, got: {:?}",
        errors(src)
    );
}

#[test]
fn open_row_entry_may_perform_any_effect() {
    // The program entry `main` carries an OPEN effect row `<| e>`, so it may
    // perform any effect without a handler (the runtime is the top handler). A
    // pure `<>` would reject this (see `unhandled_effect_is_a_compile_error`).
    let src = "$ @mod MAIN\n\
               $ Yell : @Effect = shout : @Int -> {},\n\
               $ main : &{e: @Row} -> {} -> <| e> @Int = let _ = Yell.shout 5 in 0";
    assert_eq!(errors(src), "", "open-row main should type-check");
    assert_eq!(type_of(src, "main"), "{} -> <Yell | a> @Int");
}

#[test]
fn signed_member_recurses_at_another_type() {
    // A use inside the recursive group sees `id`'s signature, so `g` may call it
    // at `@Str` and `@Int` and neither use fixes `a`.
    let src = "$ @mod M\n\
               $ id : &{a: @Type} -> a -> a = \\x => let _ = g 0 in x\n\
               $ g : @Int -> @Int = \\n => let _ = id \"s\" in id n";
    assert_eq!(errors(src), "");
    assert_eq!(type_of(src, "id"), "a -> a");
}

#[test]
fn signature_row_tail_stays_open() {
    // Unlike a type variable, a row tail may be extended by the body (#270).
    let src = "$ @mod M\n\
               $ Yell : @Effect = shout : @Int -> {},\n\
               $ f : &{e: @Row} -> {} -> <| e> @Int = let _ = Yell.shout 5 in 0";
    assert_eq!(errors(src), "");
}

#[test]
fn meta_op_outside_e_is_an_unhandled_effect() {
    // The metaprogramming ops carry `<@Meta>`. Used in ordinary code (outside a
    // `!`), the latent `<@Meta>` cannot be subsumed into the pure ambient,
    // so it is a clean compile error rather than a runtime no-op/fault.
    let src = "$ @mod M\n$ bad : @Str = @fresh \"x\"";
    let e = errors(src);
    assert!(e.contains("@Meta") && e.contains("not handled"), "got: {e:?}");
}

#[test]
fn splice_discharges_meta_and_requires_code_or_data() {
    // `!` handles `<@Meta>`: a meta op inside it type-checks and the surrounding
    // context stays pure. It inserts code or a literal, so first-order data is
    // fine and anything else is an error.
    assert_eq!(
        errors("$ @mod M\n$ ok : @Str = !(@parse_str <| @fresh \"x\")"),
        "",
        "meta op inside & should type-check",
    );
    assert_eq!(errors("$ @mod M\n$ ok : @Str = !@fresh \"x\""), "", "a `@Str` is data");
    assert_eq!(errors("$ @mod M\n$ ok : @Int = !(1 + 2)"), "", "a number is data");
    let e = errors("$ @mod M\n$ bad : @Int = !(\\(x: @Int) => x)");
    assert!(e.contains("inserts code or a literal") && e.contains("@Int -> @Int"), "got: {e:?}");
    let e = errors("$ @mod M\n$ bad : {} = !{1, 2}");
    assert!(e.contains("inserts code or a literal"), "got: {e:?}");
}

#[test]
fn splice_is_not_a_function() {
    for src in ["$ @mod M\n$ f : @Int = (!) 1\n", "$ @mod M\n$ (!) : @Int -> @Int = \\x => x\n"] {
        let e = crate::parse(src).err().expect("`!` is no function");
        assert!(format!("{e}").contains("`!` is a splice, not a function"), "got: {e}");
    }
}

#[test]
fn build_is_the_only_io_capable_compile_time_context() {
    // `!` discharges `<@Meta>` only, so it cannot perform IO: that is what makes
    // it hermetic, and what leaves `@build` (whose own signature carries `<@IO>`)
    // as the only place a generator may touch the world.
    let io_fn = "$ shout : @Str -> <@IO> @Int = @extern \"C\" \"puts\" \"libc\"\n";
    let e = errors(&format!(
        "$ @mod M\n{io_fn}$ bad : @Int = !(shout \"hi\"; @parse_str \"1\")"
    ));
    assert!(e.contains("@IO") && e.contains("not handled"), "got: {e:?}");
    // A `@build`-shaped row handles both `@Meta` and `@IO`.
    assert_eq!(
        errors(&format!(
            "$ @mod M\n{io_fn}$ b : {{}} -> <@Meta, @IO> @Code = \
             shout \"hi\"; \"$ x : @Int = 1\""
        )),
        "",
        "a <@Meta, @IO> row should accept both IO and meta ops",
    );
}

#[test]
fn build_has_one_signature() {
    // `@build` is a definition like any other, so the checker only has to agree
    // with its annotation; `is_build_type` is what pins the shape (see the driver).
    let types = Types::new();
    let unit = types.con(crate::typing::types::UNIT);
    let code = types.con("@Code");
    let row = {
        let empty = types.row_empty();
        let io = types.row_extend("@IO", empty);
        types.row_extend("@Meta", io)
    };
    assert!(crate::is_build_type(&types, types.arrow_eff(unit, code, row)));
    // The row is a row: the other spelling is the same type.
    let flipped = {
        let empty = types.row_empty();
        let meta = types.row_extend("@Meta", empty);
        types.row_extend("@IO", meta)
    };
    assert!(crate::is_build_type(&types, types.arrow_eff(unit, code, flipped)));
    // Too few effects, or the wrong result, is not the build function.
    let meta_only = {
        let empty = types.row_empty();
        types.row_extend("@Meta", empty)
    };
    assert!(!crate::is_build_type(&types, types.arrow_eff(unit, code, meta_only)));
    let int = types.con(crate::typing::types::INT);
    assert!(!crate::is_build_type(&types, types.arrow_eff(unit, int, row)));
}

#[test]
fn open_effects_permits_io_at_the_shell_top_level() {
    // A top-level body performing `@IO` is rejected in a file (a pure top level)...
    let src = "$ @mod M\n\
               $ shout : @Str -> <@IO> @Int = @extern \"C\" \"puts\" \"libc\"\n\
               $ shown : @Int = shout \"hi\"";
    let e = errors(src);
    assert!(
        e.contains("@IO") && e.contains("not handled"),
        "a file top level should reject IO: {e:?}"
    );

    // ...but accepted once the shell turns on open effect rows, and the discharged
    // effect does not leak into the binding's type.
    with_checker(src, |checker, prog| {
        checker.set_open_effects(true);
        let results = checker
            .check_program(prog)
            .unwrap_or_else(|e| panic!("open effects should accept IO: {}", e.render(src, "test.ares")));
        let ty = results.iter().find(|(n, _)| *n == "shown").expect("shown").1;
        assert_eq!(checker.show(ty), "@Int");
    });
}

#[test]
fn only_the_one_entry_signature_is_accepted() {
    use crate::is_entry_type;
    // The entry is `$ @main : @Vec @Str -> <@IO> @Int` and nothing else: no value
    // entry, no unit parameter, no other effect row.
    let entry = |src: &str| {
        let parsed = crate::parse(src).expect("parse");
        let types = std::rc::Rc::new(crate::Types::new());
        let mut checker = Checker::new(&parsed.ast, types.clone());
        let results = checker.check_program(&parsed.program).expect("check");
        let ty = results.iter().find(|(n, _)| *n == "@main").expect("@main").1;
        is_entry_type(checker.types(), ty)
    };
    assert!(entry("$ @mod MAIN\n$ @main : @Vec @Str -> <@IO> @Int = \\args => 0"));
    assert!(!entry("$ @mod MAIN\n$ @main : {} -> <@IO> @Int = 0"));
    assert!(!entry("$ @mod MAIN\n$ @main : @Vec @Str -> @Int = \\args => 0"));
    assert!(!entry("$ @mod MAIN\n$ @main : @Vec @Int -> <@IO> @Int = \\args => 0"));
    assert!(!entry("$ @mod MAIN\n$ @main : @Vec @Str -> <@IO> {} = \\args => {}"));
}

#[test]
fn same_operation_in_two_effects_resolves_by_result_type() {
    // `ask` is declared by two effects (@Int and @Str result); a bare use is an
    // overload resolved by how the result is used, and `Effect.op` disambiguates.
    let src = "$ @mod M\n\
                   $ Reader : @Effect = ask : {} -> @Int,\n\
                   $ Config : @Effect = ask : {} -> @Str,\n\
                   $ n : @Int = do (ask {}) + 1 is k | Reader.ask u => k 10\n\
                   $ s : @Str = do Config.ask {} is k | Config.ask u => k \"hi\"";
    assert_eq!(type_of(src, "n"), "@Int");
    assert_eq!(type_of(src, "s"), "@Str");
}

#[test]
fn array_primitives_overload_on_array_and_str() {
    let src = "$ @mod M\n\
                   $ a : @Array = @array_push (@Array.{ 0 }) 65\n\
                   $ n : @Int = @array_len a\n\
                   $ b : @Int = @array_get \"hi\" 0";
    assert_eq!(type_of(src, "a"), "@Array");
    assert_eq!(type_of(src, "n"), "@Int");
    assert_eq!(type_of(src, "b"), "@Int");
}

/// The computed C layout of a named C-repr struct, or a panic with the check error.
fn crepr_layout(src: &str, name: &str) -> utilities::CLayout {
    let parsed = crate::parse(src).expect("parse");
    let types = std::rc::Rc::new(crate::Types::new());
    let mut checker = Checker::new(&parsed.ast, types.clone());
    checker
        .check_program(&parsed.program)
        .unwrap_or_else(|e| panic!("{}", e.render(src, "test.ares")));
    checker
        .crepr_layouts()
        .get(&utilities::StrId::intern(name))
        .cloned()
        .expect("crepr layout present")
}

#[test]
fn crepr_struct_layout_vector2_and_color() {
    let src = "$ @mod M\n\
        $ Vector2 : @Type = @struct @extern \"C\" x: @Float32, y: @Float32,\n\
        $ Color : @Type = @struct @extern \"C\" r: @Nat8, g: @Nat8, b: @Nat8, a: @Nat8,\n\
        $ x : @Int = 0";
    let v = crepr_layout(src, "Vector2");
    assert_eq!((v.size, v.align), (8, 4));
    assert_eq!(v.fields[1].offset, 4);
    let c = crepr_layout(src, "Color");
    assert_eq!((c.size, c.align), (4, 1));
    assert_eq!(c.fields[3].offset, 3);
}

#[test]
fn crepr_field_follows_alias_to_a_struct() {
    // A nullary alias to a C-repr struct (`Quaternion = Vector4`) is itself
    // C-representable as a field: the layout follows the alias to the struct.
    let src = "$ @mod M\n\
        $ Vector4 : @Type = @struct @extern \"C\" x: @Float32, y: @Float32, z: @Float32, w: @Float32,\n\
        $ Quaternion : @Type = Vector4\n\
        $ Transform : @Type = @struct @extern \"C\" rotation: Quaternion, scale: @Float32,\n\
        $ x : @Int = 0";
    let t = crepr_layout(src, "Transform");
    // rotation is a 16-byte/4-align Vector4, so `scale` starts at offset 16.
    assert_eq!(t.fields[1].offset, 16);
    assert_eq!((t.size, t.align), (20, 4));
}

#[test]
fn c_union_layout_overlaps() {
    // `@union @extern "C"` is a C union: members share offset 0, size is the largest.
    let src = "$ @mod M\n\
        $ U : @Type = @union @extern \"C\" i: @Int32, d: @Float64,\n\
        $ x : @Int = 0";
    let u = crepr_layout(src, "U");
    assert!(u.is_union);
    assert_eq!(u.fields[0].offset, 0);
    assert_eq!(u.fields[1].offset, 0);
    assert_eq!((u.size, u.align), (8, 8));
}

#[test]
fn crepr_struct_rejects_non_c_field() {
    let e = errors("$ @mod M\n$ Bad : @Type = @struct @extern \"C\" s: @Str,");
    assert!(e.contains("not C-representable"), "{e}");
}

#[test]
fn crepr_struct_rejects_generic() {
    let e = errors("$ @mod M\n$ Bad : (a: @Type) -> @Type = @struct @extern \"C\" v: a,");
    assert!(e.contains("may not be generic"), "{e}");
}

#[test]
fn real_literal_takes_real32_width() {
    // A `@Float64` literal checks against a `@Float32` expected type (like an integer
    // literal takes its width), so a float C struct binds with plain literals.
    let src = "$ @mod M\n\
        $ Vector2 : @Type = @struct @extern \"C\" x: @Float32, y: @Float32,\n\
        $ v : Vector2 = Vector2.{ .x = 1.0, .y = 2.5 }\n\
        $ f : @Float32 = 3.5\n\
        $ g : @Float64 = 3.5";
    assert_eq!(type_of(src, "v"), "Vector2");
    assert_eq!(type_of(src, "f"), "@Float32");
    assert_eq!(type_of(src, "g"), "@Float64");
}

#[test]
fn crepr_struct_nested() {
    let src = "$ @mod M\n\
        $ Vector2 : @Type = @struct @extern \"C\" x: @Float32, y: @Float32,\n\
        $ Line : @Type = @struct @extern \"C\" a: Vector2, b: Vector2,\n\
        $ x : @Int = 0";
    let l = crepr_layout(src, "Line");
    assert_eq!((l.size, l.align), (16, 4));
    assert_eq!(l.fields[1].offset, 8);
}

#[test]
fn int_nat_friendly_spellings_are_dropped() {
    // Stage 4: word-size integers are spelled `@Int`/`@Nat`; the old friendly
    // `Int`/`Nat` are no longer type names and read as unknown types.
    assert!(errors("$ @mod M\n$ x : Int = 5").contains("unknown type `Int`"));
    assert!(errors("$ @mod M\n$ y : Nat = 5").contains("unknown type `Nat`"));
    // The `@`-spellings type and display canonically.
    assert_eq!(type_of("$ @mod M\n$ a : @Int = 5", "a"), "@Int");
    assert_eq!(type_of("$ @mod M\n$ b : @Nat = 5", "b"), "@Nat");
    // Inference still displays the word default as `@Int`.
    assert_eq!(type_of("$ @mod M\n$ c = 1 + 2", "c"), "@Int");
}

/// A user definition for a custom type EXTENDS a comparison operator rather than
/// shadowing the built-in: the custom operands reach it, primitive ones still
/// reach CORE's per-type overload.
#[test]
fn comparison_is_extended_by_an_instance() {
    let src = "$ @mod M\n$ T : @Type = @struct v: @Int\n\
               $ ord_t : IOrd T = .{ .lt = \\a b => a.v < b.v }\n\
               $ custom : Bool = T.{ .v = 1 } < T.{ .v = 2 }\n\
               $ prim : Bool = 1 < 2";
    assert_eq!(errors(src), "");
    assert_eq!(type_of(src, "custom"), "Bool");
    assert_eq!(type_of(src, "prim"), "Bool");
}

/// There is no structural fallback: `==` on a type with no `IEq` instance is an
/// error, while a tuple composes from its components' instances (CORE has one per
/// arity), so the aggregates stay comparable without a definition of their own.
#[test]
fn equality_needs_an_instance() {
    let bare = "$ @mod M\n$ T : @Type = @struct v: @Int\n\
                $ same : Bool = T.{ .v = 1 } == T.{ .v = 1 }";
    assert!(errors(bare).contains("no value of type `IEq T`"), "{}", errors(bare));

    let src = "$ @mod M\n$ T : @Type = @struct v: @Int\n\
               $ eq_t : IEq T = .{ .eq = \\a b => a.v == b.v }\n\
               $ same : Bool = T.{ .v = 1 } == T.{ .v = 1 }\n\
               $ pair : Bool = {1, \"a\"} == {1, \"a\"}";
    assert_eq!(errors(src), "");
    assert_eq!(type_of(src, "same"), "Bool");
    assert_eq!(type_of(src, "pair"), "Bool");
}

/// A generic comparison DECLARES its context, which is what makes it generic: an
/// undeclared one has nothing to resolve, and says so instead of inventing a type.
#[test]
fn generic_comparison_declares_its_context() {
    let src = "$ @mod M\n$ eq : &{a: @Type, d: IEq a} -> a -> a -> Bool = \\x y => d.eq x y";
    assert_eq!(errors(src), "");
    assert_eq!(type_of(src, "eq"), "a -> a -> Bool");

    let undeclared = errors("$ @mod M\n$ eq = \\x y => x == y");
    assert!(undeclared.contains("is not determined here"), "{undeclared}");
}

/// `<` and `>` are comparison operators in expression position and effect-row
/// brackets in type position; a signature carrying a row still parses and checks.
#[test]
fn comparison_operators_coexist_with_effect_rows() {
    let src = "$ @mod M\n$ Fail : @Effect = fail : {} -> @Int\n\
               $ f : &{e: @Row} -> @Int -> <Fail | e> Bool = \\n => n < 3\n\
               $ g : &{e: @Row} -> @Int -> <| e> Bool = \\n => n > 3";
    assert_eq!(errors(src), "");
    assert_eq!(type_of(src, "g"), "@Int -> Bool");
}

// -- issue #209: the checker must not fabricate a type ---------------------
//
// Each of these used to type-check and then fault at run time, because the
// checker answered "I cannot determine this" with a fresh unification variable,
// which unifies with anything.

#[test]
fn concat_on_an_unsupported_type_is_a_type_error() {
    // `++` was bound as a generic `a -> a -> a`, a signature that claimed a
    // domain the operator does not have.
    let e = errors(
        "$ @mod M\n\
         $ P : @Type = @struct x: @Int\n\
         $ h : @Int = (P.{.x=1} ++ P.{.x=2}).x",
    );
    assert!(e.contains("no value of type `ICat P`"), "{e}");
}

#[test]
fn a_user_concat_instance_joins_the_existing_ones() {
    // An instance EXTENDS the interface, so `"a" ++ "b"` keeps working in the
    // module that adds one for its own type.
    let src = "$ @mod M\n\
               $ P : @Type = @struct x: @Int\n\
               $ cat_p : ICat P = .{ .cat = \\a b => P.{ .x = a.x + b.x } }\n\
               $ s : @Str = \"a\" ++ \"b\"\n\
               $ p : P = P.{.x=1} ++ P.{.x=2}";
    assert_eq!(errors(src), "");
}

#[test]
fn an_unknown_variant_tag_is_a_type_error() {
    let e = errors(
        "$ @mod M\n\
         $ U : @Type = @union A: {}, B: {@Int},\n\
         $ h : @Int = U.A |> \\ | .Nope.{q} => q | _ => 0",
    );
    assert!(e.contains("no union has a variant `Nope`"), "{e}");
}

#[test]
fn a_variant_pattern_on_a_non_union_is_a_type_error() {
    // The loose fallthrough bound `a` and `b` to fresh variables and never
    // unified with the scrutinee, so the arm could claim any type.
    let e = errors(
        "$ @mod M\n\
         $ P : @Type = @struct x: @Int\n\
         $ h : P -> @Int = \\p => p |> \\ | P.Zzz.{a, b} => a | _ => 0",
    );
    assert!(e.contains("`P` is not a union"), "{e}");
}

#[test]
fn an_unknown_field_is_a_type_error() {
    let e = errors(
        "$ @mod M\n\
         $ P : @Type = @struct x: @Int\n\
         $ h : P -> @Int = \\v => v.nonexistent",
    );
    assert!(e.contains("has no field `nonexistent`"), "{e}");
}

#[test]
fn a_struct_literal_with_an_unknown_field_is_a_type_error() {
    let e = errors(
        "$ @mod M\n\
         $ P : @Type = @struct x: @Int, y: @Int\n\
         $ p : P = { .x = 1, .nope = 2 }",
    );
    assert!(e.contains("struct `P` has no field `nope`"), "{e}");
}

#[test]
fn a_field_on_an_unknown_type_becomes_a_row_constraint() {
    // Not knowing the record's type yet is a reason to CONSTRAIN it, not to
    // invent one: the parameter becomes an open row.
    assert_eq!(type_of("$ @mod M\n$ f = \\r => r.x", "f"), "{ x: a | b } -> a");
}

// -- issue #209: laziness is a property of the slot ------------------------

#[test]
fn a_recursive_slot_is_lazy_and_an_arrow_slot_is_not() {
    // `List a` leads back to `List`, so that slot is lazy. `{} -> Task` is
    // already a suspension, so thunking it again would leave callers applying a
    // thunk instead of the function (this is what `Task.Susp` relies on).
    let src = "$ @mod M\n\
               $ L : (a: @Type) -> @Type = @union N: {}, C: {a, L a},\n\
               $ Task : @Type = @union Fin: {}, Susp: { @Int, {} -> Task },\n\
               $ S : (t: @Type) -> @Type = @struct head : t, tail : S t\n\
               $ P : @Type = @struct x: @Int, y: @Int\n\
               $ z : @Int = 0";
    let (lazy, m) = with_checker(src, |checker, prog| {
        checker.check_program(prog).expect("check");
        (checker.lazy_slots().clone(), checker.module_name)
    });
    assert_eq!(lazy.get(&(m, "L".into(), Some("C".into()))), Some(&vec![false, true]));
    assert_eq!(lazy.get(&(m, "S".into(), None)), Some(&vec![false, true]));
    assert_eq!(lazy.get(&(m, "Task".into(), Some("Susp".into()))), None);
    assert_eq!(lazy.get(&(m, "P".into(), None)), None);
}

#[test]
fn a_literal_must_give_every_field() {
    let err = |src: &str| {
        let text = rendered_errors(src);
        assert!(!text.is_empty(), "expected an error for {src:?}");
        assert!(text.contains("--> test.ares:"), "no caret:\n{text}");
        text
    };
    let p = "$ @mod M\n$ P : @Type = @struct a: @Int, b: @Int,\n";

    // Too few: the value would be missing a field its type promises, and reading
    // that field faults at run time.
    assert!(err(&format!("{p}$ y : P = P.{{1}}")).contains("missing field `b`"));
    assert!(err("$ @mod M\n$ y : List @Int = List.Cons.{1}").contains("missing the one at index 1"));
    assert!(err("$ @mod M\n$ y : List @Int = List.Cons.{}").contains("missing the one at index 0"));
    // Too many.
    assert!(err(&format!("{p}$ y : P = P.{{1, 2, 3}}")).contains("no field 2"));
    assert!(err("$ @mod M\n$ y : List @Int = List.Cons.{1, List.Nil, 9}").contains("no field 2"));
    assert!(err(&format!("{p}$ y : P = P.{{ .c = 1 }}")).contains("has no field `c`"));

    // A complete literal, a named one, and an update are all fine.
    assert!(rendered_errors(&format!("{p}$ y : P = P.{{1, 2}}")).is_empty());
    assert!(rendered_errors(&format!("{p}$ y : P = P.{{ .a = 1, .b = 2 }}")).is_empty());
    assert!(rendered_errors(&format!("{p}$ y : P = P.{{ .a = 9 | P.{{1, 2}} }}")).is_empty());
    assert!(rendered_errors("$ @mod M\n$ y : List @Int = List.Cons.{1, List.Nil}").is_empty());
}

#[test]
fn a_c_union_literal_picks_one_member() {
    let u = "$ @mod M\n$ U : @Type = @union @extern \"C\" i: @Int, d: @Float64,\n";
    // Members share offset 0, so a literal names exactly one; completeness would
    // be wrong here, and two members would be nonsense.
    assert!(rendered_errors(&format!("{u}$ y : U = U.{{ .i = 42 }}")).is_empty());
    assert!(rendered_errors(&format!("{u}$ y : U = U.{{ .i = 1, .d = 2.0 }}"))
        .contains("exactly one member"));
}

#[test]
fn a_pattern_may_bind_fewer_fields_but_never_more() {
    let p = "$ @mod M\n$ P : @Type = @struct a: @Int, b: @Int,\n";
    // Fewer is the point of a pattern.
    assert!(rendered_errors(&format!("{p}$ y : @Int = P.{{1,2}} |> \\ | P.{{x}} => x | _ => 0")).is_empty());
    assert!(rendered_errors(&format!("{p}$ y : @Int = P.{{1,2}} |> \\ | P.{{ .b = v }} => v | _ => 0")).is_empty());
    assert!(
        rendered_errors("$ @mod M\n$ y : @Int = List.Cons.{1, List.Nil} |> \\ | List.Cons.{h, t} => h | _ => 0")
            .is_empty()
    );
    // More binds a name with no field behind it, which faults when read.
    let surplus = rendered_errors(&format!("{p}$ y : @Int = P.{{1,2}} |> \\ | P.{{x, w, z}} => x | _ => 0"));
    assert!(surplus.contains("no field 2"), "{surplus}");
    let surplus = rendered_errors(
        "$ @mod M\n$ y : @Int = List.Cons.{1, List.Nil} |> \\ | List.Cons.{h, t, u} => h | _ => 0",
    );
    assert!(surplus.contains("no field 2"), "{surplus}");
    let unknown = rendered_errors(&format!("{p}$ y : @Int = P.{{1,2}} |> \\ | P.{{ .c = v }} => v | _ => 0"));
    assert!(unknown.contains("has no field `c`"), "{unknown}");
}

/// The rendered root of the check's error (empty when it passes) and the
/// messages-with-location of its warnings, for the exhaustiveness tests.
fn coverage(src: &str) -> (String, Vec<String>) {
    with_checker(src, |checker, prog| {
        let err = match checker.check_program(prog) {
            Ok(_) => String::new(),
            Err(e) => format!("{e}"),
        };
        let warnings = checker
            .warnings()
            .iter()
            .map(|w| w.render_warning(src, "test.ares").lines().nth(1).unwrap_or("").trim().to_string())
            .collect();
        (err, warnings)
    })
}

const L: &str = "$ @mod T\n$ L : @Type = @union A, B, C,\n";

#[test]
fn missing_variant_is_an_error() {
    let (err, _) = coverage(&format!("{L}$ f : L -> @Int = \\l => l |> \\ | L.A => 0 | L.B => 1\n"));
    assert!(err.contains("NON_EXHAUSTIVE_MATCH"), "{err}");
    assert!(err.contains("`L.C`"), "{err}");
}

#[test]
fn every_variant_or_a_catch_all_is_exhaustive() {
    let all = format!("{L}$ f : L -> @Int = \\l => l |> \\ | L.A => 0 | L.B => 1 | .C => 2\n");
    assert_eq!(coverage(&all), (String::new(), vec![]));
    let wild = format!("{L}$ f : L -> @Int = \\l => l |> \\ | L.A => 0 | x => 1\n");
    assert_eq!(coverage(&wild), (String::new(), vec![]));
    let or = format!("{L}$ f : L -> @Int = \\l => l |> \\ | L.A | L.B | L.C => 0\n");
    assert_eq!(coverage(&or), (String::new(), vec![]));
}

#[test]
fn no_arms_cover_only_a_variantless_union() {
    let empty = "$ @mod T\n$ E : @Type = @union\n$ f : E -> @Int = \\e => e |> @absurd\n";
    assert_eq!(coverage(empty), (String::new(), vec![]));
    let (err, _) = coverage(&format!("{L}$ f : L -> @Int = \\l => l |> @absurd\n"));
    assert!(err.contains("NON_EXHAUSTIVE_MATCH"), "{err}");
}

#[test]
fn guarded_arms_do_not_cover() {
    let src = format!("{L}$ f : L -> @Int = \\l => l |> \\ | L.A => 0 | L.B => 1 | L.C if true => 2\n");
    assert!(coverage(&src).0.contains("`L.C`"));
    let src = format!("{L}$ f : L -> @Int = \\l => l |> \\ | x if true => 0 | L.A => 1 | L.B => 1 | L.C => 2\n");
    assert_eq!(coverage(&src), (String::new(), vec![]));
}

#[test]
fn nested_witness_is_named() {
    let src = "$ @mod T\n$ M : (a: @Type) -> @Type = @union No, Yes: {a},\n\
               $ f : M Bool -> @Int = \\m => m |> \\ | .No => 0 | .Yes.{ Bool.True } => 1\n";
    let (err, _) = coverage(src);
    assert!(err.contains("`M.Yes.{ Bool.False }`"), "{err}");
}

#[test]
fn infinite_domains_need_a_catch_all() {
    let (err, _) = coverage("$ @mod T\n$ f : @Int -> @Int = \\n => n |> \\ | 0 => 1 | 1 => 2\n");
    assert!(err.contains("`2 ...`"), "{err}");
    let (err, _) = coverage("$ @mod T\n$ f : @Float64 -> @Int = \\n => n |> \\ | 0.0 => 1 | 1.0 => 2\n");
    assert!(err.contains("`_`"), "{err}");
    let (err, _) = coverage("$ @mod T\n$ f : @Str -> @Int = \\s => s |> \\ | \"a\" => 1 | \"b\" ++ r => 2\n");
    assert!(err.contains("NON_EXHAUSTIVE_MATCH"), "{err}");
    let (err, _) = coverage("$ @mod T\n$ f : @Int -> @Int = \\n => n |> \\ | 0 ... 9 => 1 | 10 ... => 2\n");
    assert!(err.contains("does not cover `-1`"), "{err}");
    let (err, _) = coverage("$ @mod T\n$ f : @Int -> @Int = \\n => n |> \\ | 0 ... 9 => 1 | 20 ... => 2\n");
    assert!(err.contains("`10 ... 19`"), "{err}");
}

#[test]
fn bools_tuples_and_structs() {
    let ok = "$ @mod T\n$ f : {Bool, Bool} -> @Int = \\p => p |> \\ | {Bool.True, _} => 0 | {_, Bool.True} => 1 | {Bool.False, Bool.False} => 2\n";
    assert_eq!(coverage(ok), (String::new(), vec![]));
    let (err, _) = coverage("$ @mod T\n$ f : {Bool, Bool} -> @Int = \\p => p |> \\ | {Bool.True, _} => 0 | {_, Bool.True} => 1\n");
    assert!(err.contains("`{ Bool.False, Bool.False }`"), "{err}");
    let (err, _) = coverage(
        "$ @mod T\n$ P : @Type = @struct x: Bool, y: @Int,\n$ f : P -> @Int = \\p => p |> \\ | P.{ .x = Bool.True } => 0\n",
    );
    assert!(err.contains("`P.{ .x = Bool.False }`"), "{err}");
}

#[test]
fn sequence_patterns_reduce_to_the_view() {
    let ok = "$ @mod T\n$ f : @Vec @Int -> @Int = \\v => v |> \\ | [] => 0 | [x] => x | x :: y :: r => y\n";
    assert_eq!(coverage(ok), (String::new(), vec![]));
    let (err, _) = coverage("$ @mod T\n$ f : @Vec @Int -> @Int = \\v => v |> \\ | [] => 0 | [x, y] ++ r => y\n");
    assert!(err.contains("`[_]`"), "{err}");
    let list = "$ @mod T\n$ f : List @Int -> @Int = \\l => l |> \\ | List.Nil => 0 | h :: t => h\n";
    assert_eq!(coverage(list), (String::new(), vec![]));
}

#[test]
fn unreachable_arms_warn() {
    let (err, w) = coverage(&format!("{L}$ f : L -> @Int = \\l => l |> \\ | L.A => 0 | m => 1 | _ => 2\n"));
    assert_eq!(err, "");
    assert_eq!(w.len(), 1, "{w:?}");
    assert!(w[0].contains("test.ares:3:"), "{w:?}");
    let (_, w) = coverage("$ @mod T\n$ f : @Int -> @Int = \\n => n |> \\ | 1 => 0 | 1 => 1 | _ => 2\n");
    assert_eq!(w.len(), 1, "{w:?}");
    let (_, w) = coverage("$ @mod T\n$ f : @Int -> @Int = \\n => n |> \\ | 1 ... 3 => 0 | 2 => 1 | _ => 2\n");
    assert_eq!(w.len(), 1, "{w:?}");
    let (_, w) = coverage("$ @mod T\n$ f : @Float64 -> @Int = \\n => n |> \\ | 1.0 ... 3.0 => 0 | 2.0 => 1 | _ => 2\n");
    assert!(w.is_empty(), "{w:?}");
}

#[test]
fn string_pattern_coverage_distinguishes_raw_bytes() {
    let src = "$ @mod T\n$ f : @Str -> @Int = \\s => s |> \\ | \"\\xfe\" => 1 | \"\\xff\" => 2 | _ => 0\n";
    assert_eq!(coverage(src), (String::new(), vec![]));
    assert_eq!(coverage(&src.replace("\\xfe", "\\xFF")).1.len(), 1);
}

#[test]
fn handler_value_arms_are_checked() {
    let src = "$ @mod T\n$ Exn : @Effect = throw : &{a: @Type} -> @Str -> a,\n$ M : @Type = @union Hit: {@Int}, Miss,\n\
               $ g : {} -> <Exn> M = M.Miss\n\
               $ f : @Int = do g {} is k | Exn.throw m => 0 | .Hit.{ v } => v\n";
    let (err, _) = coverage(src);
    assert!(err.contains("value arms do not cover `M.Miss`"), "{err}");
    assert!(!err.contains("%ret"), "{err}");
}

#[test]
fn unreachable_warnings_point_at_the_pattern() {
    let src = format!("{L}$ f : L -> @Int = \\l => l |> \\ | L.A => 0 | m => 1 | _ => 2\n");
    let (_, w) = coverage(&src);
    let col = src.lines().nth(2).unwrap().find("| _").unwrap() + 3;
    assert_eq!(w, vec![format!("--> test.ares:3:{col}")]);
}

#[test]
fn dead_alternatives_warn_separately() {
    let (err, w) = coverage(&format!("{L}$ f : L -> @Int = \\l => l |> \\ | L.A => 0 | L.B | L.A | L.C => 1\n"));
    assert_eq!(err, "");
    assert_eq!(w.len(), 1, "{w:?}");
    let (_, w) = coverage(&format!("{L}$ f : L -> @Int = \\l => l |> \\ | L.A | L.B | L.C => 0 | L.A | L.B => 1\n"));
    assert_eq!(w.len(), 1, "{w:?}");
}

#[test]
fn refutable_let_and_lambda_patterns_are_errors() {
    let m = "$ @mod T\n$ M : (a: @Type) -> @Type = @union No, Yes: {a},\n";
    let (err, _) = coverage(&format!("{m}$ f : M @Int -> @Int = \\.Yes.{{ x }} => x\n"));
    assert!(err.contains("refutable pattern in a lambda parameter") && err.contains("`M.No`"), "{err}");
    let (err, _) = coverage(&format!("{m}$ g : M @Int -> @Int = \\m => let .Yes.{{ x }} = m in x\n"));
    assert!(err.contains("refutable pattern in a `let` binding"), "{err}");
    let (err, _) = coverage("$ @mod T\n$ h : @Nat8 -> @Int = \\0 => 1\n");
    assert!(err.contains("`1 ...`"), "{err}");
    let ok = "$ @mod T\n$ P : @Type = @struct x: @Int, y: @Int,\n\
              $ f : P -> {@Int, @Int} -> @Int = \\P.{ x, _ } {a, b} => let {c, _} = {a, b} in x + c\n";
    assert_eq!(coverage(ok), (String::new(), vec![]));
}

#[test]
fn a_refutable_sole_parameter_fixes_to_a_multi_arm_lambda() {
    let m = "$ @mod T\n$ M : (a: @Type) -> @Type = @union No, Yes: {a},\n";
    let fixed = |src: &str| {
        with_checker(src, |checker, prog| {
            let err = checker.check_program(prog).err().expect("a refutable parameter");
            let edits: Vec<utilities::Edit> = err.helps().iter().flat_map(|h| h.located_edits().unwrap_or_default()).cloned().collect();
            (!edits.is_empty()).then(|| utilities::error::apply_edits(src, &edits))
        })
    };
    let src = format!("{m}$ f : M @Int -> @Int = \\.Yes.{{ x }} => x + 1\n");
    let want = format!("{m}$ f : M @Int -> @Int = \\ | .Yes.{{ x }} => x + 1 | _ => ???\n");
    assert_eq!(fixed(&src), Some(want));
    // With an annotation or a second parameter the lambda is not one arm away.
    assert_eq!(fixed(&format!("{m}$ g : M @Int -> @Int -> @Int = \\.Yes.{{ x }} y => x\n")), None);
    assert_eq!(fixed(&format!("{m}$ h : M @Int -> @Int = \\(.Yes.{{ x }}: M @Int) => x\n")), None);
}

#[test]
fn a_refutable_let_fixes_to_a_match() {
    let m = "$ @mod T\n$ M : (a: @Type) -> @Type = @union No, Yes: {a},\n";
    let fixed = |src: &str| {
        with_checker(src, |checker, prog| {
            let err = checker.check_program(prog).err().expect("a refutable `let`");
            assert!(err.to_string().contains("refutable pattern in a `let` binding"), "{err}");
            let edits: Vec<utilities::Edit> = err.helps().iter().flat_map(|h| h.located_edits().unwrap_or_default()).cloned().collect();
            (!edits.is_empty()).then(|| utilities::error::apply_edits(src, &edits))
        })
    };
    let src = format!("{m}$ f : M @Int -> @Int = \\o => let .Yes.{{ x }} = o in x + 1\n");
    let want = format!("{m}$ f : M @Int -> @Int = \\o => o |> \\ | .Yes.{{ x }} => x + 1 | _ => ???\n");
    assert_eq!(fixed(&src), Some(want));
    // A body ending in a construct that would take the new arm is parenthesized.
    let src = format!("{m}$ f : M @Int -> @Int = \\o => let .Yes.{{ x }} = o in let y = x in y\n");
    let want = format!("{m}$ f : M @Int -> @Int = \\o => o |> \\ | .Yes.{{ x }} => (let y = x in y) | _ => ???\n");
    assert_eq!(fixed(&src), Some(want));
    // The annotation would be lost, so an annotated `let` gets prose help only.
    assert_eq!(fixed(&format!("{m}$ f : M @Int -> @Int = \\o => let .Yes.{{ x }}: M @Int = o in x\n")), None);
}

#[test]
fn a_lambda_over_a_signature_bound_parameter_fixes_by_dropping_it() {
    let fixed = |src: &str| {
        with_checker(src, |checker, prog| {
            let err = checker.check_program(prog).err().expect("a lambda with a parameter too many");
            assert!(err.to_string().contains("already binds"), "{err}");
            let edits: Vec<utilities::Edit> = err.helps().iter().flat_map(|h| h.located_edits().unwrap_or_default()).cloned().collect();
            utilities::error::apply_edits(src, &edits)
        })
    };
    let m = "$ @mod T\n";
    assert_eq!(fixed(&format!("{m}$ g : {{}} -> @Int = \\_ => 5\n")), format!("{m}$ g : {{}} -> @Int = 5\n"));
    assert_eq!(
        fixed(&format!("{m}$ h : {{x: @Int, y: @Int}} -> @Int = \\p => p.x\n")),
        format!("{m}$ h : (p: {{x: @Int, y: @Int}}) -> @Int = p.x\n")
    );
    assert_eq!(
        fixed(&format!("{m}$ k : (a: @Int) -> @Int -> @Int = \\a n => a + n\n")),
        format!("{m}$ k : (a: @Int) -> @Int -> @Int = \\n => a + n\n")
    );
}

const ROPE: &str = "$ @mod T\n$ Rope : @Type = @union Leaf: {@Int}, Node: {Rope, Rope},\n\
    $ impl_ISeqView_for_Rope : @ISeqView Rope @Int = .{\n\
    \t.view = \\r => r |> \\ | Rope.Leaf.{ n } => SeqView.More.{ n, Rope.Node.{ r, r } } | _ => SeqView.Empty,\n}\n";

#[test]
fn mixing_variant_and_sequence_patterns_is_reported() {
    let (err, _) = coverage(&format!("{ROPE}$ f : Rope -> @Int = \\r => r |> \\ | Rope.Leaf.{{ n }} => 0 | [] => 1 | _ :: _ => 2\n"));
    assert!(err.contains("both its variants and sequence patterns") && err.contains("`Rope`"), "{err}");
    let only_seq = format!("{ROPE}$ f : Rope -> @Int = \\r => r |> \\ | [] => 1 | _ :: _ => 2\n");
    assert_eq!(coverage(&only_seq), (String::new(), vec![]));
    let catch_all = format!("{ROPE}$ f : Rope -> @Int = \\r => r |> \\ | Rope.Leaf.{{ n }} => 0 | [] => 1 | _ => 2\n");
    assert_eq!(coverage(&catch_all), (String::new(), vec![]));
    let apart = format!("{ROPE}$ f : {{Rope, Rope}} -> @Int = \\p => p |> \\ | {{Rope.Leaf.{{ n }}, _}} => 0 | {{Rope.Node.{{ a, b }}, []}} => 1 | {{_, _ :: _}} => 2\n");
    assert_eq!(coverage(&apart), (String::new(), vec![]));
}

#[test]
fn integer_ranges_cover_bounded_types() {
    let ok = "$ @mod T\n$ f : @Nat8 -> @Int = \\n => n |> \\ | 0 ... 127 => 0 | 128 ... 255 => 1\n";
    assert_eq!(coverage(ok), (String::new(), vec![]));
    let (err, _) = coverage("$ @mod T\n$ f : @Int8 -> @Int = \\n => n |> \\ | 0 ... => 0\n");
    assert!(err.contains("`-128 ... -1`"), "{err}");
    let signed = "$ @mod T\n$ f : @Int8 -> @Int = \\n => n |> \\ | -128 ... -1 => 1 | 0 ... => 2\n";
    assert_eq!(coverage(signed), (String::new(), vec![]));
    let (err, _) = coverage("$ @mod T\n$ f : @Nat8 -> @Int = \\n => n |> \\ | 0 ... 99 => 0 | 101 ... => 1\n");
    assert!(err.contains("does not cover `100`"), "{err}");
    let (err, _) = coverage("$ @mod T\n$ f : @Nat8 -> @Int = \\n => n |> \\ | 0 => 0 | 1 ... 9 => 1\n");
    assert!(err.contains("`10 ...`"), "{err}");
    let (_, w) = coverage("$ @mod T\n$ f : @Nat8 -> @Int = \\n => n |> \\ | 0 ... 200 => 0 | 100 ... 150 => 1 | _ => 2\n");
    assert_eq!(w.len(), 1, "{w:?}");
    let (_, w) = coverage("$ @mod T\n$ f : {@Nat8, Bool} -> @Int = \\p => p |> \\ | {0 ... 9, Bool.True} => 0 | {5, _} => 1 | {_, _} => 2\n");
    assert!(w.is_empty(), "{w:?}");
}

#[test]
fn sized_literals_must_fit_their_type() {
    let (err, _) = coverage("$ @mod T\n$ x : @Nat8 = 300\n");
    assert!(err.contains("INT_LITERAL_RANGE") && err.contains("300"), "{err}");
    let (err, _) = coverage("$ @mod T\n$ x : @Int8 = -129\n");
    assert!(err.contains("-129"), "{err}");
    let ok = "$ @mod T\n$ a : @Int8 = -128\n$ b : @Nat8 = 255\n$ c : @Nat8 = @cast 300\n";
    assert_eq!(coverage(ok), (String::new(), vec![]));
}

#[test]
fn a_mismatch_names_expected_and_found_the_right_way_round() {
    let text = rendered_errors("$ @mod M\n$ x : @Int = \"s\"\n");
    assert!(text.contains("expected @Int, found @Str"), "{text}");
    let text = rendered_errors("$ @mod M\n$ x = ((>): @Int -> @Int -> @Int)\n");
    assert!(text.contains("expected @Int, found Bool"), "{text}");
    assert!(text.contains("expected because of this annotation"), "{text}");
    assert!(text.contains("found type `@Int -> @Int -> Bool`"), "{text}");
}

#[test]
fn an_unknown_type_is_reported_before_the_errors_it_causes() {
    let ty = "$ @mod M\n$ MyTyp : @Type = @struct a: @Int, b: @Int\n";
    for body in ["$ x = Mytype.{1, 2}\n", "$ foo : MyType = .{1, 2}\n", "$ foo : MyType = .{.a = 1, .b = 2}\n"] {
        let text = rendered_errors(&format!("{ty}{body}"));
        assert!(text.contains("unknown type `My"), "{text}");
        assert!(text.contains("help: did you mean `MyTyp`?"), "{text}");
    }
}

#[test]
fn an_unknown_qualified_name_is_a_check_error() {
    let text = rendered_errors("$ @mod M\n$ x = CORE.no_such_function 1\n");
    assert!(text.contains("`CORE` has no value named `no_such_function`"), "{text}");
    let text = rendered_errors("$ @mod M\n$ x = NOWHERE.f 1\n");
    assert!(text.contains("no module or effect `NOWHERE`"), "{text}");
    assert_eq!(errors("$ @mod M\n$ x : @Int = TARGET.int_bits\n"), "");
    assert!(errors("$ @mod M\n$ x : @Str = TARGET.int_bits\n").contains("expected @Str"));
}

#[test]
fn applying_a_non_function_names_the_argument() {
    let src = "$ @mod M\n$ f : @Int -> @Int = \\x =>\n    x\n    1\n";
    let text = rendered_errors(src);
    assert!(text.contains("its type `@Int` is not a function"), "{text}");
    assert!(text.contains("- the argument"), "{text}");
    assert!(text.contains("help: if the argument is meant as a separate step"), "{text}");
}

#[test]
fn an_unbound_name_suggests_a_near_miss() {
    let text = rendered_errors("$ @mod M\n$ length : @Int = 1\n$ x = lenght\n");
    assert!(text.contains("help: did you mean `length`?"), "{text}");
}

#[test]
fn a_near_miss_instance_is_named_instead_of_none_in_scope() {
    let text = rendered_errors("$ @mod M\n$ x : @Vec @Int = \"a\" :: [1, 2]\n");
    assert!(text.contains("does not fit this use of `::`"), "{text}");
    assert!(text.contains("its second type parameter is"), "{text}");
    assert!(!text.contains("in scope"), "{text}");
}

const ROW_EFFECTS: &str = "$ @mod M\n\
     $ Log : @Effect = log : @Int -> {},\n\
     $ Gpu : @Effect = draw : @Int -> {},\n";

#[test]
fn a_row_prints_its_labels_and_an_unhandled_one_by_name() {
    let frame = format!("{ROW_EFFECTS}$ frame : @Int -> <Gpu, Log> @Int = \\x => log x; draw x; x\n");
    assert_eq!(type_of(&frame, "frame"), "@Int -> <Gpu, Log> @Int");
    let e = errors(&format!("{frame}$ g : @Int -> <Gpu> @Int = \\x => frame x\n"));
    assert!(e.contains("effect `Log` is performed but not handled"), "got: {e:?}");
}

#[test]
fn a_row_names_only_effects() {
    let e = errors(&format!(
        "{ROW_EFFECTS}$ N : @Type = @Int\n$ f : @Int -> <N> @Int = \\x => x\n"
    ));
    assert!(e.contains("type alias `N` is not an effect"), "got: {e:?}");
    let e = errors(&format!("{ROW_EFFECTS}$ f : &{{e: @Type}} -> @Int -> <Log e> @Int = \\x => x\n"));
    assert!(e.contains("effect `Log` takes no parameters"), "got: {e:?}");
}

// -- effect parameters (#291) ---------------------------------------------

const BOX_EFFECT: &str = "$ @mod M\n$ Box : (a: @Type) -> @Effect = take : @Int -> a,\n";

#[test]
fn an_effect_parameter_is_fixed_by_its_row() {
    let src = format!("{BOX_EFFECT}$ f : {{}} -> <Box @Int> @Int = Box.take 1 + Box.take 2\n");
    assert_eq!(type_of(&src, "f"), "{} -> <Box @Int> @Int");
}

#[test]
fn one_handler_serves_one_instance() {
    let src = format!(
        "{BOX_EFFECT}\
         $ f : {{}} -> <Box> @Int = let s : @Str = Box.take 0 in Box.take 1\n"
    );
    assert!(errors(&src).contains("expected @Int, found @Str"), "got: {:?}", errors(&src));
}

#[test]
fn an_operation_variable_is_opaque_in_the_handler() {
    let ok = "$ @mod M\n$ Put : @Effect = put : &{a: @Type} -> a -> {},\n\
              $ f : ({} -> <Put> {}) -> @Int = \\b => do b {} is k | Put.put x => k {} | u => 0\n";
    assert_eq!(errors(ok), "");
    let bad = "$ @mod M\n$ Put : @Effect = put : &{a: @Type} -> a -> {},\n\
               $ f : ({} -> <Put> {}) -> @Int = \\b => do b {} is k | Put.put x => x + 0 | u => 0\n";
    assert!(errors(bad).contains("`a` of `Put.put`"), "got: {:?}", errors(bad));
}

#[test]
fn a_universe_has_a_level() {
    // `@Type n` is the universe at level `n` (#538): levels compare by value,
    // and a bare `@Type` takes whatever level its use needs.
    let m = "$ @mod T\n$ f : @Type 1 -> @Int = \\_ => 0\n";
    assert_eq!(type_of(m, "f"), "@Type 1 -> @Int");
    assert_eq!(errors(&format!("{m}$ g : @Type (1 + 1) -> @Int = \\_ => 0\n$ h : @Type 2 -> @Int = g\n")), "");
    let e = errors(&format!("{m}$ g : @Type 2 -> @Int = f\n"));
    assert!(e.contains("universe level mismatch") && e.contains("expected 1, found 2"), "got: {e:?}");
    let any = "$ @mod T\n$ f : @Type -> @Int = \\_ => 0\n$ g : @Type 3 -> @Int = f\n";
    assert_eq!(errors(any), "");
    assert_eq!(type_of(any, "f"), "@Type -> @Int");
}

// Test [Frontend-Univ]
#[test]
fn a_universe_holds_the_types_one_level_below() {
    let applies = |src: &str| assert_eq!(errors(&format!("$ @mod T\n{src}")), "", "{src}");
    let blocked = |src: &str| {
        let e = errors(&format!("$ @mod T\n{src}"));
        assert!(e.contains("universe"), "{src}: got {e:?}");
    };
    applies("$ t : @Type 2 = @Type 1\n");
    blocked("$ t : @Type 1 = @Type 1\n");
    blocked("$ t : @Type 3 = @Type 1\n");
}

// Test [Frontend-Level-Polymorphism]
#[test]
fn a_signature_binds_its_levels() {
    let id = "$ @mod T\n$ id : &{u: @l} -> (t: @Type u) -> t -> t = \\x => x\n";
    let applies = |src: &str| assert_eq!(errors(&format!("{id}{src}")), "", "{src}");
    let blocked = |src: &str, want: &str| {
        let e = errors(&format!("{id}{src}"));
        assert!(e.contains(want), "{src}: got {e:?}");
    };
    applies("$ n : @Int = id @Int 3\n");
    applies("$ n : @Int = id &{.u = 1} @Int 3\n");
    blocked("$ n : @Int = id &{.u = 2} @Int 3\n", "universe level mismatch");
    applies("$ g : &{v: @l} -> (t: @Type v) -> t -> t = \\x => id &{.u = v} t x\n");
    blocked("$ g : &{v: @l} -> (t: @Type v) -> t -> t = \\x => id &{.u = w} t x\n", "the level `w` is not bound");
    // The body may not fix a named level.
    blocked("$ count : (t: @Type 1) -> @Int = 0\n$ f : &{u: @l} -> (t: @Type u) -> @Int = count t\n", "needs `u` to be `1`");
    // An `if` makes the constraints exact; without one they are inferred.
    let need = "$ Pair : (a: @Type) -> (b: @Type) -> @Type = {a, b}\n$ need : &{w: @l} -> (t: @Type w) -> (p: @Type w) -> @Int = 0\n";
    let body = "(a: @Type u) -> (b: @Type v) -> @Int = need (Pair a b) a\n";
    applies(&format!("{need}$ f : &{{u: @l, v: @l if v <= u}} -> {body}"));
    applies(&format!("{need}$ f : &{{u: @l, v: @l}} -> {body}$ k : @Int = f (@Type 1) @Int\n"));
    blocked(&format!("{need}$ f : &{{u: @l, v: @l}} -> {body}$ k : @Int = f @Int (@Type 1)\n"), "universe");
    blocked(&format!("{need}$ f : &{{u: @l, v: @l if u <= v}} -> {body}"), "which its `if` does not entail");
    blocked("$ f : &{u: @l, v: @l if u < v && v < u} -> (t: @Type u) -> @Int = 0\n", "cannot all hold");
}

// Test [Frontend-Level-Polymorphism]
#[test]
fn a_recursive_use_meets_the_levels_its_body_bounds() {
    // Inside its own group a definition is polymorphic in types and
    // monomorphic in levels, so a recursive use sees what the body needs (#630).
    let count = "$ @mod T\n$ count : (t: @Type 1) -> @Int = 0\n";
    let applies = |src: &str| assert_eq!(errors(&format!("{count}{src}")), "", "{src}");
    let blocked = |src: &str| {
        let e = errors(&format!("{count}{src}"));
        assert!(e.contains("universe level mismatch"), "{src}: got {e:?}");
    };
    let body = "@Int -> @Int = \\n => if n == 0 => count t else";
    applies(&format!("$ r : &{{t: @Type}} -> {body} r &{{.t = @Int}} (n - 1)\n"));
    applies(&format!("$ r : &{{t: @Type}} -> {body} r &{{.t = {{@Int, @Str}}}} (n - 1)\n"));
    applies(&format!("$ r : (t: @Type) -> {body} r @Str (n - 1)\n"));
    applies("$ r : &{u: @l} -> (t: @Type u) -> @Int -> @Int = \\n => if n == 0 => 0 else r t (n - 1)\n");
    blocked(&format!("$ r : &{{t: @Type}} -> {body} r &{{.t = @Type 1}} (n - 1)\n"));
    blocked(&format!("$ r : (t: @Type) -> {body} r (@Type 1) (n - 1)\n"));
    blocked(&format!("$ r : &{{t: @Type}} -> {body} s &{{.t = @Type 1}} n\n$ s : &{{t: @Type}} -> @Int -> @Int = \\n => r &{{.t = t}} n\n"));
    // Outside the group the levels are polymorphic again.
    applies("$ r : &{t: @Type} -> @Int -> @Int = \\n => if n == 0 => 0 else r &{.t = t} (n - 1)\n\
             $ a : @Int = r &{.t = @Int} 1\n$ b : @Int = r &{.t = @Type 1} 1\n");
}

/// An explicit `&{.f = e}` argument is the expression written, read by
/// its field's sort: a type, a size or a level.
#[test]
fn ctx_arguments_are_read_by_their_fields_sort() {
    let decls = "$ @mod T\n$ first : &{t: @Type} -> t -> t -> t = \\x _ => x\n\
                 $ below : &{n: @Nat} -> @Int = 0\n$ Same : @Type = @Int\n$ ten : @Nat = 10\n";
    let applies = |src: &str| assert_eq!(errors(&format!("{decls}{src}")), "", "{src}");
    let blocked = |src: &str, want: &str| {
        let e = errors(&format!("{decls}{src}"));
        assert!(e.contains(want), "{src}: got {e:?}");
    };
    applies("$ n : @Int = first &{.t = @Int} 1 2\n");
    applies("$ n : @Int = first &{.t = Same} 1 2\n");
    applies("$ p : {@Int, @Int} = first &{.t = {@Int, @Int}} {1, 2} {3, 4}\n");
    applies("$ f : @Int -> @Int = first &{.t = @Int -> @Int} (\\x => x) (\\x => x)\n");
    applies("$ g : &{s: @Type} -> s -> s = \\x => first &{.t = s} x x\n");
    applies("$ v : @Tensor 2 @Int = first &{.t = @Tensor 2 @Int} [1, 2] [3, 4]\n");
    blocked("$ n : @Int = first &{.t = Nope} 1 2\n", "unknown type `Nope`");
    blocked("$ n : @Int = first &{.t = 5} 1 2\n", "expected a type");
    applies("$ a : @Int = below &{.n = 2 + 3}\n");
    applies("$ a : @Int = below &{.n = ten * 2}\n");
    applies("$ f : &{m: @Nat} -> @Int = below &{.n = m + 1}\n");
    blocked("$ f : @Int -> @Int = \\x => below &{.n = x}\n", "a size that is a run-time value");
    // The checks of a written type apply: names, arity, imports, levels.
    applies("$ n : @Int = let k = 2 in below &{.n = k + 1}\n");
    applies("$ v : {@Str, @Int} = first &{.t = {@Str, @Int}} {\"a\", 1} {\"b\", 2}\n");
    blocked("$ n : @Int = first &{.t = elem} 1 2\n", "`elem` is not bound");
    blocked("$ Box : (t: @Type) -> @Type = @struct val: t,\n$ n : @Int = first &{.t = Box} 1 2\n", "takes 1 parameter(s) but 0 were given");
}

/// An argument at a declared type's `@Nat` parameter is read as a size, so
/// a transparent `let` of a size stands there, in an annotation as in an
/// explicit `&` argument.
// Test [Frontend-Let-Transparent]
#[test]
fn a_let_of_a_size_is_a_declared_size_argument() {
    let decls = "$ @mod T\n$ Sized : (n: @Nat) -> @Type = @struct v: @Tensor n @Int,\n\
                 $ first : &{t: @Type} -> t -> t -> t = \\x _ => x\n";
    let applies = |src: &str| assert_eq!(errors(&format!("{decls}{src}")), "", "{src}");
    let blocked = |src: &str, want: &str| {
        let e = errors(&format!("{decls}{src}"));
        assert!(e.contains(want), "{src}: got {e:?}");
    };
    applies("$ a : @Int = let k = 2 in let s : Sized k = Sized.{ .v = [1, 2] } in 0\n");
    applies("$ a : @Int = let k = 2 in let s = first &{.t = Sized k} Sized.{ .v = [1, 2] } Sized.{ .v = [3, 4] } in 0\n");
    blocked("$ a : @Int = let k = 3 in let s : Sized k = Sized.{ .v = [1, 2] } in 0\n", "expected `3`, found `2`");
}

/// The levels a signature states show in its printed type: a constant level,
/// the `&` level fields with their `if`, and the levels named there. An
/// unnamed level stays the bare `@Type` it was written as.
#[test]
fn a_signature_shows_its_levels() {
    let src = "$ @mod T
$ count : (t: @Type 1) -> @Int = 0
$ any : (t: @Type) -> @Int = 0
$ up : &{u: @l} -> (t: @Type (u + 1)) -> t -> t = \\x => x
$ two : &{u: @l, v: @l if v < u && u == @max u v} -> (t: @Type u) -> (s: @Type (@max u v)) -> @Int = 0
";
    let shown = with_checker(src, |checker, prog| {
        checker.check_program(prog).unwrap_or_else(|e| panic!("{}", e.render(src, "test.ares")));
        checker.own_values().iter().map(|(n, t)| format!("{n} : {}", checker.show_decl(*n, *t))).collect::<Vec<_>>()
    });
    assert_eq!(
        shown,
        [
            "count : (t: @Type 1) -> @Int",
            "any : (t: @Type) -> @Int",
            "up : &{u: @l} -> (t: @Type (u + 1)) -> t -> t",
            "two : &{u: @l, v: @l if v < u && u == @max u v} -> (t: @Type u) -> (s: @Type (@max u v)) -> @Int",
        ]
    );
}

// Test [Frontend-Data-Level]
#[test]
fn a_declared_type_lives_in_the_universe_of_its_members() {
    let applies = |src: &str| assert_eq!(errors(&format!("$ @mod T\n{src}")), "", "{src}");
    let blocked = |src: &str, want: &str| {
        let e = errors(&format!("$ @mod T\n{src}"));
        assert!(e.contains(want), "{src}: got {e:?}");
    };
    applies("$ Big : @Type 2 = @struct t: @Type 1,\n$ b : @Type 2 = Big\n");
    blocked("$ Small : @Type 1 = @struct t: @Type 1,\n", "too large for the universe `@Type 1`");
    // A bare `@Type` is the least universe holding every member, so a
    // parameter's level carries through.
    applies("$ L : (t: @Type) -> @Type = @union N: {}, C: {t, L t},\n$ k : @Type 2 = L (@Type 1)\n");
    blocked("$ L : (t: @Type) -> @Type = @union N: {}, C: {t, L t},\n$ k : @Type 1 = L (@Type 1)\n", "universe");
    // A constructor that stores a type is large.
    blocked("$ P : @Type = @union P: &{a: @Type} -> {a} -> P,\n$ k : @Type 1 = P\n", "universe");
    // A stated universe bounds a parameter, at a written use and a construction.
    let boxed = "$ Box : (t: @Type) -> @Type 1 = @struct x: t,\n";
    applies(&format!("{boxed}$ k : @Type 1 = Box @Int\n"));
    blocked(&format!("{boxed}$ k : @Type 1 = Box (@Type 1)\n"), "universe");
    blocked(&format!("{boxed}$ x : @Int = Box.{{ .x = @Int }} |> \\_ => 0\n"), "universe");
}

// Test [Frontend-Effect-Level]
#[test]
fn an_effectful_arrow_lives_with_its_effects() {
    let count = "$ @mod T\n$ count : (t: @Type 1) -> @Int = 0\n";
    let applies = |src: &str| assert_eq!(errors(&format!("{count}{src}")), "", "{src}");
    let blocked = |src: &str| {
        let e = errors(&format!("{count}{src}"));
        assert!(e.contains("universe"), "{src}: got {e:?}");
    };
    applies("$ Ask : @Effect = ask : {} -> @Int,\n$ c : @Int = count ({} -> <Ask> @Int)\n");
    // An operation generic in a type ranges over a universe, so its effect is large.
    blocked("$ Exn : @Effect = throw : &{a: @Type} -> @Str -> a,\n$ c : @Int = count ({} -> <Exn> @Int)\n");
    // An effect's arguments count.
    blocked("$ St : (s: @Type) -> @Effect = get : {} -> s,\n$ c : @Int = count ({} -> <St (@Type 1)> @Int)\n");
    // An effect variable counts as the effect it is solved to, at its arguments.
    let run = "$ small : &{t: @Type 1} -> t -> @Int = \\_ => 0\n\
               $ run : &{l: @Effect} -> ({} -> <l> @Int) -> @Int = \\g => small g\n";
    applies(&format!("{run}$ Ask : @Effect = ask : {{}} -> @Int,\n$ c : @Int = run (\\_ => Ask.ask {{}})\n"));
    blocked(&format!("{run}$ Exn : @Effect = throw : &{{a: @Type}} -> @Str -> a,\n$ c : @Int = run (\\_ => Exn.throw \"no\")\n"));
    blocked(&format!("{run}$ Exn : @Effect = throw : &{{a: @Type}} -> @Str -> a,\n$ c : @Int = run &{{.l = Exn}} (\\_ => Exn.throw \"no\")\n"));
    let st = "$ St : (s: @Type) -> @Effect = get : {} -> s,\n";
    applies(&format!("{run}{st}$ c : @Int = run &{{.l = St @Int}} (\\_ => St.get {{}})\n"));
    blocked(&format!("{run}{st}$ c : @Int = run &{{.l = St (@Type 1)}} (\\_ => 0)\n"));
}

// Test [Frontend-Positivity]
#[test]
fn a_declared_type_occurs_in_its_fields_strictly_positively() {
    let applies = |src: &str| assert_eq!(errors(&format!("$ @mod T\n{src}")), "", "{src}");
    let blocked = |src: &str, want: &str| {
        let e = errors(&format!("$ @mod T\n{src}"));
        assert!(e.contains("NON_POSITIVE_TYPE") && e.contains(want), "{src}: got {e:?}");
    };
    // A field, the result of a function or a computation, a tuple, a record.
    applies("$ R : @Type = @struct a: R, b: @Int -> R, c: { @Int, R }, d: { x: R }, e: {} -> <@IO> R,\n");
    applies("$ S : (e: @Row) -> @Type = @union Done: {}, More: { @Int -> <e> S e },\n");
    blocked("$ Bad : @Type = @union Mk: { Bad -> Bad },\n", "`Bad` occurs to the left of an arrow");
    blocked("$ Bad : @Type = @struct f: (Bad -> @Int) -> @Int,\n", "to the left of an arrow");
    // Nested through a type that holds its parameter positively, found as a
    // greatest fixpoint over that type's own recursion.
    applies("$ L : (a: @Type) -> @Type = @union N: {}, C: { a, L a },\n$ Rose : @Type = @union Node: L Rose,\n");
    applies("$ V : @Type = @union Mk: { @Vec V, @Tensor 2 V, @Future V }, End: {},\n");
    blocked("$ P : (a: @Type) -> @Type = @struct f: a -> {},\n$ T : @Type = @union Mk: P (P T), End: {},\n", "occurs under `P`");
    // A location's parameter types the store, not the value: held anywhere.
    applies("$ Node : @Type = @struct value: @Int, next: @TVar (Opt Node), inbox: @Chan Node,\n");
    applies("$ C : @Type = @struct f: @TVar C -> @Int, g: @TVar (C -> @Int),\n");
    blocked("$ T : @Type = @union Mk: { T ~ T }, End: {},\n", "occurs in a proposition");
    // An effect whose operation reaches the type through another declaration.
    blocked(
        "$ S : @Type = @union P: { Bool -> <Ui> S }, D: {},\n$ M : @Type = @struct s: S,\n$ Ui : @Effect = get : {} -> M,\n",
        "`Ui` occurs in the effects",
    );
    // Through each other, and through an effect whose operation mentions the type.
    blocked("$ A : @Type = @union Mk: { B -> @Int }, End: {},\n$ B : @Type = @union W: A,\n", "`B` occurs to the left of an arrow in the declaration of `A`");
    blocked("$ G : @Effect = get : {} -> T,\n$ T : @Type = @union Mk: { {} -> <G> T }, End: {},\n", "`G` occurs in the effects");
    blocked("$ St : (s: @Type) -> @Effect = get : {} -> s,\n$ T : @Type = @union Mk: { {} -> <St T> T }, End: {},\n", "in the effects");
    // Not in an index, nor in an argument of its own occurrence.
    blocked("$ E : @Type -> @Type = @union I: { @Int } -> E @Int,\n$ T : @Type = @union Mk: E T, End: {},\n", "in an index of `E`");
    blocked("$ B : (a: @Type) -> @Type = @union L: {}, F: { a, B (B a) },\n", "in an argument of `B`");
    // A non-uniform occurrence is still strictly positive.
    applies("$ N : (a: @Type) -> @Type = @union L: {}, F: { a, N { a, a } },\n");
}

// Test [Frontend-Effect-Label-Var]
#[test]
fn an_effect_variable_is_one_effect_solved_only_when_unique() {
    let decls = "$ @mod T\n$ Ask : @Effect = ask : {} -> @Int,\n$ Tell : @Effect = tell : @Int -> {},\n\
                 $ one : &{l: @Effect} -> ({} -> <l> @Int) -> <l> @Int = \\g => g {}\n\
                 $ pass : &{l: @Effect, e: @Row} -> ({} -> <l | e> @Int) -> <l | e> @Int = \\g => g {}\n";
    let applies = |src: &str| assert_eq!(errors(&format!("{decls}{src}")), "", "{src}");
    let blocked = |src: &str, why: &str| {
        let e = errors(&format!("{decls}{src}"));
        assert!(e.contains(why), "{src}: got {e:?}");
    };
    // A row of one effect decides `l`.
    applies("$ a : {} -> <Ask> @Int = one <| \\_ => ask {}\n");
    // A label variable is a whole effect: `<l>` holds one.
    blocked("$ a : {} -> <Ask, Tell> @Int = one <| \\_ => let n = ask {} in tell n; n\n", "not handled");
    // Two effects leave `l` open until the use names it.
    blocked("$ a : {} -> <Ask, Tell> @Int = pass <| \\_ => let n = ask {} in tell n; n\n", "cannot tell which effect");
    applies("$ a : {} -> <Ask, Tell> @Int = pass &{.l = Tell} <| \\_ => let n = ask {} in tell n; n\n");
    // Inside its body, `l` is an effect of its own.
    applies("$ h : &{l: @Effect} -> ({} -> <Ask, l> @Int) -> <l> @Int = \\g => do g {} is k | ask u => k 1\n");
    blocked("$ h : &{l: @Effect} -> ({} -> <l> @Int) -> <l> @Int = \\g => g {} + ask {}\n", "not handled");
    // A rigid label variable shows by its signature's name.
    blocked("$ h : &{lab: @Effect} -> ({} -> <lab> @Int) -> <Ask> @Int = \\g => g {}\n", "effect `lab` is performed");
}

#[test]
fn constructor_and_operation_variables_are_bound_in_their_ctx() {
    let m = "$ @mod T\n";
    let fixed = |src: &str| {
        with_checker(src, |checker, prog| {
            let err = checker.check_program(prog).err().expect("an unbound name");
            assert!(err.to_string().contains("is not bound"), "{err}");
            let edits: Vec<utilities::Edit> = err.helps().iter().flat_map(|h| h.located_edits().unwrap_or_default()).cloned().collect();
            utilities::error::apply_edits(src, &edits)
        })
    };
    let vec = |cons: &str| format!("{m}$ Vec : (a: @Type) -> @Nat -> @Type = @union Nil: {{}} -> Vec a 0, Cons: {cons}\n");
    assert_eq!(
        fixed(&vec("{a, Vec a n} -> Vec a (n + 1)")),
        vec("&{n: @Nat} -> {a, Vec a n} -> Vec a (n + 1)")
    );
    let pair = |both: &str| format!("{m}$ E : @Type -> @Type = @union Lit: {{@Int}} -> E @Int, Both: {both}\n");
    assert_eq!(
        fixed(&pair("&{a: @Type} -> {E a, E b} -> E {a, b}")),
        pair("&{a: @Type, b: @Type} -> {E a, E b} -> E {a, b}")
    );
    let exn = |throw: &str| format!("{m}$ Exn : @Effect = throw : {throw},\n");
    assert_eq!(fixed(&exn("@Str -> a")), exn("&{a: @Type} -> @Str -> a"));
    // Bound, they check, and a built value carries the size its binder names.
    let src = format!(
        "{}$ two : Vec @Int 2 = Vec.Cons.{{ 1, Vec.Cons.{{ 2, Vec.Nil }} }}\n",
        vec("&{n: @Nat} -> {a, Vec a n} -> Vec a (n + 1)")
    );
    assert_eq!(errors(&src), "");
    let src = format!("{}$ f : @Int -> <Exn> @Str = \\n => Exn.throw \"no\"\n", exn("&{a: @Type} -> @Str -> a"));
    assert_eq!(errors(&src), "");
}

#[test]
fn a_handler_cannot_resume_with_a_value_of_its_own() {
    let src = "$ @mod M\n$ Exn : @Effect = throw : &{a: @Type} -> @Int -> a,\n\
               $ ok : @Int = do Exn.throw 1 + 2 is k | Exn.throw n => n\n\
               $ bad : @Int = do Exn.throw 1 + 2 is k | Exn.throw n => k n\n";
    let e = errors(src);
    assert!(e.contains("expected `a` of `Exn.throw`") && e.contains("found @Int"), "got: {e:?}");
}

#[test]
fn mutual_recursion_keeps_a_row_parameter_open() {
    let src = "$ @mod M\n\
               $ St : (e: @Row) -> @Type = @union Done: @Int, More: ({} -> <e> St e),\n\
               $ serve : &{e: @Row} -> St e -> @Int -> <e> @Int = \\st s =>\n\
               \tst |> \\ | St.Done.{ r } => r + s | St.More.{ k } => step k s\n\
               $ step : &{e: @Row} -> ({} -> <e> St e) -> @Int -> <e> @Int = \\k s => serve (k {}) s\n";
    // A bare row variable is not printed; a closed one would show as `St <>`.
    assert_eq!(type_of(src, "serve"), "St a -> @Int -> @Int");
    assert_eq!(type_of(src, "step"), "({} -> St a) -> @Int -> @Int");
}

/// Reflection reports members in source order with their types as source, and
/// marks a type whose `!` entries are not spliced in yet as pending.
#[test]
fn reflection_reports_member_sources_and_pending_types() {
    let src = "$ @mod M\n\
               $ Big : (a: @Type) -> @Type = @union D: {}, C: { n: @Int, a }, B: @Vec (@Vec a), A\n\
               $ P : (b: @Type) -> (e: @Row) -> (n: @Nat) -> @Type = @struct f: b -> <Log, State @Int | e> @Int, g: @Vec (@Tensor (2 * n + 1) {@Int, {}})\n\
               $ Q : @Type = @struct !gen {}, x: @Int\n";
    let (ast, prog) = crate::parse_into(Ast::new(), src).expect("parse");
    let mut checker = Checker::new(&ast, std::rc::Rc::new(crate::Types::new()));
    checker.set_lenient(true);
    let _ = checker.check_program(&prog);
    let resolved = crate::collect_resolved(std::slice::from_ref(&checker));
    let reflect = resolved.declarations.reflect();
    let big = &reflect.unions.iter().find(|(_, n, _)| n == "Big").expect("Big reflected").2;
    let variants: Vec<(&str, usize, &str)> = big.members.iter().map(|(t, n, p)| (t.as_str(), *n, p.as_str())).collect();
    assert_eq!(
        variants,
        [("D", 0, ""), ("C", 2, "{n: @Int, a}"), ("B", 1, "{@Vec (@Vec a)}"), ("A", 0, "")]
    );
    let p = &reflect.structs.iter().find(|(_, n, _)| n == "P").expect("P reflected").2;
    let fields: Vec<&str> = p.members.iter().map(|(_, t)| t.as_str()).collect();
    assert_eq!(fields, ["b -> <Log, State @Int | e> @Int", "@Vec (@Tensor (2 * n + 1) {@Int, {}})"]);
    assert!(!p.pending);
    let q = &reflect.structs.iter().find(|(_, n, _)| n == "Q").expect("Q reflected").2;
    assert!(q.pending);
}

#[test]
fn sizes_are_normalised_before_a_variable_binds() {
    // `n * 1` is the size `n`, not a binding of `n` to `n * 1` (a cycle).
    let src = "$ @mod M\n\
               $ one : &{n: @Nat} -> @Tensor (n * 1) @Int -> @Tensor n @Int = \\x => x\n\
               $ zero : &{n: @Nat} -> @Tensor n @Int -> @Tensor (n + 0) @Int = \\x => x\n\
               $ comm : &{n: @Nat, m: @Nat} -> @Tensor (n + m) @Int -> @Tensor (m + n) @Int = \\x => x\n";
    assert_eq!(errors(src), "");
    let src = "$ @mod M\n$ succ : &{n: @Nat} -> @Tensor n @Int -> @Tensor (n + 1) @Int = \\x => x\n";
    assert!(errors(src).contains("size mismatch"), "{}", errors(src));
}

#[test]
fn a_size_equation_solves_once_equal_terms_cancel() {
    // `n + 1 = 5` is `n = 4`; `2 * n = 6` waits until the result fixes `n`.
    let src = "$ @mod M\n\
               $ head1 : &{n: @Nat} -> @Tensor (n + 1) @Int -> @Int = \\t => head1 t\n\
               $ a : @Tensor 5 @Int -> @Int = \\x => head1 x\n\
               $ half : &{n: @Nat} -> @Tensor (2 * n) @Int -> @Tensor n @Int = \\x => half x\n\
               $ c : @Tensor 6 @Int -> @Tensor 3 @Int = \\x => half x\n";
    assert_eq!(errors(src), "");
}

#[test]
fn a_postponed_size_equation_wakes_when_a_variable_is_solved() {
    // `n + m = 5` has no unique solution until `n` is known.
    let drop = "$ @mod M\n\
                $ drop : &{n: @Nat, m: @Nat} -> @Tensor (n + m) @Int -> @Tensor n @Int -> @Tensor m @Int = \\x y => drop x y\n";
    let ok = format!("{drop}$ b : @Tensor 5 @Int -> @Tensor 2 @Int -> @Tensor 3 @Int = \\x y => drop x y\n");
    assert_eq!(errors(&ok), "");
    let bad = format!("{drop}$ b : @Tensor 5 @Int -> @Tensor 7 @Int -> @Tensor 3 @Int = \\x y => drop x y\n");
    assert!(errors(&bad).contains("size mismatch"), "{}", errors(&bad));
    let open = format!("{drop}$ e : @Tensor 5 @Int -> @Int = \\x => let r = drop x in 0\n");
    assert!(errors(&open).contains("cannot solve the size equation `5 = a + b`"), "{}", errors(&open));
}

/// The type of `name` as `ares check` prints it, its variables named as its
/// signature names them.
fn decl_of(src: &str, name: &str) -> String {
    with_checker(src, |checker, prog| {
        checker.check_program(prog).unwrap_or_else(|e| panic!("{}", e.render(src, "test.ares")));
        let values = checker.own_values();
        let (n, t) = values.iter().find(|(n, _)| n.as_str() == name).expect("name present");
        checker.show_decl(*n, *t)
    })
}

/// What a proposition test checks: a module that must check, and one that
/// must fail with an error whose rendering, notes included, contains `want`.
fn proposition_cases(prelude: &str) -> (impl Fn(&str), impl Fn(&str, &str)) {
    let (a, b) = (prelude.to_string(), prelude.to_string());
    let applies = move |src: &str| assert_eq!(errors(&format!("$ @mod T\n{a}{src}")), "", "{src}");
    let blocked = move |src: &str, want: &str| {
        let e = rendered_errors(&format!("$ @mod T\n{b}{src}"));
        assert!(e.contains(want), "{src}: got {e:?}");
    };
    (applies, blocked)
}

// Test [Frontend-Eq-Form]
#[test]
fn an_equality_is_a_proposition() {
    let (applies, blocked) = proposition_cases("");
    applies("$ P : @Type 0 = 1 ~ 1\n");
    applies("$ P : @Type 0 = @Int ~ @Str\n");
    applies("$ P : (n: @Nat) -> @Type 0 = n + 1 ~ 1 + n\n");
    blocked("$ P : @Type 1 = 1 ~ 1\n", "universe level mismatch");
    blocked("$ P : @Type 0 = @Int ~ 3\n", "the sides of `~` are a type and a size");
    blocked("$ P : @Type 0 = @Int ~ @Type 1\n", "universe level mismatch between the sides of `~`");
    blocked("$ P : @Str -> @Int = \\s => let p : s ~ s = @refl s in 0\n", "a run-time value in a type");
    // A bare `@Type` ranges over data, so a proposition is not one of its values.
    blocked("$ id : (t: @Type) -> t -> t = \\x => x\n$ c : 1 ~ 1 = id (1 ~ 1) (@refl 1)\n", "universe level mismatch in the universe of a type variable");
    applies("$ id : (t: @Type 0) -> t -> t = \\x => x\n$ c : 1 ~ 1 = id (1 ~ 1) (@refl 1)\n");
    blocked("$ (~) : @Int -> @Int -> @Int = \\l r => l - r\n", "cannot be redefined");
}

/// The prelude of the tests of proposition fields: a definition with one.
const BELOW_FOUR: &str = "$ below : &{n: @Nat, ok: n < 4} -> @Int = 1\n";

// Test [Frontend-Prop-Field]
#[test]
fn a_proposition_field_is_proved_at_each_use() {
    let (applies, blocked) = proposition_cases(BELOW_FOUR);
    // By computing it.
    applies("$ a : @Int = below &{.n = 3}\n");
    applies("$ g : &{n: @Nat, a: @Type, ok: 2 < n} -> @Tensor n a -> @Int = \\_ => 1\n$ a : @Int = g [1, 2, 3]\n");
    blocked("$ a : @Int = below &{.n = 4}\n", "cannot prove `4 < 4`, the `&` field `ok` of `below`");
    blocked("$ a : @Int = below &{.n = 4}\n", "it computes to `false`");
    // From the definition's own proof fields, read as literals.
    applies("$ f : &{m: @Nat, p: m < 4} -> @Int = below &{.n = m}\n");
    applies("$ f : &{m k: @Nat, p: m < 4 && k < 2} -> @Int = below &{.n = m}\n");
    applies("$ f : &{m: @Nat, p: not (4 <= m)} -> @Int = below &{.n = m}\n");
    applies("$ f : &{m k: @Nat, p: m ~ k, q: k < 4} -> @Int = below &{.n = m}\n");
    blocked("$ f : &{m: @Nat} -> @Int = below &{.n = m}\n", "no hypothesis is in scope");
    blocked("$ f : &{m: @Nat, p: m < 2} -> @Int = below &{.n = m + 1}\n", "hypotheses in scope: `m < 2`");
    blocked("$ f : &{m k: @Nat, p: m < 4 || k < 4} -> @Int = below &{.n = m}\n", "cannot prove `m < 4`");
    // Contradictory hypotheses prove anything.
    applies("$ f : &{m: @Nat, p: m < 2, q: 2 <= m} -> @Int = below &{.n = 9}\n");
    // Given explicitly, it is checked as a proof; a hole shows the goal.
    applies("$ a : @Int = below &{.n = 2, .ok = @refl true}\n");
    applies("$ f : &{m: @Nat, p: m < 4} -> @Int = below &{.n = m, .ok = p}\n");
    blocked("$ a : @Int = below &{.n = 6, .ok = @refl true}\n", "`6 < 4` and `true` do not compute to one value");
    blocked("$ f : &{m: @Nat, p: m < 4} -> @Int = below &{.n = m, .ok = ???}\n", "hole `???` has type `m < 4`");
    blocked("$ f : &{m: @Nat, p: m < 4} -> @Int = below &{.n = m, .ok = ???}\n", "hypotheses in scope: `m < 4`");
    // With an instance field too, each is solved its own way.
    applies("$ h : &{t: @Type, n: @Nat, o: IOrd t, ok: n < 2} -> t -> t -> Bool = \\x y => x < y\n$ a : Bool = h &{.n = 1} 3 4\n");
    blocked("$ h : &{t: @Type, n: @Nat, o: IOrd t, ok: n < 2} -> t -> t -> Bool = \\x y => x < y\n$ a : Bool = h &{.n = 2} 3 4\n", "cannot prove `2 < 2`");
}

// Test [Frontend-Branch-Hypothesis]
#[test]
fn a_branch_proves_what_it_tested() {
    let (applies, blocked) = proposition_cases(BELOW_FOUR);
    applies("$ f : &{m: @Nat} -> @Int = if m < 4 => below &{.n = m} else 0\n");
    applies("$ f : &{m: @Nat} -> @Int = if 4 <= m => 0 else below &{.n = m}\n");
    applies("$ f : &{m k: @Nat} -> @Int = if k < 9 && m < 4 => below &{.n = m} else 0\n");
    applies("$ f : &{m: @Nat} -> @Int = if m < 4 => (if 4 <= m => below &{.n = 7} else 1) else 0\n");
    blocked("$ f : &{m: @Nat} -> @Int = if m < 4 => 0 else below &{.n = m}\n", "hypotheses in scope: `(m < 4) ~ false`");
    // A match arm knows the literal it matched, a catch-all the ones it did not.
    applies("$ f : &{m: @Nat} -> @Int = m |> \\ | 2 => below &{.n = m} | _ => 0\n");
    applies("$ f : &{m: @Nat} -> @Int = m |> \\ | 9 => 0 | _ => 1\n");
    applies("$ f : &{m: @Nat} -> @Int = m |> \\ | _ if m < 4 => below &{.n = m} | _ => 0\n");
    blocked("$ f : &{m: @Nat} -> @Int = m |> \\ | 7 => below &{.n = m} | _ => 0\n", "it computes to `false`");
    blocked("$ f : &{m: @Nat} -> @Int = m |> \\ | 2 => 0 | _ => below &{.n = m}\n", "hypotheses in scope: `(m == 2) ~ false`");
    // A branch on a run-time value adds nothing.
    blocked("$ f : &{m: @Nat} -> @Int -> @Int = \\x => if x < 4 => below &{.n = m} else 0\n", "no hypothesis is in scope");
}

// Test [Frontend-Prop-Impredicative]
#[test]
fn a_function_into_propositions_is_a_proposition() {
    let (applies, blocked) = proposition_cases("");
    applies("$ P : @Type 0 = @Type 1 -> 1 ~ 1\n");
    applies("$ Q : @Type 1 = 1 ~ 1 -> @Int\n");
    blocked("$ R : @Type 0 = @Int -> @Int\n", "universe level mismatch");
}

// Test [Frontend-Refl]
#[test]
fn refl_proves_what_computes_to_one_value() {
    let (applies, blocked) = proposition_cases("");
    applies("$ z : (n: @Nat) -> n + 0 ~ n = @refl n\n");
    applies("$ c : (n: @Nat) -> (m: @Nat) -> n + m ~ m + n = @refl (n + m)\n");
    applies("$ i : @Int ~ @Int = @refl @Int\n");
    blocked("$ w : 1 ~ 2 = @refl 1\n", "`1` and `2` do not compute to one value");
    blocked("$ w : (n: @Nat) -> (m: @Nat) -> n ~ m = @refl n\n", "needs `m` and `n` to be the same");
    blocked("$ w : @Int ~ @Int = @refl\n", "`@refl` takes 1 argument(s), found 0");
}

// Test [Frontend-Transport]
#[test]
fn transport_moves_a_proof_along_an_equality() {
    let (applies, blocked) = proposition_cases("");
    applies("$ sym : (n: @Nat) -> (m: @Nat) -> n ~ m -> m ~ n = \\e => @transp n (\\k => k ~ n) (@refl n) m e\n");
    applies(
        "$ trans : (a: @Nat) -> (b: @Nat) -> (c: @Nat) -> a ~ b -> b ~ c -> a ~ c = \\e f => @transp b (\\k => a ~ k) e c f\n",
    );
    blocked(
        "$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> @Int = \\e => @transp n (\\k => @Tensor k @Int) 0 m e\n",
        "a `@transp` motive returns a proposition, but this one returns `@Tensor n @Int`",
    );
    blocked("$ t : (n: @Nat) -> n ~ 1 = @transp n (\\k => k ~ n) (@refl n) 1 (@refl n)\n", "the body of `t` needs `n` to be `1`");
}

// Test [Frontend-Transport]
#[test]
fn a_transport_motive_may_be_a_type_level_function() {
    let fns = "$ Pos : (n: @Nat) -> @Type 0 = 0 < n\n$ Lt : (a: @Nat) -> (b: @Nat) -> @Type 0 = a < b\n$ Row : (n: @Nat) -> @Type = @Tensor n @Int\n";
    let (applies, blocked) = proposition_cases(fns);
    applies("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> Pos n -> Pos m = \\q p => @transp n Pos p m q\n");
    applies("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> 0 < n -> 0 < m = \\q p => @transp n Pos p m q\n");
    applies("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> 2 < n -> Lt 2 m = \\q p => @transp n (Lt 2) p m q\n");
    applies("$ t : Pos 3 = @transp 3 Pos (@refl true) 3 (@refl 3)\n");
    blocked("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> 0 < n -> 0 < m = \\q p => @transp n Lt p m q\n", "`Lt` applied to 0 argument(s) does not");
    blocked("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> @Int = \\q => @transp n Row 0 m q\n", "this one returns `Row n`");
    blocked("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> 0 < m = \\q => @transp n Pos (@refl true) m q\n", "`0 < n` and `true` do not compute to one value");
}

// Test [Frontend-Cast]
#[test]
fn cast_moves_a_value_along_an_equality_of_types() {
    let (applies, blocked) = proposition_cases("");
    let retype = "$ retype : (n: @Nat) -> (m: @Nat) -> n ~ m -> @Tensor n @Int -> @Tensor m @Int = \\e v =>
    @cast (@Tensor n @Int) (@Tensor m @Int) (@transp n (\\k => @Tensor n @Int ~ @Tensor k @Int) (@refl (@Tensor n @Int)) m e) v
";
    applies(retype);
    applies(&format!("{retype}$ t : @Tensor 3 @Int = retype 3 3 (@refl 3) [1, 2, 3]\n"));
    blocked("$ c : @Str = @cast @Int @Str (@refl @Int) 3\n", "`@Int` and `@Str` do not compute to one value");
    blocked("$ c : @Int = @cast 1 2 (@refl 1) 3\n", "`@cast` moves a value between types, but this is a size");
    // One argument is still the integer cast.
    applies("$ big : @Int64 = 300\n$ small : @Int32 = @cast big\n");
}

/// A proposition's sides are read by the one elaborator: a motive's variable
/// stands in a type it applies, through a type-level `let` and an alias, and
/// a name nothing binds is reported as in an annotation.
#[test]
fn the_sides_of_a_proposition_are_elaborated_like_types() {
    let (applies, blocked) = proposition_cases("$ Grid : (n: @Nat) -> @Type = @Tensor n @Int\n");
    applies("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> Grid n ~ Grid m = \\e => @transp n (\\k => Grid n ~ (let g = Grid k in g)) (@refl (Grid n)) m e\n");
    applies("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> (@Int -> Grid n) ~ (@Int -> Grid m) = \\e => @transp n (\\k => (@Int -> Grid n) ~ (@Int -> Grid k)) (@refl (@Int -> Grid n)) m e\n");
    blocked("$ t : @Int = let p = @refl (Grid q) in 0\n", "`q` is not bound");
}

// Test [Frontend-Bool-Reflection]
#[test]
fn a_boolean_where_a_type_is_expected_is_true() {
    let small = "$ small : (n: @Nat) -> n < 10 -> @Int = \\p => 1\n";
    let (applies, blocked) = proposition_cases(small);
    applies("$ k : @Int = small 3 (@refl true)\n");
    blocked("$ k : @Int = small 30 (@refl true)\n", "`30 < 10` and `true` do not compute to one value");
    applies("$ t : true = @refl true\n");
    blocked("$ f : false = @refl true\n", "`false` and `true` do not compute to one value");
    applies("$ Small : (n: @Nat) -> @Type 0 = n < 10\n");
    let both = "$ both : (n: @Nat) -> n < 3 && n > 0 || n == 7 -> @Int = \\p => 1\n";
    applies(&format!("{both}$ a : @Int = both 2 (@refl true)\n$ b : @Int = both 7 (@refl true)\n"));
    blocked(&format!("{both}$ a : @Int = both 0 (@refl true)\n"), "and `true` do not compute to one value");
    // A boolean prints as the type it stands for, its comparisons spelled
    // through `<` and `==` as CORE defines them.
    assert_eq!(decl_of(&format!("$ @mod T\n{small}"), "small"), "(n: @Nat) -> n < 10 -> @Int");
    assert_eq!(decl_of(&format!("$ @mod T\n{both}"), "both"), "(n: @Nat) -> (n < 3 && 0 < n) || n == 7 -> @Int");
    let negated = "$ g : (n: @Nat) -> not (n < 3 || n > 0) && n != 7 -> @Int = \\p => 1\n";
    assert_eq!(decl_of(&format!("$ @mod T\n{negated}"), "g"), "(n: @Nat) -> not (n < 3 || 0 < n) && not (n == 7) -> @Int");
}

// Test [Frontend-Bool-Conversion]
#[test]
fn booleans_compare_after_folding() {
    let (applies, blocked) = proposition_cases("");
    applies("$ r : (n: @Nat) -> n == n = @refl true\n");
    applies("$ r : (n: @Nat) -> not (n < n) = @refl true\n");
    applies("$ r : (n: @Nat) -> (n < 4) ~ (n < 4) = @refl (n < 4)\n");
    blocked("$ r : (n: @Nat) -> n < 4 = @refl true\n", "`n < 4` and `true` do not compute to one value");
}

// Test [Frontend-Let-Transparent]
#[test]
fn a_let_is_transparent_in_a_proposition() {
    let (applies, blocked) = proposition_cases("");
    applies("$ k : let n = 3 in n ~ 3 = @refl 3\n");
    applies("$ a : @Int = let n = 4 in let p : n < 5 = @refl true in 0\n");
    blocked("$ a : @Int = let n = 6 in let p : n < 5 = @refl true in 0\n", "`6 < 5` and `true` do not compute to one value");
    blocked("$ a : @Int -> @Int = \\x => let n = x in let p : n ~ n = @refl n in 0\n", "a run-time value in a type");
}

// Test [Frontend-Let-Transparent]
#[test]
fn a_let_of_a_type_names_it_in_annotations() {
    let (applies, blocked) = proposition_cases("$ id : (t: @Type) -> t -> t = \\x => x\n");
    applies("$ a : @Int = let t = @Int in let x : t = 3 in x\n");
    applies("$ a : @Int = let t = @Int in let f = \\(x: t) => x + 1 in f 2\n");
    applies("$ a : @Int = let t = @Int -> @Int in let f : t = \\x => x + 1 in f 2\n");
    applies("$ a : @Int = let t = @Str in let u = t in let s : u = \"hi\" in 1\n");
    applies("$ a : @Int = let t = @Int in id t 5\n");
    applies("$ a : @Int = let t = @Int in let p : t ~ @Int = @refl @Int in 0\n");
    applies("$ a : @Int = let n = 2 in let v : @Tensor n @Int = [1, 2] in 0\n");
    applies("$ a : @Int = let b = 3 < 4 in let p : b = @refl true in 0\n");
    blocked("$ a : @Int = let t = @Int in let x : t = \"s\" in 0\n", "expected @Int, found @Str");
    blocked("$ a : @Int = let t = @Int in let p : t ~ @Str = @refl @Int in 0\n", "`@Int` and `@Str` do not compute to one value");
    blocked("$ a : @Int = let b = 5 < 4 in let p : b = @refl true in 0\n", "`5 < 4` and `true` do not compute to one value");
    blocked("$ a : @Int = let n = 3 in let x : n = 4 in 0\n", "a size stands where a type is expected");
    blocked("$ a : @Int -> @Int = \\y => let t = y in let x : t = 4 in 0\n", "a run-time value in a type");
}

// Test [Frontend-Let-Transparent]
#[test]
fn a_let_of_a_size_is_a_size_argument() {
    let (applies, blocked) = proposition_cases("$ ident : (n: @Nat) -> @Nat = n\n$ same : (n: @Nat) -> n ~ n = @refl n\n");
    applies("$ a : @Nat = let k = 3 in ident k\n");
    applies("$ a : @Nat = let k = 3 in let j = k + 1 in ident (j * 2)\n");
    applies("$ a : @Int = let k = 2 in let p : 2 ~ 2 = same k in 0\n");
    applies("$ a : @Int -> @Nat = \\x => let k = 1 in let j = k in ident j\n");
    blocked("$ a : @Int = let k = 2 in let p : 3 ~ 3 = same k in 0\n", "size mismatch in the size argument: expected `3`, found `2`");
    blocked("$ a : @Nat -> @Nat = \\x => let k = x in ident k\n", "a size that is a run-time value");
}

/// A module of type-level functions returning propositions, for motives
/// named across an import.
const MOTIVES_DEP: &str = "$ @mod A\n$ Pos : (n: @Nat) -> @Type 0 = 0 < n\n$ Lt : (a: @Nat) -> (b: @Nat) -> @Type 0 = a < b\n";

// Test [Frontend-Transport]
#[test]
fn a_transport_motive_may_be_qualified() {
    let applies = |src: &str| assert_eq!(cross_module_errors(MOTIVES_DEP, &format!("$ @mod B\n$ @import A\n{src}")), "", "{src}");
    let blocked = |src: &str, want: &str| {
        let e = cross_module_errors(MOTIVES_DEP, &format!("$ @mod B\n$ @import A\n{src}"));
        assert!(e.contains(want), "{src}: got {e:?}");
    };
    applies("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> Pos n -> A.Pos m = \\q p => @transp n A.Pos p m q\n");
    applies("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> 2 < n -> A.Lt 2 m = \\q p => @transp n (A.Lt 2) p m q\n");
    blocked("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> 0 < n -> 0 < m = \\q p => @transp n A.Lt p m q\n", "but `A.Lt` applied to 0 argument(s) does not");
    // `B` declares no `Pos`, and `A` no `Lt2`.
    blocked("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> Pos n -> Pos m = \\q p => @transp n B.Pos p m q\n", "a `@transp` motive other than a lambda");
    blocked("$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> Pos n -> Pos m = \\q p => @transp n A.Lt2 p m q\n", "a `@transp` motive other than a lambda");
    // A module may name its own type-level function qualified.
    applies("$ Neg : (n: @Nat) -> @Type 0 = n < 1\n$ t : (n: @Nat) -> (m: @Nat) -> n ~ m -> Neg n -> Neg m = \\q p => @transp n B.Neg p m q\n");
}

// ## Dependent matching (#543)

const VEC: &str = "$ @mod M\n$ Vec : (a: @Type) -> @Nat -> @Type =\n    \
                   @union Nil: {} -> Vec a 0, Cons: &{n: @Nat} -> {a, Vec a n} -> Vec a (n + 1)\n\
                   $ Expr : @Type -> @Type = @union Num: {@Int} -> Expr @Int, Flag: {Bool} -> Expr Bool,\n    \
                   Both: &{a b: @Type} -> {Expr a, Expr b} -> Expr {a, b}\n";

// Test [Frontend-Index-Refinement]
#[test]
fn a_match_refines_a_size_index_in_each_arm() {
    let applies = |def: &str| assert_eq!(errors(&format!("{VEC}{def}")), "", "{def}");
    let blocked = |def: &str, want: &str| {
        let e = errors(&format!("{VEC}{def}"));
        assert!(e.contains(want), "{def}: {e}");
    };
    applies("$ map : &{a b: @Type, n: @Nat} -> (a -> b) -> Vec a n -> Vec b n = \\f v =>\n    \
             v |> \\ | Vec.Nil => Vec.Nil | Vec.Cons.{ h, t } => Vec.Cons.{ f h, map f t }\n");
    applies("$ tail : &{a: @Type, n: @Nat} -> Vec a (n + 1) -> Vec a n = \\v =>\n    \
             v |> \\ | Vec.Cons.{ _, t } => t | _ => tail v\n");
    applies("$ zip : &{a: @Type, n: @Nat} -> Vec a n -> Vec a n -> Vec {a, a} n = \\v w =>\n    \
             v |> \\ | Vec.Nil => Vec.Nil | Vec.Cons.{ h, t } => \
             (w |> \\ | Vec.Cons.{ k, u } => Vec.Cons.{ {h, k}, zip t u } | _ => zip v w)\n");
    applies("$ second : &{a: @Type, n: @Nat} -> Vec a (n + 2) -> a = \\v =>\n    \
             v |> \\ | Vec.Cons.{ _, Vec.Cons.{ h, _ } } => h | _ => second v\n");
    // A literal arm on a size the types mention refines it the same way.
    applies("$ empty : (n: @Nat) -> @Int -> Vec @Int n = \\x => n |> \\ | 0 => Vec.Nil | _ => empty n x\n");
    applies("$ one : &{m: @Nat} -> Vec @Int m -> @Int = \\v =>\n    \
             m |> \\ | 1 => (v |> \\ | Vec.Cons.{ h, _ } => h | _ => 0) | _ => 0\n");
    blocked("$ empty : (n: @Nat) -> @Int -> Vec @Int n = \\x => n |> \\ | 0 => Vec.Nil | _ => Vec.Nil\n", "needs `n` to be `0`");
    // An arm whose equations fail refines nothing, and is typed as before.
    applies("$ tail : &{a: @Type, n: @Nat} -> Vec a (n + 1) -> Vec a n = \\v =>\n    \
             v |> \\ | Vec.Cons.{ _, t } => t | Vec.Nil => tail v\n");
    applies("$ num : Expr @Int -> @Int = \\ | Expr.Num.{ n } => n | Expr.Flag.{ _ } => 0 | _ => 1\n");
    // In `Cons` the length is one more than the tail's, never 0.
    blocked("$ bad : &{a: @Type, n: @Nat} -> Vec a n -> Vec a 0 = \\v =>\n    \
             v |> \\ | Vec.Cons.{ _, t } => v | Vec.Nil => v\n", "size equation");
    blocked("$ bad : &{a: @Type, n: @Nat} -> Vec a (n + 1) -> Vec a (n + 1) = \\v =>\n    \
             v |> \\ | Vec.Cons.{ _, t } => t | _ => v\n", "size mismatch");
}

// Test [Frontend-Index-Refinement]
#[test]
fn a_match_refines_a_type_index_in_each_arm() {
    let applies = |def: &str| assert_eq!(errors(&format!("{VEC}{def}")), "", "{def}");
    let blocked = |def: &str, want: &str| {
        let e = errors(&format!("{VEC}{def}"));
        assert!(e.contains(want), "{def}: {e}");
    };
    applies("$ eval : &{a: @Type} -> Expr a -> a =\n    \
             \\ | Expr.Num.{ n } => n | Expr.Flag.{ b } => not b | Expr.Both.{ l, r } => {eval l, eval r}\n");
    blocked("$ eval : &{a: @Type} -> Expr a -> a = \\ | Expr.Num.{ n } => true | _ => eval (Expr.Num.{ 1 })\n", "expected @Int, found Bool");
}

// Test [Frontend-Index-Refinement]
#[test]
fn what_an_arm_learns_ends_with_it() {
    let applies = |def: &str| assert_eq!(errors(&format!("{VEC}{def}")), "", "{def}");
    let blocked = |def: &str, want: &str| {
        let e = errors(&format!("{VEC}{def}"));
        assert!(e.contains(want), "{def}: {e}");
    };
    applies("$ inside : &{a: @Type} -> Expr a -> a -> @Int = \\e x =>\n    \
             e |> \\ | Expr.Num.{ _ } => x + 1 | _ => 0\n");
    // Outside the arm `a` is any type again.
    blocked("$ leak : &{a: @Type} -> Expr a -> a -> @Int = \\e x =>\n    \
             (e |> \\ | Expr.Num.{ _ } => x + 1 | _ => 0) + x\n", "needs `a` to be `@Int`");
    // The type of the match may not mention the constructor's own size.
    blocked("$ escape : &{a: @Type, n: @Nat} -> Vec a n -> @Int = \\v =>\n    \
             let w = v |> \\ | Vec.Cons.{ _, t } => t | _ => v in 0\n", "needs `n` of `Cons` to be the same as `n`");
}

#[test]
fn a_hole_in_an_arm_has_the_type_the_arm_gives_it() {
    let app = "$ app : &{a: @Type, m n: @Nat} -> Vec a m -> Vec a n -> Vec a (m + n) = \\v w =>\n    \
               v |> \\ | Vec.Nil => ??? | Vec.Cons.{ h, t } => Vec.Cons.{ h, app t w }\n";
    let e = rendered_errors(&format!("{VEC}{app}"));
    assert!(e.contains("hole `???` has type `Vec a n`"), "{e}");
    assert!(e.contains("in scope with this type: `w`"), "{e}");
    let zip = "$ zip : &{a: @Type, n: @Nat} -> Vec a n -> Vec a n -> Vec {a, a} n = \\v w =>\n    \
               v |> \\ | Vec.Nil => Vec.Nil | Vec.Cons.{ h, t } => ???\n";
    let e = rendered_errors(&format!("{VEC}{zip}"));
    assert!(e.contains("hole `???` has type `Vec {a, a} (n' + 1)`"), "{e}");
}

// ## Dependent fields (#543)

const SIZED: &str = "$ Sized : (a: @Type) -> @Type = @struct len: @Nat, items: Vec a len,\n\
                     $ cons : &{a: @Type, n: @Nat} -> a -> Vec a n -> Vec a (n + 1) = \\x v => Vec.Cons.{ x, v }\n";

// Test [Frontend-Dependent-Field]
#[test]
fn a_literal_checks_later_fields_at_the_size_it_gives() {
    let applies = |def: &str| assert_eq!(errors(&format!("{VEC}{SIZED}{def}")), "", "{def}");
    let blocked = |def: &str, want: &str| {
        let e = errors(&format!("{VEC}{SIZED}{def}"));
        assert!(e.contains(want), "{def}: {e}");
    };
    applies("$ one : Sized @Int = { .len = 1, .items = cons 5 Vec.Nil }\n");
    applies("$ two : Sized @Int = Sized.{ 2, cons 5 <| cons 6 Vec.Nil }\n");
    applies("$ k : @Int = let n = 1 in let s : Sized @Int = { .len = n, .items = cons 5 Vec.Nil } in 0\n");
    applies("$ wrap : &{n: @Nat} -> Vec @Int n -> Sized @Int = \\v => { .len = n, .items = v }\n");
    blocked("$ bad : Sized @Int = { .len = 2, .items = cons 5 Vec.Nil }\n", "size mismatch");
    blocked("$ bad : @Nat -> Sized @Int = \\k => { .len = k, .items = Vec.Nil }\n", "a size that is a run-time value");
    // A struct with a dependent field is not a record.
    blocked("$ g : &{r: @Row} -> { len: @Nat | r } -> @Nat = \\x => x.len\n\
             $ bad : @Nat = g (Sized.{ 0, Vec.Nil })\n", "expected { len: @Nat");
    blocked("$ T : @Type = @struct @extern \"C\" n: @Nat, v: @Tensor n @Int,\n", "C-layout struct");
}

// Test [Frontend-Dependent-Field]
#[test]
fn a_pattern_names_the_size_of_a_dependent_field() {
    let applies = |def: &str| assert_eq!(errors(&format!("{VEC}{SIZED}{def}")), "", "{def}");
    let blocked = |def: &str, want: &str| {
        let e = errors(&format!("{VEC}{SIZED}{def}"));
        assert!(e.contains(want), "{def}: {e}");
    };
    applies("$ push : &{a: @Type} -> a -> Sized a -> Sized a = \\x s =>\n    \
             let { .len, .items } = s in { .len = len + 1, .items = cons x items }\n");
    applies("$ push : &{a: @Type} -> a -> Sized a -> Sized a = \\x s =>\n    \
             s |> \\ | Sized.{ n, v } => Sized.{ n + 1, cons x v }\n");
    applies("$ ok : Sized @Int -> @Int = \\s => let { .len, .items } = s in let v : Vec @Int len = items in 0\n");
    applies("$ count : Sized @Int -> @Nat = \\s => s.len\n");
    // What the size is stays unknown.
    blocked("$ bad : Sized @Int -> Vec @Int 1 = \\s => let { .len, .items } = s in items\n", "needs the `len` of this `Sized` to be `1`");
    blocked("$ bad : Sized @Int -> Vec @Int 1 = \\s => s.items\n", "needs the `len` of this `Sized` to be `1`");
    blocked("$ bad : Sized @Int -> Sized @Int = \\s =>\n    \
             let { .len, .items } = s in let { .len = m, .items = w } = s in { .len = len, .items = w }\n", "to be the same as `len`");
}

// Test [Frontend-Dependent-Field]
#[test]
fn an_update_gives_a_size_and_what_is_built_at_it_together() {
    let applies = |def: &str| assert_eq!(errors(&format!("{VEC}{SIZED}{def}")), "", "{def}");
    let blocked = |def: &str, want: &str| {
        let e = errors(&format!("{VEC}{SIZED}{def}"));
        assert!(e.contains(want), "{def}: {e}");
    };
    applies("$ clear : Sized @Int -> Sized @Int = \\s => { .len = 0, .items = Vec.Nil | s }\n");
    applies("$ clear : Sized @Int -> Sized @Int = \\s => Sized.{ .len = 0, .items = Vec.Nil | s }\n");
    blocked("$ bad : Sized @Int -> Sized @Int = \\s => { .items = Vec.Nil | s }\n", "leaves `len` as it was");
    blocked("$ bad : Sized @Int -> Sized @Int = \\s => { .len = 1, .items = Vec.Nil | s }\n", "size mismatch");
}
