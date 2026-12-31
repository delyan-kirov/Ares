//! The kernel's re-check of what the frontend accepts (#634): `ares check`
//! elaborates each definition to the kernel's input and the kernel checks it
//! again. Over every library module, example and tool, the kernel must reject
//! nothing, the dependent definitions of `INDEXED_FAMILIES` must be among
//! those it checks in full, and so must the effectful code of `EFFECTS`, the
//! examples of effect subsumption and the level-polymorphic definitions of
//! `UNIVERSE_LEVELS`. Two guards keep the re-check's cost in bounds: the
//! kernel's steps per definition it checks over the corpus, and, in a
//! release build, its time against the frontend's.

use std::path::{Path, PathBuf};
use std::process::Command;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// `ares check --kernel` on `path`, run from its directory: the exit status
/// and everything it printed.
fn check(path: &Path) -> (bool, String) {
    check_printing(path, "--kernel")
}

/// `ares check` with the report `flag` asks for.
fn check_printing(path: &Path, flag: &str) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_ares"))
        .args(["check", flag])
        .arg(path.file_name().expect("a file"))
        .current_dir(path.parent().expect("a directory"))
        .output()
        .expect("ares runs");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out.status.success(), text)
}

/// The most kernel steps ([`kernel::steps`]) per definition it checks, over
/// every library module and example as `ares check --kernel` re-checks them,
/// a deterministic guard on the re-check's cost (#634, #667). Measured at
/// 275 when pinned (750968 steps over 2732 definitions), with half again as
/// headroom.
/// A change that lowers it should lower this too.
const STEPS_PER_DEFINITION: u64 = 410;

/// The most kernel steps `ares check` takes on alec's `MAIN.ares`, which
/// reaches every alec module, when the applications are checked out.
/// Measured at 750515 when pinned (1247579 before #667), with a fifth again
/// as headroom.
const ALEC_STEPS: u64 = 900_000;

#[test]
fn the_kernel_steps_on_alec_stay_in_budget() {
    let alec = root().join("applications/alec/MAIN.ares");
    if !alec.exists() {
        return;
    }
    let (ok, text) = check(&alec);
    assert!(ok, "{text}");
    let steps: u64 = text.lines().find_map(|l| l.strip_prefix("kernel: ")?.strip_suffix(" steps")?.parse().ok()).expect("a step count");
    assert!(steps <= ALEC_STEPS, "the kernel took {steps} steps on alec, over the budget of {ALEC_STEPS}");
}

#[test]
fn the_kernel_rejects_nothing_the_frontend_accepts() {
    let mut files = Vec::new();
    for dir in ["library", "examples", "tools"] {
        files.extend(
            std::fs::read_dir(root().join(dir))
                .expect("corpus directory")
                .filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.extension().is_some_and(|x| x == "ares")),
        );
    }
    files.sort();
    assert!(files.len() > 50, "found only {} corpus files", files.len());
    let chunks: Vec<Vec<PathBuf>> = files.chunks(files.len().div_ceil(8)).map(<[PathBuf]>::to_vec).collect();
    let checked: Vec<(PathBuf, String)> = std::thread::scope(|s| {
        let workers: Vec<_> = chunks
            .into_iter()
            .map(|chunk| {
                s.spawn(move || {
                    chunk
                        .into_iter()
                        .map(|path| {
                            let (_, text) = check(&path);
                            (path, text)
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        workers.into_iter().flat_map(|w| w.join().expect("a worker")).collect()
    });
    let failures: Vec<String> = checked
        .iter()
        .filter(|(_, text)| text.contains("compiler bug (#634)"))
        .map(|(path, text)| format!("{}:\n{text}", path.display()))
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    let steps: u64 = checked.iter().flat_map(|(_, t)| t.lines()).filter_map(|l| l.strip_prefix("kernel: ")?.strip_suffix(" steps")?.parse::<u64>().ok()).sum();
    let definitions = checked.iter().flat_map(|(_, t)| t.lines()).filter(|l| l.starts_with("kernel: checked ")).count() as u64;
    assert!(definitions > 2000, "the kernel checks only {definitions} definitions");
    assert!(
        steps <= STEPS_PER_DEFINITION * definitions,
        "the kernel took {steps} steps over {definitions} definitions, {} each, over the budget of {STEPS_PER_DEFINITION}",
        steps / definitions
    );
}

#[test]
fn the_kernel_checks_indexed_families() {
    let (ok, text) = check(&root().join("examples/INDEXED_FAMILIES.ares"));
    assert!(ok, "{text}");
    // `map` keeps the length by the refinement in each arm, and `eval`
    // returns the payload at the index its arm refines: the kernel checks
    // both through the recursor's typing rule.
    for name in ["Vec", "cons", "three", "map", "Expr", "both", "eval", "size", "sum"] {
        assert!(text.lines().any(|l| l == format!("kernel: checked {name}")), "`{name}` is not checked:\n{text}");
    }
    // `tail` matches a vector whose index, `n + 1`, is not a variable: the
    // index is generalised with an equation, and the `Cons` arm casts its
    // tail along it. See Note [Matches on indices that are not variables].
    let assumed = "kernel: checked tail, assuming its recursion terminates (#546)";
    assert!(text.lines().any(|l| l == assumed), "`tail` is not checked:\n{text}");
}

#[test]
fn the_kernel_states_effects() {
    let (ok, text) = check(&root().join("examples/EFFECTS.ares"));
    assert!(ok, "{text}");
    // Each effect is a label, a body that performs effects is a computation
    // over `@Comp`, an operation a postulate in any row that holds its
    // effect, and a handler a postulate from its clauses: an exception
    // (`safeDiv`), a generator (`sumGen`), state passed along (`runState`),
    // operations inside sequence and struct literals (`spans`).
    let checked = [
        "Exn", "Yield", "State", "safeDiv", "sumGen", "gen3", "runState", "counter", "spans", "widths", "r_exn_ok", "r_state", "test",
    ];
    for name in checked {
        assert!(text.lines().any(|l| l == format!("kernel: checked {name}")), "`{name}` is not checked:\n{text}");
    }
}

#[test]
fn the_kernel_states_effect_subsumption() {
    // A pure function where an effectful one is allowed, a closed row
    // inside a larger one (`compose`), effect label variables solved at a
    // use (`EFFECT_LABELS`), a handler that leaves an operation to an outer
    // one (`or_else`), curried state (`EFFECT_CURRIED_STATE`), and a row
    // whose tail is instantiated behind a written label (`beeped`, and `for`
    // in `LISTS`).
    let cases: &[(&str, &[&str])] = &[
        ("examples/EFFECT_SUBSUMPTION.ares", &["count", "total", "composed", "twice_tally", "count_ticks", "beeps", "beeped"]),
        ("examples/EFFECT_LABELS.ares", &["twice", "with_counter", "counted", "inferred", "named"]),
        ("examples/EFFECT_CURRIED_STATE.ares", &["two", "told", "result"]),
        ("library/ARESxSTM.ares", &["or_else"]),
        ("library/ARESxRESULT.ares", &["try", "try_or", "untry", "expect"]),
        ("examples/LISTS.ares", &["ck_for", "ck_for_break", "ck_for_continue"]),
    ];
    for (file, names) in cases {
        let (ok, text) = check(&root().join(file));
        assert!(ok, "{file}:\n{text}");
        for name in *names {
            assert!(text.lines().any(|l| l == format!("kernel: checked {name}")), "{file}: `{name}` is not checked:\n{text}");
        }
    }
}

#[test]
fn the_kernel_states_literals_built_through_interfaces() {
    // A sequence literal is the `@Vec` of its elements handed to its
    // `@ISeqLit` instance (`nums`, `ls`), also inside `::` (`ys`); a range
    // calls its `@IRange` or `@IRangeFrom` instance (`ns`, `odds`); a
    // numeral expected as another type calls `@IIntLit` (`by_call`); an
    // interpolated string is the reading the checker chose (`ck_interp`). A
    // string expected as `@Code` is a quotation: its `@IStrLit` instance's
    // code marked by `@quote` as written in its module (`sum_code`,
    // `number_type`, `assert`), an interpolated one its `@IInterp`
    // instance's (`sql`).
    let cases: &[(&str, &[&str])] = &[
        ("examples/LISTS.ares", &["nums", "ys", "ls", "ls2", "ck_lsum"]),
        ("examples/RANGES.ares", &["ns", "odds", "ck_build", "ck_stream"]),
        ("examples/EXPECTED_TYPES.ares", &["by_call", "by_pair", "by_pipe"]),
        ("examples/DERIVE_SHOW.ares", &["ck_interp"]),
        ("examples/META_E.ares", &["sum_code", "pick_ty", "gen_def"]),
        ("examples/META_TYPE.ares", &["number_type", "elem_type", "row"]),
        ("examples/META_TEMPLATE.ares", &["sql"]),
        ("examples/META_REFLECT.ares", &["needs_struct"]),
        ("library/CORE.ares", &["assert"]),
    ];
    for (file, names) in cases {
        let (ok, text) = check(&root().join(file));
        assert!(ok, "{file}:\n{text}");
        for name in *names {
            assert!(text.lines().any(|l| l == format!("kernel: checked {name}")), "{file}: `{name}` is not checked:\n{text}");
        }
    }
}

#[test]
fn the_kernel_checks_raw_bytes_in_string_literals_and_patterns() {
    assert_checked(&[("examples/STRINGS.ares", &["raw", "ck_exact", "ck_piece"]), ("examples/STDLIB_CHAR.ares", &["ck_invalid"])]);
}

#[test]
fn the_kernel_states_matches_compiled_to_case_trees() {
    // Nested constructor patterns (`depth`, `peel`), literals and ranges
    // (`classify`, `band`, `greet` on strings), guards (`sgn`), alternatives
    // (`warm`), several arguments (`both_zero`, `quadrant`), tuples
    // (`swap_sum`) and sequence views (`two`, `last`, `ends`) compile to
    // nested kernel matches and `if`s. A string piece of a `++` pattern is
    // the piece of its bytes through the string's view, from the front
    // (`route`, `strip2`) or the back (`ext`, `inner`, `greet`), and a whole
    // string beside such pieces the same view with nothing left (`exactly`).
    let cases: &[(&str, &[&str])] = &[
        ("examples/MATCH.ares", &["depth", "peel", "classify", "unwrap"]),
        ("examples/RANGES.ares", &["band", "grade"]),
        ("examples/STR_MATCH.ares", &["greet"]),
        ("examples/WHEN_GUARDS.ares", &["sgn", "cmp"]),
        ("examples/OR_PATTERNS.ares", &["warm", "small"]),
        ("examples/MULTI_ARM_LAMBDA.ares", &["both_zero", "quadrant", "swap_sum"]),
        ("examples/SEQ_SPLIT.ares", &["two", "last", "ends", "ext", "inner", "greet"]),
        ("examples/STR_PREFIX.ares", &["route", "ck_empty_prefix", "ck_too_long", "exactly", "strip2"]),
    ];
    assert_checked(cases);
}

#[test]
fn the_kernel_states_records() {
    // Records are nested pairs over a sorted row of named fields: record
    // parameters bound by the signature (`add`), arguments promoted to
    // records (`chk_add`, `chk_inc`), row-polymorphic functions and their
    // uses at another field order (`area`, `ck_anon`), updates and
    // extensions (`shift`, `tag`), structs passed where a record is
    // expected (`ck_point`, `ck_gen`), record patterns (`diag`) and
    // destructuring binders (`sum`, `x_twice`), and the `..rest` of a struct
    // pattern, the record of the struct's other fields (`peel`). A field
    // read off a parameter without an annotation is the struct's field once
    // the parameter meets it (`ages`, `tally`, `split_applied`).
    // See Note [Fields of a type not yet known].
    let cases: &[(&str, &[&str])] = &[
        ("examples/RECORD_PARAMS.ares", &["add", "chk_add", "inc", "chk_inc", "pick"]),
        ("examples/FIELD_PARAMS.ares", &["ages", "tally", "oldest"]),
        ("library/ARESxDERIVE.ares", &["split_applied"]),
        ("examples/ROW_RECORDS.ares", &["area", "shift", "tag", "ck_point", "ck_anon", "ck_update", "ck_stack", "diag", "ck_gen", "peel"]),
        ("examples/FIELD_SCOPE.ares", &["sum", "x_twice"]),
        ("examples/RECORD_UPDATE.ares", &["renamed", "shifted"]),
    ];
    assert_checked(cases);
}

#[test]
fn the_kernel_states_dependent_projections() {
    // `s.items`, of a field whose type mentions the earlier `len`, is
    // `Sized.items a s : Vec a (Sized.len a s)` (`test`); literals, patterns
    // and updates of such a struct (`pair`, `smap`, `push`, `clear`).
    // See Note [Dependent projections].
    assert_checked(&[("examples/DEPENDENT_FIELDS.ares", &["Sized", "pair", "smap", "push", "clear", "test"])]);
}

#[test]
fn the_kernel_states_integer_casts() {
    // A cast checked against its target is a postulate from its operand's
    // type to the target: CORE's narrow instances, `count`.
    assert_checked(&[("library/CORE.ares", &["impl_IAdd_for_int8", "impl_IDiv_for_nat16"]), ("examples/DEPENDENT_FIELDS.ares", &["count"])]);
}

#[test]
fn the_kernel_states_tensors() {
    // A tensor literal is cons cells over two postulates, so the kernel
    // computes its size (`v`, nested `grid`, a range `tv`); an index is the
    // `@IIndex` instance with its size and element solved from the site
    // (`ck_get`); a `let` of a size sizes a tensor (`total`).
    let cases: &[(&str, &[&str])] = &[
        ("examples/TENSORS.ares", &["v", "ck_get", "grid", "ck_nested", "mA", "ck_mm", "ck_tr", "i8", "f64", "ck_kview"]),
        ("examples/RANGES.ares", &["tv", "ck_tens"]),
        ("examples/PROPOSITIONS.ares", &["total"]),
    ];
    assert_checked(cases);
}

#[test]
fn the_kernel_states_c_layout_structs() {
    // A C-layout struct is an inductive as any other struct is.
    assert_checked(&[("library/ARESxASYNC.ares", &["PollFd", "pollfd", "poll_now"])]);
}

#[test]
fn the_kernel_states_types_that_recurse_through_each_other() {
    // `Wrapped` holds a `Box`, which holds a `Wrapped`: one mutual block.
    assert_checked(&[("examples/RECORD_UPDATE.ares", &["Wrapped", "Box", "unwrap", "chk_payload_e"])]);
}

#[test]
fn the_kernel_states_nested_occurrences() {
    // `Rose` holds a `List Rose`; `Expr` and `Stmt` hold each other and `List Stmt`.
    assert_checked(&[("examples/NESTED_TYPES.ares", &["Rose", "tree", "sizes", "Expr", "Stmt", "exec", "program", "chk_eval"])]);
}

#[test]
fn the_kernel_states_types_that_recurse_through_a_computation() {
    // `Step` holds `{} -> <e> Step m e a`, the rest of a task: strictly
    // positive, since a computation is (#569).
    let names = ["Step", "step_main", "step_child", "Mailbox", "Waiter", "Sched", "run_with", "set_chan", "send_to", "recv_from"];
    assert_checked(&[("library/ARESxASYNC.ares", &names)]);
    let assumed = |name: &str| format!("kernel: checked {name}, assuming its recursion terminates (#546)");
    let (ok, text) = check(&root().join("library/ARESxASYNC.ares"));
    assert!(ok, "{text}");
    for name in ["schedule", "serve", "wake"] {
        assert!(text.lines().any(|l| l == assumed(name)), "`{name}` is not checked:\n{text}");
    }
}

#[test]
fn the_kernel_states_a_clause_s_own_types() {
    // `attempt`'s clause for `Stm.read`, whose type `a` each use chooses,
    // resumes with an `a` of the clause's own: the method's own binder.
    // See Note [A clause's own types].
    assert_checked(&[("library/ARESxSTM.ares", &["attempt"])]);
}

#[test]
fn the_kernel_states_builtin_formers_and_pairs_as_strictly_positive() {
    // `Json` holds itself in a `@Vec` and in a pair nested in a `List`,
    // `Tree` in a pair beside an `Opt`, and `Node` under a `@TVar`: each a
    // plain field. See Note [Builtin formers and pairs are strictly positive].
    assert_checked(&[("examples/POSITIVITY.ares", &["Json", "Tree", "Node", "Rose", "Step", "Ticks"])]);
}

#[test]
fn the_kernel_states_compiler_provided_terms_as_postulates() {
    // An array allocation is the postulate `@array_alloc`, and a `TARGET`
    // constant a postulate at the checker's type; `--axioms` names them.
    // See Note [Compiler-provided terms as postulates].
    let cases: &[(&str, &[&str])] = &[
        ("examples/ARRAY.ares", &["buf", "buf2", "buf3", "make", "b"]),
        ("examples/ARRAYS_MUT.ares", &["base", "big", "setted", "build3"]),
        ("examples/STR_OPS.ares", &["bytes"]),
        ("examples/PLATFORM.ares", &["ck_bits", "ck_bounds", "ck_name"]),
        ("library/CORE.ares", &["impl_ISeqLit_for_array"]),
    ];
    assert_checked(cases);
    for (file, name, axiom) in [("examples/ARRAY.ares", "buf", "@array_alloc"), ("examples/PLATFORM.ares", "ck_bits", "TARGET.int_bits")] {
        let (ok, text) = check_printing(&root().join(file), "--axioms");
        assert!(ok, "{file}:\n{text}");
        let start = format!("{name} holds with only: ");
        let line = text.lines().find(|l| l.starts_with(&start)).unwrap_or_else(|| panic!("{file}: no line for `{name}`:\n{text}"));
        assert!(line[start.len()..].split(", ").any(|a| a == axiom), "{file}: `{name}` does not rest on `{axiom}`: {line}");
    }
}

#[test]
fn the_kernel_states_names_qualified_by_a_module() {
    // `O.Opt` is CORE's `Opt` as `ARESxOPT` sees it, and `L.Box.{ .. }` a
    // literal and a pattern of `L`'s struct `Box`.
    // See Note [Names qualified by a module].
    let cases: &[(&str, &[&str])] =
        &[("examples/IMPORT_ALIAS.ares", &["found", "ck_type", "ck_ctor"]), ("examples/QUALIFIED_LITERALS.ares", &["box", "cube", "volume"])];
    assert_checked(cases);
}

#[test]
fn the_kernel_states_constructors_typed_by_their_context() {
    // A bare `.Tag` belongs to the union the checker found its type to be:
    // `.None` as a `Maybe @Int`, `.Susp.{ k }` in a handler clause.
    let cases: &[(&str, &[&str])] = &[
        ("examples/AGTxSUM.ares", &["none_i", "some_i", "boxed"]),
        ("examples/STRINGS.ares", &["items"]),
        ("examples/FINALE.ares", &["spawn"]),
    ];
    assert_checked(cases);
}

#[test]
fn the_kernel_states_fields_after_explicit_parameters() {
    // `clamp_below`'s `&{ lo }` after its first parameter is bound ahead of
    // it, as the desugarer passes it; a use gives it in place (`ck_partial`).
    // See Note [Fields after explicit parameters].
    assert_checked(&[("examples/IMPLICITS.ares", &["clamp_below", "ck_fields", "ck_partial"])]);
}

#[test]
fn the_kernel_states_the_empty_match() {
    // `absurd`'s `@absurd` is the match with no arms on a union with no
    // constructors: the recursor with no methods.
    assert_checked(&[("library/CORE.ares", &["absurd"])]);
}

/// Each `(file, names)`: the file checks, and the kernel checks each name.
fn assert_checked(cases: &[(&str, &[&str])]) {
    for (file, names) in cases {
        let (ok, text) = check(&root().join(file));
        assert!(ok, "{file}:\n{text}");
        for name in *names {
            assert!(text.lines().any(|l| l == format!("kernel: checked {name}")), "{file}: `{name}` is not checked:\n{text}");
        }
    }
}

#[test]
fn the_kernel_checks_general_recursion_assuming_it_terminates() {
    // A definition that recurses other than structurally is a constant at
    // its type, its body checked beside it (`sum_to`, `fib`); of two that
    // recurse through each other, the one used first is the constant and the
    // other an ordinary definition (`is_even`, `is_odd`).
    let assumed = |name: &str| format!("kernel: checked {name}, assuming its recursion terminates (#546)");
    let cases: &[(&str, &[&str], &[&str])] = &[
        ("examples/TAIL_CALLS.ares", &["sum_to", "is_even"], &["is_odd", "ck_odd"]),
        ("examples/FIB.ares", &["fib"], &[]),
        ("examples/RECURSION.ares", &["fact", "gcd"], &[]),
    ];
    for (file, constants, ordinary) in cases {
        let (ok, text) = check(&root().join(file));
        assert!(ok, "{file}:\n{text}");
        for name in *constants {
            assert!(text.lines().any(|l| l == assumed(name)), "{file}: `{name}` is not checked as a constant:\n{text}");
        }
        for name in *ordinary {
            assert!(text.lines().any(|l| l == format!("kernel: checked {name}")), "{file}: `{name}` is not checked:\n{text}");
        }
    }
}

#[test]
fn the_kernel_checks_universe_levels() {
    let (ok, text) = check(&root().join("examples/UNIVERSE_LEVELS.ares"));
    assert!(ok, "{text}");
    // Bare and named levels are the kernel's level parameters, a declared
    // type is at the level of its parameters, and a type-level function is
    // unfolded at each use, so each holds types as well as data.
    for name in ["ident", "id", "three", "four", "same_level", "Box", "boxed", "boxed_type", "Pair", "type_pair", "Many", "none", "unbox"] {
        assert!(text.lines().any(|l| l == format!("kernel: checked {name}")), "`{name}` is not checked:\n{text}");
    }
}

#[test]
fn the_kernel_states_effects_written_without_their_arguments() {
    // `<Async>` leaves `Async`'s arguments to the checker: each one a
    // definition's type generalises is a field of the definition, solved at
    // a use from the use's row (`ck_pipeline` through `run_async`), and one
    // the body fixes is what it fixed: `tallied`'s row argument is
    // `<Tally | r>` over a row it generalises, and `run_io`'s type argument
    // is at a level variable.
    assert_checked(&[
        ("examples/STDLIB_ASYNC.ares", &["pipeline", "ck_pipeline", "fan_in", "ck_fan_in", "worker", "tallied", "ck_tally"]),
        ("examples/STDLIB_ASYNC_IO.ares", &["both", "ck_pipe"]),
        ("library/ARESxASYNC.ares", &["run_io"]),
    ]);
}

#[test]
fn the_kernel_states_types_nothing_fixes() {
    // A variable the checker leaves open where nothing fixes it is closed:
    // the element type of an empty sequence (`ck_empty`), a slice size
    // (`ck_slc`), the result of an operation whose continuation is dropped
    // (`r_abort`, `ck_wait_blocked`). See Note [Types nothing fixes].
    assert_checked(&[
        ("examples/STDLIB_LIST.ares", &["ck_empty"]),
        ("examples/STDLIB_VEC.ares", &["ck_empty"]),
        ("examples/TENSORS.ares", &["ck_slc"]),
        ("library/ARESxLA.ares", &["par_map_chunks"]),
        ("examples/FINALE.ares", &["r_abort"]),
        ("examples/STDLIB_ASYNC.ares", &["ck_wait_blocked"]),
    ]);
}

#[test]
fn the_kernel_states_fields_read_off_operators_and_instances() {
    // An operator's fields are read off its application's type (`++` in
    // `all_paths`, `::` in `list`), and a field only an instance's class
    // mentions off the type the checker required of the instance (`when`'s
    // `e`). See Note [Operators solved by their result].
    // See Note [Fields only an instance fixes].
    assert_checked(&[
        ("examples/AMB.ares", &["all_paths"]),
        ("examples/ARRAY.ares", &["list"]),
        ("examples/WHEN.ares", &["ck_option", "ck_result"]),
    ]);
}

#[test]
fn the_kernel_states_calls_in_effectful_code() {
    // An integer cast of an effectful operand (`reader`), and of a pure one
    // in effectful code (`poll_ready`); an operation several effects declare,
    // picked by its arguments (`readEnv`).
    assert_checked(&[
        ("examples/STDLIB_ASYNC_IO.ares", &["reader"]),
        ("library/ARESxASYNC.ares", &["poll_ready"]),
        ("examples/EFFECT_OVERLOAD.ares", &["readEnv"]),
    ]);
}

#[test]
fn the_kernel_checks_recursive_lets_lifted() {
    // A recursive local `let` is a constant over the locals it captures: the
    // parameters (`to`, `let_sum`), a `&` type (`len`), instances and a size
    // (`ref_dot`), one that escapes (`make_counter`) and one behind another
    // `let` (`count_down`). So is a definition whose self-reference has a
    // field read off it (`impl_ICat_for_List`), and one that casts the
    // result of an effectful call (`drain`). See Note [Recursive lets lifted].
    let assumed = |name: &str| format!("kernel: checked {name}, assuming its recursion terminates (#546)");
    let cases: &[(&str, &[&str])] = &[
        ("examples/FIB.ares", &["len", "to"]),
        ("examples/LET_IN.ares", &["count_down", "make_counter"]),
        ("examples/TAIL_CALLS.ares", &["let_sum"]),
        ("examples/TENSORS.ares", &["ref_dot"]),
        ("examples/STDLIB_ASYNC_IO.ares", &["drain"]),
        ("library/CORE.ares", &["impl_ICat_for_List"]),
    ];
    for (file, names) in cases {
        let (ok, text) = check(&root().join(file));
        assert!(ok, "{file}:\n{text}");
        for name in *names {
            assert!(text.lines().any(|l| l == assumed(name)), "{file}: `{name}` is not checked:\n{text}");
        }
    }
}

/// `ares check --axioms` says which axioms each definition rests on (#630).
/// A definition whose recursion is assumed to terminate rests on what its
/// body rests on too, and says so, as does each definition that uses it.
/// See Note [The axiom report is complete].
#[test]
fn check_prints_the_axioms_each_definition_rests_on() {
    let (ok, text) = check_printing(&root().join("examples/FIB.ares"), "--axioms");
    assert!(ok, "{text}");
    for line in ["Point holds with no axioms", "summed holds with only: CORE.@iadd"] {
        assert!(text.lines().any(|l| l == line), "no `{line}`:\n{text}");
    }
    let line = |name: &str| {
        let start = format!("{name} holds with only: ");
        text.lines().find(|l| l.starts_with(&start)).unwrap_or_else(|| panic!("no line for `{name}`:\n{text}")).to_string()
    };
    let fib = line("fib");
    assert!(fib.contains("CORE.@iadd") && fib.ends_with(" (assuming its recursion terminates)"), "{fib}");
    let fib5 = line("fib5");
    assert!(fib5.contains("CORE.@iadd") && fib5.ends_with(" (assuming the recursion of fib terminates)"), "{fib5}");
}

/// A copy of the corpus in a directory of its own, laid out as the
/// repository is: `examples/`, `library/`, the corpus runner
/// `tests/MAIN.ares`, and a program `tests/ROOT.ares` that imports every
/// example and does nothing, so its run is all compile.
fn corpus_copy(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ares-kernel-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for sub in ["examples", "library"] {
        std::fs::create_dir_all(dir.join(sub)).expect("a directory");
        for entry in std::fs::read_dir(root().join(sub)).expect("corpus directory").flatten() {
            if entry.path().extension().is_some_and(|x| x == "ares") {
                std::fs::copy(entry.path(), dir.join(sub).join(entry.file_name())).expect("a copy");
            }
        }
    }
    let mut src = String::from("$ @mod ROOT\n\n");
    for entry in std::fs::read_dir(dir.join("examples")).expect("examples").flatten() {
        src.push_str(&format!("$ @import {}\n", entry.path().file_stem().expect("a name").to_string_lossy()));
    }
    src.push_str("\n$ @main : @Vec @Str -> <@IO> @Int = \\_ => 0\n");
    std::fs::create_dir_all(dir.join("tests")).expect("a directory");
    std::fs::write(dir.join("tests/ROOT.ares"), src).expect("the root");
    for file in ["MAIN.ares", "EXCEPTIONS.ares"] {
        std::fs::copy(root().join("tests").join(file), dir.join("tests").join(file)).expect("a copy");
    }
    dir
}

/// `ares run tests/MAIN.ares` in `dir`: the corpus runner, every module
/// re-checked by the kernel. Fails on a rejection.
fn run_corpus(dir: &Path) {
    let out = Command::new(env!("CARGO_BIN_EXE_ares")).args(["run", "tests/MAIN.ares"]).current_dir(dir).output().expect("ares runs");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(!text.contains("compiler bug (#634)"), "{text}");
    assert!(out.status.success(), "{text}");
}

/// The verdict cached for each module: its key, and when it was written.
fn verdicts(dir: &Path) -> std::collections::BTreeMap<String, (String, std::time::SystemTime)> {
    std::fs::read_dir(dir.join("tests/ares-artifacts/kernel"))
        .expect("a verdict cache")
        .flatten()
        .filter(|e| e.path().extension().is_some_and(|x| x == "ok"))
        .map(|e| {
            let key = std::fs::read_to_string(e.path()).expect("a verdict");
            let written = e.metadata().and_then(|m| m.modified()).expect("a time");
            (e.path().file_stem().expect("a name").to_string_lossy().into_owned(), (key, written))
        })
        .collect()
}

/// `ares run` (and `ares build`) re-check every module of the program, and
/// cache each module's verdict under a key of its source, the sources it
/// can reach and the compiler. A second run that changed every example
/// re-checks each of them with the standard library trusted, its
/// definitions axioms at their types: nothing it accepted before is
/// rejected, and no library module is checked again.
/// See Note [Units re-checked before].
#[test]
fn run_rechecks_every_module_once_and_trusts_the_unchanged() {
    let dir = corpus_copy("run");
    run_corpus(&dir);
    let cold = verdicts(&dir);
    for module in ["MAIN", "CORE", "ARESxVEC", "INDEXED_FAMILIES", "EFFECTS", "UNIVERSE_LEVELS"] {
        assert!(cold.contains_key(module), "no verdict for `{module}`: {:?}", cold.keys());
    }
    let examples: Vec<PathBuf> = std::fs::read_dir(dir.join("examples"))
        .expect("examples")
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "ares"))
        .collect();
    for file in &examples {
        let mut src = std::fs::read_to_string(file).expect("an example");
        src.push_str("\n# changed\n");
        std::fs::write(file, src).expect("an example");
    }
    run_corpus(&dir);
    let warm = verdicts(&dir);
    let library: Vec<&String> = cold.keys().filter(|m| dir.join("library").join(format!("{m}.ares")).exists()).collect();
    assert!(library.len() > 10, "{library:?}");
    for m in library {
        assert_eq!(cold[m], warm[m], "library module `{m}` was checked again");
    }
    for m in ["MAIN", "INDEXED_FAMILIES", "EFFECTS", "UNIVERSE_LEVELS"] {
        assert_ne!(cold[m].0, warm[m].0, "`{m}` changed and kept its key");
    }
    let _ = std::fs::remove_dir_all(&dir);
}


/// The fastest of three runs of `ares run` on `file` in `dir`, passing the
/// program `args`, with the kernel's re-check (from no cache) or without it.
fn fastest_run(dir: &Path, file: &str, args: &[&str], kernel: bool) -> std::time::Duration {
    let cache = dir.join(file).parent().expect("a directory").join("ares-artifacts/kernel");
    (0..3)
        .map(|_| {
            let _ = std::fs::remove_dir_all(&cache);
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_ares"));
            if !kernel {
                cmd.arg("--no-kernel");
            }
            let start = std::time::Instant::now();
            let out = cmd.args(["run", file, "--"]).args(args).current_dir(dir).output().expect("ares runs");
            let took = start.elapsed();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            took
        })
        .min()
        .expect("three runs")
}

/// What the kernel's re-check costs in `ares run` on `file` in `dir`, as a
/// share of what the run costs without it: parsing, the frontend's check,
/// compile-time code, lowering and a run that does next to nothing (`args`).
fn kernel_share(dir: &Path, file: &str, args: &[&str]) -> f64 {
    let without = fastest_run(dir, file, args, false);
    let with = fastest_run(dir, file, args, true);
    with.saturating_sub(without).as_secs_f64() / without.as_secs_f64()
}

/// The re-check's cost against the frontend's, timed (#634): over the whole
/// corpus at most half of it, the milestone's budget. alec, when the
/// applications are checked out, is held near what it costs today (about
/// 1.7 times the frontend's, 2.5 with headroom), which is over the budget:
/// its effectful parser elaborates to large terms (#667). A run
/// that changed nothing, or one module, pays only for what changed. Timing
/// means a release build: `cargo test --release`.
/// See Note [Effectful code as computations].
/// See Note [Units re-checked before].
#[test]
#[cfg_attr(debug_assertions, ignore = "times the compiler, so needs a release build")]
fn the_kernel_costs_at_most_half_the_frontend() {
    let dir = corpus_copy("cost");
    let share = kernel_share(&dir, "tests/ROOT.ares", &[]);
    assert!(share <= 0.5, "the kernel's re-check of the corpus costs {:.0}% of the frontend's work", share * 100.0);
    let _ = std::fs::remove_dir_all(&dir);
    let alec = root().join("applications/alec");
    if alec.join("MAIN.ares").exists() {
        let share = kernel_share(&alec, "MAIN.ares", &["--help"]);
        assert!(share <= 2.5, "the kernel's re-check of alec costs {:.0}% of the frontend's work", share * 100.0);
    }
}
