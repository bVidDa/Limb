use limb_codec::boxchar::{render, render_with_limit, Charset, DiagramStyle};
use limb_codec::lambda::{
    ast_nodes, blc_bit_len, format_db, format_lam, parse_lam, LamError, MAX_DEPTH,
};
use limb_codec::{blc, lid, Node, Rank};

/// John Tromp's 232-bit BLC universal self-interpreter (`uni.blc`).
const UNI_BLC: &str = "0101000110100000000101011000000000011110000101111110011110000101110011110000001111000010110110111001111100001111100001011110100111010010110011100001101100001011111000011111000011100110111101111100111101110110000110010001101000011010";

#[test]
fn classic_combinators_and_church_roundtrip() {
    let cases = [
        ("I", "\\x. x", "0010", Some(0u64), "\\a. a", "\\. 1"),
        (
            "K",
            "\\x y. x",
            "0000110",
            Some(2u64),
            "\\a b. a",
            "\\.\\. 2",
        ),
        (
            "K*",
            "\\x y. y",
            "000010",
            Some(6u64),
            "\\a b. b",
            "\\.\\. 1",
        ),
        (
            "S",
            "\\x y z. x z (y z)",
            "00000001011110100111010",
            None,
            "\\a b c. a c (b c)",
            "\\.\\.\\. 3 1 (2 1)",
        ),
        (
            "Omega",
            "(\\x. x x) (\\x. x x)",
            "010001101000011010",
            Some(441u64),
            "(\\a. a a) (\\a. a a)",
            "(\\. 1 1) (\\. 1 1)",
        ),
        (
            "Y",
            "\\f. (\\x. f (x x)) (\\x. f (x x))",
            "000100011100110100001110011010",
            None,
            "\\a. (\\b. a (b b)) (\\b. a (b b))",
            "\\. (\\. 2 (1 1)) (\\. 2 (1 1))",
        ),
        (
            "Church0",
            "λf x. x",
            "000010",
            Some(6u64),
            "\\a b. b",
            "\\.\\. 1",
        ),
        (
            "Church1",
            "λf x. f x",
            "00000111010",
            None,
            "\\a b. a b",
            "\\.\\. 2 1",
        ),
        (
            "Church2",
            "λf x. f (f x)",
            "0000011100111010",
            None,
            "\\a b. a (a b)",
            "\\.\\. 2 (2 1)",
        ),
        (
            "Church3",
            "λf x. f (f (f x))",
            "000001110011100111010",
            None,
            "\\a b. a (a (a b))",
            "\\.\\. 2 (2 (2 1))",
        ),
    ];

    for (name, src, expected_blc, expected_lid, expected_lam, expected_db) in cases {
        let tree = parse_lam(src).unwrap_or_else(|e| panic!("{name}: {e}"));
        let blc_str = blc::format_blc(&tree).unwrap();
        assert_eq!(blc_str, expected_blc, "{name} BLC mismatch");
        assert_eq!(blc_bit_len(&tree), blc_str.len(), "{name} blc_bit_len");
        if let Some(id) = expected_lid {
            assert_eq!(lid::encode(&tree, 0), Some(Rank::Small(id)), "{name} LID");
        }
        let lam = format_lam(&tree);
        assert_eq!(lam, expected_lam, "{name} format_lam");
        assert_eq!(parse_lam(&lam).unwrap(), tree, "{name} lam roundtrip");

        let db = format_db(&tree);
        assert_eq!(db, expected_db, "{name} format_db");
        assert_eq!(parse_lam(&db).unwrap(), tree, "{name} db roundtrip");
    }

    assert_eq!(ast_nodes(&parse_lam("\\x. x").unwrap()), 2);
    assert_eq!(ast_nodes(&parse_lam("\\x y. x").unwrap()), 3);
    assert_eq!(ast_nodes(&parse_lam("(\\x. x x) (\\x. x x)").unwrap()), 9);
}

#[test]
fn tromp_optional_dot_and_debruijn_variants() {
    let k = parse_lam("\\x y. x").unwrap();
    assert_eq!(parse_lam("\\x\\y x").unwrap(), k);
    assert_eq!(parse_lam("\\x\\y.x").unwrap(), k);
    assert_eq!(parse_lam("\\.\\. 2").unwrap(), k);
    assert_eq!(parse_lam("\\\\2").unwrap(), k);

    let i = parse_lam("\\x.x").unwrap();
    assert_eq!(parse_lam("\\. 1").unwrap(), i);
    assert_eq!(parse_lam("\\1").unwrap(), i);
    assert_eq!(parse_lam("λx.x").unwrap(), i);

    let apply = parse_lam("\\x y. x y").unwrap();
    assert_eq!(parse_lam("\\\\2 1").unwrap(), apply);
    assert_eq!(parse_lam("\\.\\. 2 1").unwrap(), apply);

    // Multi-digit De Bruijn index (depth 12, referencing outermost binder 12).
    let deep_db = parse_lam("\\\\\\\\\\\\ \\\\\\\\\\\\ 12").unwrap();
    assert_eq!(deep_db, vec![Node::var(12, 0)]);
    assert_eq!(
        format_db(&deep_db),
        "\\.\\.\\.\\.\\.\\.\\.\\.\\.\\.\\.\\. 12"
    );
    assert_eq!(parse_lam(&format_db(&deep_db)).unwrap(), deep_db);
}

#[test]
fn let_fix_comments_and_toplevel_bindings() {
    // Simple let
    let t1 = parse_lam("let id = \\x. x in id id").unwrap();
    assert_eq!(t1, parse_lam("(\\id. id id) (\\x. x)").unwrap());

    // Multi-binding let with comments
    let prog = "
        -- Tromp style header comment
        # shell style comment
        id = \\x. x
        const x y = x
        const id id
    ";
    let t2 = parse_lam(prog).unwrap();
    assert_eq!(
        t2,
        parse_lam("(\\id. (\\const. const id id) (\\x y. x)) (\\x. x)").unwrap()
    );

    // Semicolon-separated top-level bindings
    let t3 = parse_lam("id = \\x. x; k = \\x y. x; k id id").unwrap();
    assert_eq!(t3, t2);

    // `fix` and `let rec` desugaring both emit the Y combinator
    let y = parse_lam("\\f. (\\x. f (x x)) (\\x. f (x x))").unwrap();
    assert_eq!(parse_lam("fix").unwrap(), y);
    let rec_term = parse_lam("let rec f = \\x. f x in f").unwrap();
    let expected_rec =
        parse_lam("(\\f. f) ((\\g. (\\x. g (x x)) (\\x. g (x x))) (\\f. \\x. f x))").unwrap();
    assert_eq!(rec_term, expected_rec);
}

#[test]
fn uni_blc_and_lid_corpus_roundtrip() {
    let uni_tree = blc::parse_blc(UNI_BLC).unwrap();
    assert_eq!(blc_bit_len(&uni_tree), UNI_BLC.len());

    let uni_lam = format_lam(&uni_tree);
    let reparsed = parse_lam(&uni_lam).unwrap();
    assert_eq!(reparsed, uni_tree);
    assert_eq!(blc::format_blc(&reparsed).as_deref(), Some(UNI_BLC));

    let uni_db = format_db(&uni_tree);
    assert_eq!(parse_lam(&uni_db).unwrap(), uni_tree);

    let mut tree = Vec::new();
    for n in 0..2048u64 {
        lid::decode(n, 0, &mut tree).unwrap();
        let blc_str = blc::format_blc(&tree).unwrap();
        assert_eq!(blc_bit_len(&tree), blc_str.len(), "blc_bit_len at LID {n}");
        let lam = format_lam(&tree);
        assert_eq!(parse_lam(&lam).unwrap(), tree, "lam roundtrip at LID {n}");
        let db = format_db(&tree);
        assert_eq!(parse_lam(&db).unwrap(), tree, "db roundtrip at LID {n}");
    }
}

#[test]
fn boxchar_golden_diagrams_and_limit_guard() {
    let i = parse_lam("\\x. x").unwrap();
    assert_eq!(
        render(&i, DiagramStyle::Standard, Charset::Unicode).unwrap(),
        "─┬─\n │"
    );
    assert_eq!(
        render(&i, DiagramStyle::Standard, Charset::Ascii).unwrap(),
        "-+-\n |"
    );

    let k = parse_lam("\\x y. x").unwrap();
    assert_eq!(
        render(&k, DiagramStyle::Standard, Charset::Unicode).unwrap(),
        "─┬─\n─┼─\n │"
    );

    let s = parse_lam("\\x y z. x z (y z)").unwrap();
    assert_eq!(
        render(&s, DiagramStyle::Standard, Charset::Unicode).unwrap(),
        concat!(
            "─┬─────────────\n",
            "─┼───────┬─────\n",
            "─┼───┬───┼───┬─\n",
            " ├───┘   ├───┘\n",
            " ├───────┘\n",
            " │"
        )
    );
    assert_eq!(
        render(&s, DiagramStyle::Alt, Charset::Unicode).unwrap(),
        concat!(
            "─┬─────────────\n",
            "─┼───────┬─────\n",
            "─┼───┬───┼───┬─\n",
            " └───┤   ├───┘\n",
            "     ├───┘\n",
            "     │"
        )
    );

    let omega = parse_lam("(\\x. x x) (\\x. x x)").unwrap();
    assert_eq!(
        render(&omega, DiagramStyle::Standard, Charset::Unicode).unwrap(),
        concat!(
            "─┬───┬─ ─┬───┬─\n",
            " ├───┘   ├───┘\n",
            " ├───────┘\n",
            " │"
        )
    );
    assert_eq!(
        render(&omega, DiagramStyle::Alt, Charset::Unicode).unwrap(),
        concat!(
            "─┬───┬─ ─┬───┬─\n",
            " └───┤   ├───┘\n",
            "     ├───┘\n",
            "     │"
        )
    );
    assert_eq!(
        render(&omega, DiagramStyle::Standard, Charset::Ascii).unwrap(),
        concat!(
            "-+---+- -+---+-\n",
            " +---+   +---+\n",
            " +-------+\n",
            " |"
        )
    );

    // Canvas limit guard prevents OOM on giant abstraction stacks or tiny limits
    assert!(render_with_limit(&omega, DiagramStyle::Standard, Charset::Unicode, 10).is_none());
    let huge = vec![Node::var(1_000_000, 0)];
    assert!(render(&huge, DiagramStyle::Standard, Charset::Unicode).is_none());
    assert!(render(&[], DiagramStyle::Standard, Charset::Unicode).is_none());
}

#[test]
fn lam_error_locations_and_depth_guard() {
    let err: LamError = parse_lam("\n  \\x. y").unwrap_err();
    assert_eq!(err.line, 2);
    assert_eq!(err.col, 7);
    assert!(err.message.contains("unbound variable 'y'"));

    let err_db = parse_lam("\\. 2").unwrap_err();
    assert_eq!(err_db.line, 1);
    assert_eq!(err_db.col, 4);

    let err_zero = parse_lam("\\. 0").unwrap_err();
    assert_eq!(err_zero.line, 1);
    assert_eq!(err_zero.col, 4);

    let err_paren = parse_lam("(\\x. x").unwrap_err();
    assert_eq!(err_paren.line, 1);
    assert_eq!(err_paren.col, 7);

    // Deep binder chain exceeding MAX_DEPTH returns structured error instead of crashing
    let mut too_deep = String::with_capacity(MAX_DEPTH * 2 + 10);
    for _ in 0..=MAX_DEPTH {
        too_deep.push_str("\\.");
    }
    too_deep.push_str(" 1");
    let err_depth = parse_lam(&too_deep).unwrap_err();
    assert!(err_depth.message.contains("depth"));
}
