#!/usr/bin/env python3
"""
Self-Contained Unified Verification & Pure-RUP LRAT Audit Suite for `rota-2sum-rank5`
=====================================================================================

Pure Python 3 standard-library script (zero external Python packages required):

PART A — Pure-RUP LRAT & From-Scratch CNF Audit (P1, P3, P2):
  1. Reconstructs the exact loopless rank-4 matroid axiom CNFs M_{N,4} (zero symmetry
     breaking!) from scratch for:
       - P1_14el_24swap  (14 elements, 1,456 vars,  78,843 unique clauses)
       - P3_11el_k3m2    (11 elements,   550 vars,  20,349 unique clauses)
       - P2_15el_72R_p   (15 elements, 1,925 vars, 116,395 unique clauses; omits Indep2(0,10))
  2. Reads anc/lrat/{name}_p1.core.gz and anc/lrat/{name}_p2.lrat.gz, verifies exact
     SHA-256 digests of the uncompressed .core/.lrat streams against canonical hashes.
  3. Verifies 100% core-clause membership in the from-scratch CNF (0 unauthorized clauses).
  4. Executes strict independent pure-Python RUP replay asserting:
       - 0 RAT hints (strictly pure RUP across all 62,567 lemmas / 2,596,641 steps),
       - exact unit propagation at every hint,
       - derivation of the empty clause [].

PART B — Constructive End-to-End Rota Basis Verification (Non-Regular & Non-Representable):
  1. Verifies full matroid basis-exchange axioms on F_7, F_7^-, Vamos V_8, U_{2,4},
     and parallel-to-basepoint extensions F_7^{+p}, V_8^{+p}, U_{2,4}^{+p}.
  2. Verifies full n x n Rota arrays across ALL Type-I/Type-II splits k1 = 0..n for:
       - F_7 (+_2) F_7                  (rank 5, non-regular binary, girth 3, non-paving, non-SBO)
       - F_7 (+_2) F_7^-                (rank 5, NON-REPRESENTABLE over every field!)
       - V_8 (+_2) U_{2,4}              (rank 5, NON-REPRESENTABLE, 4 +_2 2)
       - V_8 (+_2) F_7                  (rank 6, NON-REPRESENTABLE, 4 +_2 3)
       - V_8 (+_2) V_8                  (rank 7, NON-REPRESENTABLE, 4 +_2 4)
       - PG(3,2) (+_2) U_{2,4}          (rank 5, non-binary quaternary, 4 +_2 2)
       - PG(3,2) (+_2) F_7              (rank 6, non-regular binary, 4 +_2 3)
       - PG(3,2) (+_2) PG(3,2)          (rank 7, non-regular binary, 4 +_2 4)
  3. Parallel-to-p adversarial stress suite:
       - F_7^{+p} (+_2) F_7^-           (rank 5, simple 2-sum with p' || p)
       - V_8^{+p} (+_2) U_{2,4}         (rank 5, non-rep with p' || p in rank-4 summand)
       - PG(3,2)^{+p} (+_2) U_{2,4}^{+p}(rank 5, p' || p on BOTH sides)
       - Explicit P2 (m = 2) in V_8^{+p} forcing a_3 = f(2, 3) || p
       - Literal Hall-on-3-lines (Theorem B2, zero bypass for p' || p) on F_7^{+p}, F_7^{-,+p}
  4. Venn-4 direct-sum lifting verification:
       - (F_7 (+_2) F_7^-) (+) (V_8 (+_2) U_{2,4}) (+) F_7 (rank 13, 2 non-rep 2-sums + F_7!)
"""
import gzip
import hashlib
import itertools
import pathlib
import random
import sys
import time

ANC_DIR = pathlib.Path(__file__).resolve().parent
LRAT_DIR = ANC_DIR / "lrat"

# Canonical uncompressed SHA-256 digests of the pure-RUP LRAT certificate streams
EXPECTED_SHA256 = {
    "P1_14el_24swap": (
        "c67395b9fd4d5b8c50198b8eb42add3747c229322250aaac5315e8938cea1cc9",
        "740948b3d8017ee5fda4b8a968bb554c905672d9d8eedcd609cca6d6f86ccc4d",
    ),
    "P3_11el_k3m2": (
        "4ab70fafb15ed3c484b990488a4cbdcbc12049eaafee90ca9d76d14a5350b5ab",
        "dfaef97a2f2a71d2e4d9ce027d6a8e0f1972c17b41fc0f54994e8d13d43aa9f6",
    ),
    "P2_15el_72R_p": (
        "6784c09d1909cc5dc0905368af3c477b6354e3a1ef20c857b5a268e7cf3cd042",
        "d99dd3da6b59a020b346759f3dec63b3fe91bf0492fc6cb054cf11e45254a406",
    ),
}


# ============================================================================
# PART A: FROM-SCRATCH CNF BUILDER + PURE-PYTHON STRICT RUP LRAT REPLAY
# ============================================================================

def build_loopless_rank4_axioms(n_elems: int):
    """Exact loopless rank-4 matroid axioms M_{n_elems, 4} (zero symmetry breaking)."""
    idx = {}
    nv = 0
    for r in (2, 3, 4):
        for comb in itertools.combinations(range(n_elems), r):
            nv += 1
            idx[comb] = nv

    def v(*xs):
        return idx[tuple(sorted(xs))]

    clauses = set()
    # Hereditary: I_4 -> I_3, I_3 -> I_2
    for q in itertools.combinations(range(n_elems), 4):
        for t in itertools.combinations(q, 3):
            clauses.add(frozenset([-v(*q), v(*t)]))
    for t in itertools.combinations(range(n_elems), 3):
        for p in itertools.combinations(t, 2):
            clauses.add(frozenset([-v(*t), v(*p)]))
    # Augmentation 1 -> 2 (loopless)
    for a in range(n_elems):
        for b, c in itertools.combinations([x for x in range(n_elems) if x != a], 2):
            clauses.add(frozenset([-v(b, c), v(a, b), v(a, c)]))
    # Augmentation 2 -> 3
    for S in itertools.combinations(range(n_elems), 4):
        for f in S:
            others = [x for x in S if x != f]
            for c in others:
                d, e = [x for x in others if x != c]
                clauses.add(frozenset([-v(f, c), -v(f, d, e), v(f, c, d), v(f, c, e)]))
    # Augmentation 3 -> 4
    for S in itertools.combinations(range(n_elems), 5):
        for f0, f1 in itertools.combinations(S, 2):
            others = [x for x in S if x not in (f0, f1)]
            for c in others:
                d, e = [x for x in others if x != c]
                clauses.add(frozenset([
                    -v(f0, f1, c), -v(f0, f1, d, e), v(f0, f1, c, d), v(f0, f1, c, e)
                ]))
    return nv, clauses, v


def build_P1_cnf():
    nv, cl, v = build_loopless_rank4_axioms(14)
    for q in [(0, 1, 3, 6), (0, 2, 5, 8), (0, 4, 7, 9), (10, 11, 12, 13), (0, 4, 5, 6)]:
        cl.add(frozenset([v(*q)]))
    for t in [(0, 2, 3), (0, 7, 8)]:
        cl.add(frozenset([v(*t)]))
    for u1, u2 in itertools.permutations((2, 3)):
        for v1, v2, v3 in itertools.permutations((4, 5, 6)):
            for q2, q3 in itertools.permutations((7, 8)):
                for x0, x1, x2, x3 in itertools.permutations((10, 11, 12, 13)):
                    cl.add(frozenset([
                        -v(0, 1, u2, x3),
                        -v(0, u1, v3, x2),
                        -v(0, v2, q3, x1),
                        -v(x0, v1, q2, 9),
                    ]))
    return nv, cl


def build_P3_cnf():
    nv, cl, v = build_loopless_rank4_axioms(11)
    for q in [(0, 1, 2, 3), (0, 4, 5, 6), (7, 8, 9, 10)]:
        cl.add(frozenset([v(*q)]))
    for a1, a2, a3 in itertools.permutations((1, 2, 3)):
        for b1, b2, b3 in itertools.permutations((4, 5, 6)):
            for c0, c1, c2, c3 in itertools.permutations((7, 8, 9, 10)):
                cl.add(frozenset([
                    -v(0, b1, c2, a3),
                    -v(0, c1, a2, b3),
                    -v(c0, a1, b2, c3),
                ]))
    return nv, cl


def build_P2_cnf():
    nv, cl, v = build_loopless_rank4_axioms(15)
    for q in [(0, 1, 4, 7), (0, 3, 6, 9), (2, 5, 8, 10), (11, 12, 13, 14), (0, 5, 6, 7)]:
        cl.add(frozenset([v(*q)]))
    # Deliberately omit Indep2(0, 10) so P2 holds at m = 2 even when a3 = f(2,3) || p!
    for t in [(2, 3, 4), (0, 8, 9)]:
        cl.add(frozenset([v(*t)]))
    for u0, u1, u2 in itertools.permutations((2, 3, 4)):
        for v1, v2, v3 in itertools.permutations((5, 6, 7)):
            for q2, q3 in itertools.permutations((8, 9)):
                for x0, x1, x2, x3 in itertools.permutations((11, 12, 13, 14)):
                    cl.add(frozenset([
                        -v(0, 1, u2, x3),
                        -v(0, u1, v3, x2),
                        -v(u0, v2, q3, x1),
                        -v(x0, v1, q2, 10),
                    ]))
    return nv, cl


def read_gz_bytes(path: pathlib.Path) -> bytes:
    with gzip.open(path, "rb") as f:
        return f.read()


def parse_dimacs_bytes(raw: bytes):
    clause_list = []
    for line in raw.decode("ascii").splitlines():
        s = line.strip()
        if not s or s.startswith("c") or s.startswith("p"):
            continue
        toks = [int(x) for x in s.split()]
        assert toks[-1] == 0
        clause_list.append(frozenset(toks[:-1]))
    return clause_list


def replay_lrat_strict(core_list, lrat_raw: bytes):
    db = {i + 1: list(c) for i, c in enumerate(core_list)}
    n_lemmas = 0
    n_del = 0
    n_steps = 0
    n_rat = 0
    derived_empty = False
    for lineno, line in enumerate(lrat_raw.decode("ascii").splitlines(), 1):
        toks = line.strip().split()
        if not toks:
            continue
        if toks[1] == "d":
            n_del += 1
            for x in toks[2:]:
                if x == "0":
                    break
                db.pop(int(x), None)
            continue
        cid = int(toks[0])
        assert cid not in db, f"Duplicate clause ID {cid} at line {lineno}"
        i = 1
        lits = []
        while toks[i] != "0":
            lits.append(int(toks[i]))
            i += 1
        i += 1
        hints = []
        while toks[i] != "0":
            h = int(toks[i])
            if h < 0:
                n_rat += 1
                raise AssertionError(f"RAT hint {h} found at line {lineno}")
            hints.append(h)
            i += 1
        false_set = set(lits)
        for lit in lits:
            assert -lit not in false_set, f"Tautological lemma {cid}"
        conflict = False
        for h in hints:
            n_steps += 1
            assert h in db, f"Missing hint clause {h} at {cid}"
            cl = db[h]
            unit_lit = None
            for lit in cl:
                if -lit in false_set:
                    raise AssertionError(f"Hint {h} already satisfied at {cid}")
                if lit not in false_set:
                    if unit_lit is None:
                        unit_lit = lit
                    else:
                        raise AssertionError(f"Hint {h} not unit at {cid}")
            if unit_lit is None:
                conflict = True
                break
            else:
                false_set.add(-unit_lit)
        assert conflict, f"No conflict derived for lemma {cid}"
        db[cid] = lits
        n_lemmas += 1
        if len(lits) == 0:
            derived_empty = True
            break
    assert derived_empty, "Empty clause never derived!"
    return n_lemmas, n_del, n_steps, n_rat


def verify_all_lrat():
    print("=" * 78)
    print("PART A: FROM-SCRATCH CNF + 100% CORE MEMBERSHIP + PURE-PYTHON RUP LRAT AUDIT")
    print("=" * 78)
    specs = [
        ("P1_14el_24swap", build_P1_cnf),
        ("P3_11el_k3m2",   build_P3_cnf),
        ("P2_15el_72R_p",  build_P2_cnf),
    ]
    tot_lemmas = tot_del = tot_steps = tot_rat = 0
    for name, builder in specs:
        t0 = time.perf_counter()
        nv, cnf_set = builder()
        core_gz = LRAT_DIR / f"{name}_p1.core.gz"
        lrat_gz = LRAT_DIR / f"{name}_p2.lrat.gz"
        core_raw = read_gz_bytes(core_gz)
        lrat_raw = read_gz_bytes(lrat_gz)
        h_core = hashlib.sha256(core_raw).hexdigest()
        h_lrat = hashlib.sha256(lrat_raw).hexdigest()
        exp_core, exp_lrat = EXPECTED_SHA256[name]
        assert h_core == exp_core, f"{name} core SHA-256 mismatch: {h_core} != {exp_core}"
        assert h_lrat == exp_lrat, f"{name} lrat SHA-256 mismatch: {h_lrat} != {exp_lrat}"

        core_list = parse_dimacs_bytes(core_raw)
        bad = [c for c in core_list if c not in cnf_set]
        assert len(bad) == 0, f"{name}: {len(bad)} core clauses NOT in from-scratch CNF!"

        n_lem, n_del, n_steps, n_rat = replay_lrat_strict(core_list, lrat_raw)
        tot_lemmas += n_lem
        tot_del += n_del
        tot_steps += n_steps
        tot_rat += n_rat
        dt = time.perf_counter() - t0
        print(
            f"  [PASS] {name:16s} | vars={nv:4d} cnf_uniq={len(cnf_set):6d} core={len(core_list):5d} (bad=0) | "
            f"lemmas={n_lem:5d} del={n_del:5d} steps={n_steps:7d} RAT={n_rat} | {dt:.2f}s"
        )
        print(f"         core SHA-256: {h_core} (raw {len(core_raw)} B, gz {core_gz.stat().st_size} B)")
        print(f"         lrat SHA-256: {h_lrat} (raw {len(lrat_raw)} B, gz {lrat_gz.stat().st_size} B)")
    print(f"  TOTAL PURE-RUP VERIFIED: {tot_lemmas} lemmas, {tot_del} deletions, {tot_steps} propagation steps, {tot_rat} RAT!\n")


# ============================================================================
# PART B: CONSTRUCTIVE MATROID & 2-SUM / DIRECT-SUM ROTA VERIFICATION
# ============================================================================

def f7_is_base(S):
    return len(S) == 3 and len(set(S)) == 3 and (S[0] ^ S[1] ^ S[2]) != 0


def f7_minus_is_base(S):
    if len(S) != 3:
        return False
    fs = frozenset(S)
    if len(fs) != 3:
        return False
    if fs == frozenset({3, 5, 6}):
        return True
    return (S[0] ^ S[1] ^ S[2]) != 0


VAMOS_CIRCUITS = {
    frozenset({0, 1, 2, 3}),
    frozenset({0, 1, 4, 5}),
    frozenset({0, 1, 6, 7}),
    frozenset({2, 3, 4, 5}),
    frozenset({2, 3, 6, 7}),
}


def is_base_vamos(S):
    if len(S) != 4:
        return False
    fs = frozenset(S)
    return len(fs) == 4 and fs not in VAMOS_CIRCUITS


def is_base_pg32(S):
    if len(S) != 4:
        return False
    basis = []
    for x in S:
        v = x
        for b in basis:
            v = min(v, v ^ b)
        if v == 0:
            return False
        basis.append(v)
    return True


def is_base_u24(S):
    return len(S) == 2 and S[0] != S[1]


def make_parallel_ext(is_base, elems, p, extra_copies):
    ext_elems = list(elems) + list(extra_copies)
    par_set = set(extra_copies) | {p}

    def ext_is_base(S):
        if len(set(S)) != len(S):
            return False
        mapped = []
        seen_p = False
        for x in S:
            if x in par_set:
                if seen_p:
                    return False
                seen_p = True
                mapped.append(p)
            else:
                mapped.append(x)
        return is_base(tuple(mapped))

    return ext_elems, ext_is_base


def verify_matroid_basis_axioms(name, elems, r, is_base):
    bases = [frozenset(c) for c in itertools.combinations(elems, r) if is_base(c)]
    bset = set(bases)
    assert len(bases) > 0, f"{name}: no bases"
    for B1 in bases:
        for B2 in bases:
            for x in B1 - B2:
                if not any(((B1 - {x}) | {y}) in bset for y in B2 - B1):
                    raise AssertionError(f"{name} FAILED basis exchange!")
    print(f"  [VERIFIED MATROID] {name:14s}: |E|={len(elems):2d}, rank={r}, |B|={len(bases):4d} (basis-exchange exact)")


# --- Constructive Pinned Cyclic Bands (Ranks 2, 3, 4) ---

def rank2_pinned_cb(is_base_r2, p, B_list, m):
    """Up-right cyclic 2-band {f(j,0), f((j+1)%k, 1)} with f(i,0)==p for i < m."""
    k = len(B_list)
    assert k >= 2 and 0 <= m <= k
    if m == k:
        return [(p, [x for x in B if x != p][0]) for B in B_list]
    if m == 0:
        par = lambda a, b: not is_base_r2((a, b))
        u0, _ = B_list[0]
        diff = -1
        for i in range(k):
            a, b = B_list[i]
            ap, bp = B_list[(i - 1) % k]
            if not ((par(a, ap) and par(b, bp)) or (par(a, bp) and par(b, ap))):
                diff = i
                break
        res = [None] * k
        if diff == -1:
            for i in range(k):
                a, b = B_list[i]
                res[i] = (a, b) if par(a, u0) else (b, a)
        else:
            a, b = B_list[diff]
            ap, bp = B_list[(diff - 1) % k]
            res[diff] = (b, a) if (not par(a, ap) and not par(a, bp)) else (a, b)
            for step in range(1, k):
                i = (diff + step) % k
                prev0 = res[(i - 1) % k][0]
                a, b = B_list[i]
                res[i] = (b, a) if not par(a, prev0) else (a, b)
        for j in range(k):
            assert is_base_r2((res[j][0], res[(j + 1) % k][1]))
        return res

    band = [(p, [x for x in B if x != p][0]) for B in B_list[:m]]
    for idx in range(m, k):
        u0 = band[-1][0]
        v1 = band[0][1]
        a, b = B_list[idx]
        if is_base_r2((u0, b)) and is_base_r2((a, v1)):
            band.append((a, b))
        else:
            assert is_base_r2((u0, a)) and is_base_r2((b, v1))
            band.append((b, a))
    for j in range(k):
        assert is_base_r2((band[j][0], band[(j + 1) % k][1]))
    return band


def rank3_basis_insertion_upright(is_base, p1, y1, z1, x3, y3, p2, B):
    """Up-right 4-swap insertion: swaps (y1, z1) on row k-1 (cols 1,0) and (x3, y3) on row 0 (cols 2,1)."""
    for (y1p, z1p) in [(y1, z1), (z1, y1)]:
        for (x3p, y3p) in [(x3, y3), (y3, x3)]:
            for (z2, y2, x2) in itertools.permutations(B):
                if (is_base((p1, y1p, x2)) and
                    is_base((z1p, y2, x3p)) and
                    is_base((z2, y3p, p2))):
                    return (y1p, z1p, x3p, y3p, z2, y2, x2)
    raise AssertionError("rank3_basis_insertion failed!")


def rank3_pinned_cb(is_base, p, B_list, m):
    """
    LITERAL constructive implementation of Theorem B2 (Rank 3, up-right diagonals
    {f(j,0), f(j+1,1), f(j+2,2)}, f(i,0)==p for i < m) — ZERO p'||p bypass!
    """
    k = len(B_list)
    assert k >= 3 and 0 <= m <= k

    def check(band):
        kk = len(band)
        for i in range(kk):
            assert sorted(band[i], key=str) == sorted(B_list[i], key=str)
            if i < m:
                assert band[i][0] == p
        for j in range(kk):
            assert is_base((band[j][0], band[(j + 1) % kk][1], band[(j + 2) % kk][2]))

    def insert_upright(band, B_new):
        kk = len(band)
        p1 = band[kk - 2][0]
        z1, y1 = band[kk - 1][0], band[kk - 1][1]
        y3, x3 = band[0][1], band[0][2]
        p2 = band[1 % kk][2]
        y1p, z1p, x3p, y3p, z2, y2, x2 = rank3_basis_insertion_upright(
            is_base, p1, y1, z1, x3, y3, p2, B_new
        )
        band = list(band)
        band[kk - 1] = (z1p, y1p, band[kk - 1][2])
        band[0] = (band[0][0], y3p, x3p)  # f(0,0) == p UNTOUCHED!
        band.append((z2, y2, x2))
        return band

    if m == k:
        is_b2 = lambda pair: len(pair) == 2 and is_base((p, pair[0], pair[1]))
        pairs = [tuple(e for e in B if e != p) for B in B_list]
        r2 = rank2_pinned_cb(is_b2, pairs[0][0], pairs, 0)
        band = [(p, y, z) for (y, z) in r2]
        check(band)
        return band

    if m == 0:
        # Base k=2 by symmetric exchange
        band = None
        for r0 in itertools.permutations(B_list[0]):
            for r1 in itertools.permutations(B_list[1]):
                if is_base((r0[0], r1[1], r0[2])) and is_base((r1[0], r0[1], r1[2])):
                    band = [r0, r1]
                    break
            if band:
                break
        assert band is not None
        for idx in range(2, k):
            band = insert_upright(band, B_list[idx])
        check(band)
        return band

    if m == 1:
        b3 = rank3_pinned_cb(is_base, p, B_list[:3], 0)
        c = b3[0].index(p)
        band = [(r[c], r[(c + 1) % 3], r[(c + 2) % 3]) for r in b3]
        for idx in range(3, k):
            band = insert_upright(band, B_list[idx])
        check(band)
        return band

    # 2 <= m <= k - 1: all-pinned on M/p -> literal Hall-on-3-lines -> rank3_basis_insertion
    is_b2 = lambda pair: len(pair) == 2 and is_base((p, pair[0], pair[1]))
    pairs = [tuple(e for e in B if e != p) for B in B_list[:m]]
    r2 = rank2_pinned_cb(is_b2, pairs[0][0], pairs, 0)
    band = [(p, y, z) for (y, z) in r2]
    y_0, z_0 = band[0][1], band[0][2]
    z_1 = band[1][2]
    y_m1 = band[m - 1][1]
    found = None
    for (x, y, z) in itertools.permutations(B_list[m]):
        if is_base((x, y_0, z_1)) and is_base((p, y, z_0)) and is_base((p, y_m1, z)):
            found = (x, y, z)
            break
    assert found is not None, "Literal Hall-on-3-lines failed!"
    band.append(found)
    for idx in range(m + 1, k):
        band = insert_upright(band, B_list[idx])
    check(band)
    return band


def rank4_basis_insertion_144(is_base, d_m2, m0, m1, u0, u1, u2, v0, v1, v2, q0, q1, a3, B):
    for (m0p, m1p) in [(m0, m1), (m1, m0)]:
        for (u0p, u1p, u2p) in itertools.permutations((u0, u1, u2)):
            for (v0p, v1p, v2p) in itertools.permutations((v0, v1, v2)):
                for (q0p, q1p) in [(q0, q1), (q1, q0)]:
                    for (x0, x1, x2, x3) in itertools.permutations(B):
                        if (is_base((d_m2, m1p, u2p, x3)) and
                            is_base((m0p, u1p, x2, v2p)) and
                            is_base((u0p, x1, v1p, q1p)) and
                            is_base((x0, v0p, q0p, a3))):
                            return (m0p, m1p, u0p, u1p, u2p, v0p, v1p, v2p, q0p, q1p, x0, x1, x2, x3)
    raise AssertionError("144-swap failed!")


def rank4_P1_24swap(is_base, p, m1, u1, u2, v1, v2, v3, q2, q3, a3, B):
    for (u1p, u2p) in [(u1, u2), (u2, u1)]:
        for (v1p, v2p, v3p) in itertools.permutations((v1, v2, v3)):
            for (q2p, q3p) in [(q2, q3), (q3, q2)]:
                for (x0, x1, x2, x3) in itertools.permutations(B):
                    if (is_base((p, m1, u2p, x3)) and
                        is_base((p, u1p, x2, v3p)) and
                        is_base((p, x1, v2p, q3p)) and
                        is_base((x0, v1p, q2p, a3))):
                        return (u1p, u2p, v1p, v2p, v3p, q2p, q3p, x0, x1, x2, x3)
    raise AssertionError("P1 24-swap failed!")


def rank4_P2_72R(is_base, p, m1, u0, u1, u2, v1, v2, v3, q2, q3, a3, B):
    for (u0p, u1p, u2p) in itertools.permutations((u0, u1, u2)):
        for (v1p, v2p, v3p) in itertools.permutations((v1, v2, v3)):
            for (q2p, q3p) in [(q2, q3), (q3, q2)]:
                for (x0, x1, x2, x3) in itertools.permutations(B):
                    if (is_base((p, m1, u2p, x3)) and
                        is_base((p, u1p, x2, v3p)) and
                        is_base((u0p, x1, v2p, q3p)) and
                        is_base((x0, v1p, q2p, a3))):
                        return (u0p, u1p, u2p, v1p, v2p, v3p, q2p, q3p, x0, x1, x2, x3)
    raise AssertionError("P2 72R failed!")


def rank4_pinned_cb(is_base, p, B_list, m):
    k = len(B_list)
    assert k >= 4 and 0 <= m <= k

    def check(band, target_list, target_m):
        kk = len(band)
        for i in range(kk):
            assert sorted(band[i], key=str) == sorted(target_list[i], key=str)
            if i < target_m:
                assert band[i][0] == p
        for j in range(kk):
            assert is_base((band[j][0], band[(j + 1) % kk][1], band[(j + 2) % kk][2], band[(j + 3) % kk][3]))

    def insert_144(band, B_new):
        kk = len(band)
        d_m2 = band[(kk - 3) % kk][0]
        m0, m1 = band[(kk - 2) % kk][0], band[(kk - 2) % kk][1]
        u0, u1, u2 = band[kk - 1][0], band[kk - 1][1], band[kk - 1][2]
        v0, v1, v2 = band[0][1], band[0][2], band[0][3]
        q0, q1 = band[1 % kk][2], band[1 % kk][3]
        a3 = band[2 % kk][3]
        m0p, m1p, u0p, u1p, u2p, v0p, v1p, v2p, q0p, q1p, x0, x1, x2, x3 = rank4_basis_insertion_144(
            is_base, d_m2, m0, m1, u0, u1, u2, v0, v1, v2, q0, q1, a3, B_new
        )
        b_copy = [list(r) for r in band]
        b_copy[(kk - 2) % kk][0], b_copy[(kk - 2) % kk][1] = m0p, m1p
        b_copy[kk - 1][0], b_copy[kk - 1][1], b_copy[kk - 1][2] = u0p, u1p, u2p
        b_copy[0][1], b_copy[0][2], b_copy[0][3] = v0p, v1p, v2p
        b_copy[1 % kk][2], b_copy[1 % kk][3] = q0p, q1p
        return [tuple(r) for r in b_copy] + [(x0, x1, x2, x3)]

    if m == k:
        is_b3 = lambda T: len(T) == 3 and is_base((p, T[0], T[1], T[2]))
        B3 = [tuple(x for x in B if x != p) for B in B_list]
        r3 = rank3_pinned_cb(is_b3, B3[0][0], B3, 0)
        band = [(p, x, y, z) for (x, y, z) in r3]
        check(band, B_list, m)
        return band

    if m == 0:
        b3 = None
        for r0 in itertools.permutations(B_list[0]):
            for r1 in itertools.permutations(B_list[1]):
                for r2 in itertools.permutations(B_list[2]):
                    rows = [r0, r1, r2]
                    if all(is_base((rows[j][0], rows[(j + 1) % 3][1], rows[(j + 2) % 3][2], rows[j][3])) for j in range(3)):
                        b3 = rows
                        break
                if b3:
                    break
            if b3:
                break
        assert b3 is not None
        band = b3
        for idx in range(3, k):
            band = insert_144(band, B_list[idx])
        check(band, B_list, 0)
        return band

    if m == 1:
        b4 = rank4_pinned_cb(is_base, p, B_list[:4], 0)
        c = b4[0].index(p)
        band = [(r[c], r[(c + 1) % 4], r[(c + 2) % 4], r[(c + 3) % 4]) for r in b4]
        for idx in range(4, k):
            band = insert_144(band, B_list[idx])
        check(band, B_list, 1)
        return band

    if m == 2:
        band = None
        p0s = [r for r in itertools.permutations(B_list[0]) if r[0] == p]
        p1s = [r for r in itertools.permutations(B_list[1]) if r[0] == p]
        for r0 in p0s:
            for r1 in p1s:
                for r2 in itertools.permutations(B_list[2]):
                    rows = [r0, r1, r2]
                    if all(is_base((rows[j][0], rows[(j + 1) % 3][1], rows[(j + 2) % 3][2], rows[j][3])) for j in range(3)):
                        band = rows
                        break
                if band:
                    break
            if band:
                break
        assert band is not None
        m1 = band[1][1]
        u0, u1, u2 = band[2][0], band[2][1], band[2][2]
        v1, v2, v3 = band[0][1], band[0][2], band[0][3]
        q2, q3 = band[1][2], band[1][3]
        a3 = band[2][3]
        u0p, u1p, u2p, v1p, v2p, v3p, q2p, q3p, x0, x1, x2, x3 = rank4_P2_72R(
            is_base, p, m1, u0, u1, u2, v1, v2, v3, q2, q3, a3, B_list[3]
        )
        band = [
            (p, v1p, v2p, v3p),
            (p, m1, q2p, q3p),
            (u0p, u1p, u2p, a3),
            (x0, x1, x2, x3),
        ]
        check(band, B_list[:4], 2)
        for idx in range(4, k):
            band = insert_144(band, B_list[idx])
        check(band, B_list, 2)
        return band

    # 3 <= m <= k - 1
    is_b3 = lambda T: len(T) == 3 and is_base((p, T[0], T[1], T[2]))
    B3 = [tuple(x for x in B if x != p) for B in B_list[:m]]
    r3 = rank3_pinned_cb(is_b3, B3[0][0], B3, 0)
    band = [(p, x, y, z) for (x, y, z) in r3]
    m1 = band[(m - 2) % m][1]
    u1, u2 = band[m - 1][1], band[m - 1][2]
    v1, v2, v3 = band[0][1], band[0][2], band[0][3]
    q2, q3 = band[1 % m][2], band[1 % m][3]
    a3 = band[2 % m][3]
    u1p, u2p, v1p, v2p, v3p, q2p, q3p, x0, x1, x2, x3 = rank4_P1_24swap(
        is_base, p, m1, u1, u2, v1, v2, v3, q2, q3, a3, B_list[m]
    )
    b_copy = [list(r) for r in band]
    b_copy[m - 1][1], b_copy[m - 1][2] = u1p, u2p
    b_copy[0][1], b_copy[0][2], b_copy[0][3] = v1p, v2p, v3p
    b_copy[1 % m][2], b_copy[1 % m][3] = q2p, q3p
    band = [tuple(r) for r in b_copy] + [(x0, x1, x2, x3)]
    check(band, B_list[:m + 1], m)

    if k >= m + 2:
        kk = len(band)
        m1 = band[kk - 2][1]
        u0, u1, u2 = band[kk - 1][0], band[kk - 1][1], band[kk - 1][2]
        v1, v2, v3 = band[0][1], band[0][2], band[0][3]
        q2, q3 = band[1][2], band[1][3]
        a3 = band[2][3]
        u0p, u1p, u2p, v1p, v2p, v3p, q2p, q3p, x0, x1, x2, x3 = rank4_P2_72R(
            is_base, p, m1, u0, u1, u2, v1, v2, v3, q2, q3, a3, B_list[m + 1]
        )
        b_copy = [list(r) for r in band]
        b_copy[kk - 1][0], b_copy[kk - 1][1], b_copy[kk - 1][2] = u0p, u1p, u2p
        b_copy[0][1], b_copy[0][2], b_copy[0][3] = v1p, v2p, v3p
        b_copy[1][2], b_copy[1][3] = q2p, q3p
        band = [tuple(r) for r in b_copy] + [(x0, x1, x2, x3)]
        check(band, B_list[:m + 2], m)

    for idx in range(m + 2, k):
        band = insert_144(band, B_list[idx])
    check(band, B_list, m)
    return band


def pack_two_sum_cyclic_band(r1, p1, cb1, r2, p2, cb2, bases_M, off, k1):
    """
    Exact Theorem B1 packing (up-right cyclic (r1+r2-1)-band of length k) for a 2-sum
    whose Type-I rows occupy the cyclically contiguous arc (i - off) % k < k1!
    """
    k = len(bases_M)
    r = r1 + r2 - 1
    # Shift so Type-I is 0..k1-1
    Bsh = [bases_M[(i + off) % k] for i in range(k)]
    B1_sh, B2_sh = [], []
    for i in range(k):
        s1 = tuple(e for (side, e) in Bsh[i] if side == 1)
        s2 = tuple(e for (side, e) in Bsh[i] if side == 2)
        if i < k1:
            assert len(s1) == r1 and len(s2) == r2 - 1
            B1_sh.append(s1)
            B2_sh.append(s2 + (p2,))
        else:
            assert len(s1) == r1 - 1 and len(s2) == r2
            B1_sh.append(s1 + (p1,))
            B2_sh.append(s2)
    # Reverse B1_sh so Type-II rows become 0..k-k1-1
    B1_rev = [B1_sh[k - 1 - t] for t in range(k)]
    f1_rev = cb1(B1_rev, k - k1)
    f1 = [f1_rev[k - 1 - i] for i in range(k)]
    f2 = cb2(B2_sh, k1)
    # Assemble gsh(i, d)
    gsh = []
    for i in range(k):
        row = []
        for d in range(r):
            if d < r1 - 1:
                row.append((1, f1[i][r1 - 1 - d]))
            elif d == r1 - 1:
                row.append((1, f1[i][0]) if i < k1 else (2, f2[i][0]))
            else:
                row.append((2, f2[i][d - (r1 - 1)]))
        gsh.append(tuple(row))
    # Unshift back to original row order
    return [gsh[(i - off) % k] for i in range(k)]


def make_2sum_tester(r1, elems1, is_b1, p1, cb1, r2, elems2, is_b2, p2, cb2):
    r = r1 + r2 - 1
    E1 = [e for e in elems1 if e != p1]
    E2 = [e for e in elems2 if e != p2]
    B1_del = [tuple(c) for c in itertools.combinations(E1, r1) if is_b1(c)]
    B1_con = [tuple(c) for c in itertools.combinations(E1, r1 - 1) if is_b1(c + (p1,))]
    B2_del = [tuple(c) for c in itertools.combinations(E2, r2) if is_b2(c)]
    B2_con = [tuple(c) for c in itertools.combinations(E2, r2 - 1) if is_b2(c + (p2,))]

    def is_base_2sum(S):
        if len(S) != r or len(set(S)) != r:
            return False
        s1 = tuple(e for (side, e) in S if side == 1)
        s2 = tuple(e for (side, e) in S if side == 2)
        if len(s1) == r1 and len(s2) == r2 - 1:
            return is_b1(s1) and is_b2(s2 + (p2,))
        if len(s1) == r1 - 1 and len(s2) == r2:
            return is_b1(s1 + (p1,)) and is_b2(s2)
        return False

    def is_type1(B):
        s1 = tuple(e for (side, e) in B if side == 1)
        return len(s1) == r1

    return r, B1_del, B1_con, B2_del, B2_con, is_base_2sum, is_type1


def run_2sum_rota_suite(name, r1, elems1, is_b1, p1, cb1, r2, elems2, is_b2, p2, cb2,
                        n_trials=40, force_par=None, seed=2026):
    n, B1_del, B1_con, B2_del, B2_con, is_base_2sum, _ = make_2sum_tester(
        r1, elems1, is_b1, p1, cb1, r2, elems2, is_b2, p2, cb2
    )
    B1_del_par = [b for b in B1_del if force_par in b] if force_par is not None else B1_del
    assert B1_del_par
    rng = random.Random(seed)
    for trial in range(n_trials):
        k1 = trial % (n + 1)
        bases_M = []
        for i in range(n):
            if i < k1:
                a = rng.choice(B1_del_par if (trial % 2 == 0) else B1_del)
                c = rng.choice(B2_con)
            else:
                a = rng.choice(B1_con)
                c = rng.choice(B2_del)
            bases_M.append(tuple((1, e) for e in a) + tuple((2, e) for e in c))
        g = pack_two_sum_cyclic_band(r1, p1, cb1, r2, p2, cb2, bases_M, 0, k1)
        # Convert cyclic n-band g into n x n Rota matrix A[i][j] = g[i][(i - j) % n]
        A = [[g[i][(i - j) % n] for j in range(n)] for i in range(n)]
        for i in range(n):
            assert sorted(A[i], key=str) == sorted(bases_M[i], key=str), f"{name}: row {i} mismatch"
        for j in range(n):
            col = tuple(A[i][j] for i in range(n))
            assert is_base_2sum(col), f"{name}: col {j} not a basis!"
    print(f"  [PASS] {name:42s} (rank {n}): {n_trials:3d}/{n_trials:3d} {n}x{n} Rota arrays (all k1=0..{n})")


def verify_direct_sum_venn4(cb_f7, cb_f7m, cb_v8, cb_u24, n_trials=20):
    """Verify Venn-4 simultaneous contiguity direct sum of TWO non-rep 2-sums + F_7 (rank 5+5+3=13)."""
    f7_elems = list(range(1, 8))
    v8_elems = list(range(8))
    u24_elems = [0, 1, 2, 3]
    rT1, B1d, B1c, B2d, B2c, is_bT1, is_t1_T1 = make_2sum_tester(
        3, f7_elems, f7_is_base, 1, cb_f7, 3, f7_elems, f7_minus_is_base, 1, cb_f7m
    )
    rT2, V1d, V1c, U2d, U2c, is_bT2, is_t1_T2 = make_2sum_tester(
        4, v8_elems, is_base_vamos, 0, cb_v8, 2, u24_elems, is_base_u24, 0, cb_u24
    )
    f7_bases = [tuple(c) for c in itertools.combinations(f7_elems, 3) if f7_is_base(c)]
    n = rT1 + rT2 + 3  # 13
    rng = random.Random(20261211)
    for _ in range(n_trials):
        # Generate n completely arbitrary (interleaved!) bases of T1 (+) T2 (+) F7
        BT1, BT2, BF = [], [], []
        for _i in range(n):
            if rng.random() < 0.5:
                BT1.append(tuple((1, e) for e in rng.choice(B1d)) + tuple((2, e) for e in rng.choice(B2c)))
            else:
                BT1.append(tuple((1, e) for e in rng.choice(B1c)) + tuple((2, e) for e in rng.choice(B2d)))
            if rng.random() < 0.5:
                BT2.append(tuple((1, e) for e in rng.choice(V1d)) + tuple((2, e) for e in rng.choice(U2c)))
            else:
                BT2.append(tuple((1, e) for e in rng.choice(V1c)) + tuple((2, e) for e in rng.choice(U2d)))
            BF.append(rng.choice(f7_bases))
        # Venn-4 permutation: (T,F)->0, (T,T)->1, (F,T)->2, (F,F)->3
        def bkt(i):
            p1, p2 = is_t1_T1(BT1[i]), is_t1_T2(BT2[i])
            return (1 if p2 else 0) if p1 else (2 if p2 else 3)
        order = sorted(range(n), key=bkt)
        n0 = sum(1 for i in order if bkt(i) < 1)
        n1 = sum(1 for i in order if bkt(i) < 2)
        n2 = sum(1 for i in order if bkt(i) < 3)
        gT1 = pack_two_sum_cyclic_band(3, 1, cb_f7, 3, 1, cb_f7m, [BT1[i] for i in order], 0, n1)
        gT2 = pack_two_sum_cyclic_band(4, 0, cb_v8, 2, 0, cb_u24, [BT2[i] for i in order], n0, n2 - n0)
        gF = rank3_pinned_cb(f7_is_base, 1, [BF[i] for i in order], 0)
        # Assemble combined cyclic 13-band and un-permute rows back to original indices
        inv_order = [0] * n
        for pos, orig in enumerate(order):
            inv_order[orig] = pos
        F_band = [
            tuple(("T1", x) for x in gT1[pos]) + tuple(("T2", y) for y in gT2[pos]) + tuple(("F", z) for z in gF[pos])
            for pos in range(n)
        ]
        A = [[F_band[inv_order[i]][(inv_order[i] - j) % n] for j in range(n)] for i in range(n)]
        for i in range(n):
            target = (
                tuple(("T1", x) for x in BT1[i])
                + tuple(("T2", y) for y in BT2[i])
                + tuple(("F", z) for z in BF[i])
            )
            assert sorted(A[i], key=str) == sorted(target, key=str)
        for j in range(n):
            col = [A[i][j] for i in range(n)]
            c1 = tuple(x for (tag, x) in col if tag == "T1")
            c2 = tuple(x for (tag, x) in col if tag == "T2")
            c3 = tuple(x for (tag, x) in col if tag == "F")
            assert is_bT1(c1) and is_bT2(c2) and f7_is_base(c3)
    print(f"  [PASS] (F_7 +_2 F_7^-) (+) (V_8 +_2 U_{{2,4}}) (+) F_7 (rank 13): {n_trials}/{n_trials} 13x13 Rota arrays (Venn-4)!")


def verify_all_constructive():
    print("=" * 78)
    print("PART B: CONSTRUCTIVE NON-REGULAR, NON-REPRESENTABLE & PARALLEL-TO-p SUITE")
    print("=" * 78)
    f7_elems = list(range(1, 8))
    v8_elems = list(range(8))
    u24_elems = [0, 1, 2, 3]
    pg_elems = list(range(1, 16))

    f7p_elems, f7p_base = make_parallel_ext(f7_is_base, f7_elems, 1, [99])
    f7mp_elems, f7mp_base = make_parallel_ext(f7_minus_is_base, f7_elems, 1, [99])
    v8p_elems, v8p_base = make_parallel_ext(is_base_vamos, v8_elems, 0, [99])
    u24p_elems, u24p_base = make_parallel_ext(is_base_u24, u24_elems, 0, [99])
    pgp_elems, pgp_base = make_parallel_ext(is_base_pg32, pg_elems, 1, [99])

    print("-- 1. Exact Matroid Basis-Exchange Verification --")
    verify_matroid_basis_axioms("F_7", f7_elems, 3, f7_is_base)
    verify_matroid_basis_axioms("F_7^-", f7_elems, 3, f7_minus_is_base)
    verify_matroid_basis_axioms("Vamos V_8", v8_elems, 4, is_base_vamos)
    verify_matroid_basis_axioms("U_{2,4}", u24_elems, 2, is_base_u24)
    verify_matroid_basis_axioms("F_7^{+p}", f7p_elems, 3, f7p_base)
    verify_matroid_basis_axioms("V_8^{+p}", v8p_elems, 4, v8p_base)
    verify_matroid_basis_axioms("U_{2,4}^{+p}", u24p_elems, 2, u24p_base)

    cb_f7 = lambda B, m: rank3_pinned_cb(f7_is_base, 1, B, m)
    cb_f7m = lambda B, m: rank3_pinned_cb(f7_minus_is_base, 1, B, m)
    cb_f7p = lambda B, m: rank3_pinned_cb(f7p_base, 1, B, m)
    cb_v8 = lambda B, m: rank4_pinned_cb(is_base_vamos, 0, B, m)
    cb_v8p = lambda B, m: rank4_pinned_cb(v8p_base, 0, B, m)
    cb_pg = lambda B, m: rank4_pinned_cb(is_base_pg32, 1, B, m)
    cb_pgp = lambda B, m: rank4_pinned_cb(pgp_base, 1, B, m)
    cb_u24 = lambda B, m: rank2_pinned_cb(is_base_u24, 0, B, m)
    cb_u24p = lambda B, m: rank2_pinned_cb(u24p_base, 0, B, m)

    print("\n-- 2. Non-Regular & Non-Representable 2-Sum Rota Arrays (Ranks 5, 6, 7) --")
    run_2sum_rota_suite("F_7 (+_2) F_7 [binary non-reg, r=5]", 3, f7_elems, f7_is_base, 1, cb_f7,
                        3, f7_elems, f7_is_base, 1, cb_f7, n_trials=60)
    run_2sum_rota_suite("F_7 (+_2) F_7^- [NON-REP, r=5]", 3, f7_elems, f7_is_base, 1, cb_f7,
                        3, f7_elems, f7_minus_is_base, 1, cb_f7m, n_trials=60)
    run_2sum_rota_suite("V_8 (+_2) U_{2,4} [NON-REP, r=5]", 4, v8_elems, is_base_vamos, 0, cb_v8,
                        2, u24_elems, is_base_u24, 0, cb_u24, n_trials=48)
    run_2sum_rota_suite("V_8 (+_2) F_7 [NON-REP, r=6]", 4, v8_elems, is_base_vamos, 0, cb_v8,
                        3, f7_elems, f7_is_base, 1, cb_f7, n_trials=28)
    run_2sum_rota_suite("V_8 (+_2) V_8 [NON-REP, r=7]", 4, v8_elems, is_base_vamos, 0, cb_v8,
                        4, v8_elems, is_base_vamos, 0, cb_v8, n_trials=24)
    run_2sum_rota_suite("PG(3,2) (+_2) U_{2,4} [quaternary non-reg, r=5]", 4, pg_elems, is_base_pg32, 1, cb_pg,
                        2, u24_elems, is_base_u24, 0, cb_u24, n_trials=48)
    run_2sum_rota_suite("PG(3,2) (+_2) F_7 [binary non-reg, r=6]", 4, pg_elems, is_base_pg32, 1, cb_pg,
                        3, f7_elems, f7_is_base, 1, cb_f7, n_trials=28)
    run_2sum_rota_suite("PG(3,2) (+_2) PG(3,2) [binary non-reg, r=7]", 4, pg_elems, is_base_pg32, 1, cb_pg,
                        4, pg_elems, is_base_pg32, 1, cb_pg, n_trials=24)

    print("\n-- 3. Parallel-to-p Adversarial Stress Suite --")
    run_2sum_rota_suite("F_7^{+p} (+_2) F_7^- [p'||p SIMPLE r=5]", 3, f7p_elems, f7p_base, 1, cb_f7p,
                        3, f7_elems, f7_minus_is_base, 1, cb_f7m, n_trials=60, force_par=99)
    run_2sum_rota_suite("V_8^{+p} (+_2) U_{2,4} [p'||p NON-REP r=5]", 4, v8p_elems, v8p_base, 0, cb_v8p,
                        2, u24_elems, is_base_u24, 0, cb_u24, n_trials=48, force_par=99)
    run_2sum_rota_suite("PG(3,2)^{+p} (+_2) U_{2,4}^{+p} [BOTH p'||p]", 4, pgp_elems, pgp_base, 1, cb_pgp,
                        2, u24p_elems, u24p_base, 0, cb_u24p, n_trials=36, force_par=99)

    # Explicit P2 (m=2) stress test with a3 = f(2,3) || p in V_8^{+p}
    rng = random.Random(999)
    b_p = [tuple(c) for c in itertools.combinations(v8p_elems, 4) if 0 in c and v8p_base(c)]
    b_99 = [tuple(c) for c in itertools.combinations(v8p_elems, 4) if 99 in c and v8p_base(c)]
    b_all = [tuple(c) for c in itertools.combinations(v8p_elems, 4) if v8p_base(c)]
    p2_tested = 0
    for _ in range(100):
        B0, B1, B2, B3 = rng.choice(b_p), rng.choice(b_p), rng.choice(b_99), rng.choice(b_all)
        found = None
        for r0 in [r for r in itertools.permutations(B0) if r[0] == 0]:
            for r1 in [r for r in itertools.permutations(B1) if r[0] == 0]:
                for r2 in [r for r in itertools.permutations(B2) if r[3] == 99]:
                    rows = [r0, r1, r2]
                    if all(v8p_base((rows[j][0], rows[(j + 1) % 3][1], rows[(j + 2) % 3][2], rows[j][3])) for j in range(3)):
                        found = rows
                        break
                if found:
                    break
            if found:
                break
        if found is None:
            continue
        assert found[2][3] == 99
        rank4_P2_72R(
            v8p_base, 0, found[1][1],
            found[2][0], found[2][1], found[2][2],
            found[0][1], found[0][2], found[0][3],
            found[1][2], found[1][3], found[2][3], B3
        )
        p2_tested += 1
    assert p2_tested >= 50
    print(f"  [PASS] Explicit P2 (m=2) with a_3 = f(2,3) || p in V_8^{{+p}}: {p2_tested}/{p2_tested} succeeded!")

    # Direct Hall-on-3-lines on parallel extensions (zero bypass)
    for label, elems, is_b in [("F_7^{+p}", f7p_elems, f7p_base), ("F_7^{-,+p}", f7mp_elems, f7mp_base)]:
        bp = [tuple(c) for c in itertools.combinations(elems, 3) if 1 in c and is_b(c)]
        ba = [tuple(c) for c in itertools.combinations(elems, 3) if is_b(c)]
        for k in range(3, 8):
            for m in range(2, k):
                for _ in range(15):
                    B_list = [rng.choice(bp) for _ in range(m)] + [rng.choice(ba) for _ in range(k - m)]
                    rank3_pinned_cb(is_b, 1, B_list, m)
        print(f"  [PASS] Literal Hall-on-3-lines (Theorem B2, zero bypass): {label} across k=3..7, m=2..k-1!")

    print("\n-- 4. Venn-4 Direct-Sum Lifting with Two Non-Representable 2-Sums --")
    verify_direct_sum_venn4(cb_f7, cb_f7m, cb_v8, cb_u24, n_trials=20)


def main():
    t0 = time.perf_counter()
    verify_all_lrat()
    verify_all_constructive()
    print(f"\nALL VERIFICATION CHECKS PASSED (0 failures) in {time.perf_counter() - t0:.2f}s!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
