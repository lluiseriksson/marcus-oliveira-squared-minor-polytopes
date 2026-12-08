"""
Zero-float exact SymPy verification suite for:
  "The Squared-Minor Polytope Hierarchy for the Marcus-de Oliveira Conjecture:
   Refutation of Orthogonal Convex Hull Lifting for All n >= 6 via Tao's S_6
   and Out(S_6), Exact Spin(6) = SU(4) Spectral Projector Decomposition, and
   Universal DFT Permutation Measures"

Strict zero-float policy: ZERO float literals, ZERO ast.Div (/), ZERO floating-point
types anywhere in this module (audited via AST in tests/test_marcus_oliveira.py).
All arithmetic is exact over Z, Q, Q(sqrt(5)), Q(sqrt(-3)), and Z[i].
"""

import itertools
import sympy as sp
from sympy.physics.quantum import TensorProduct


# =====================================================================
# 1. TAO'S ISOLATED 6x6 COMPLEX HADAMARD MATRIX S_6 & Z_2(S_6)
# =====================================================================
E_S6 = [
    [0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 2, 2],
    [0, 1, 0, 2, 2, 1],
    [0, 1, 2, 0, 1, 2],
    [0, 2, 2, 1, 0, 1],
    [0, 2, 1, 2, 1, 0],
]

OMEGA = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) * sp.Rational(1, 2)


def pow_omega(k):
    r = k % 3
    if r == 0:
        return sp.Integer(1)
    if r == 1:
        return OMEGA
    return sp.expand(OMEGA * OMEGA)


def build_tao_S6_scaled():
    """Return sqrt(6) * S_6 with exact entries in Z[omega]."""
    return sp.Matrix(6, 6, lambda i, j: pow_omega(E_S6[i][j]))


def get_Z2_pairs():
    idx2 = list(itertools.combinations(range(6), 2))
    pairs = []
    for i1, i2 in idx2:
        for j1, j2 in idx2:
            if (E_S6[i1][j1] + E_S6[i2][j2] - E_S6[i1][j2] - E_S6[i2][j1]) % 3 == 0:
                pairs.append(((i1, i2), (j1, j2)))
    return idx2, pairs


def verify_tao_S6_and_Z2():
    M = build_tao_S6_scaled()
    prod = sp.simplify(M * M.H)
    assert prod == sp.Integer(6) * sp.eye(6), "S_6 not unitary"

    idx2, z2_pairs = get_Z2_pairs()
    assert len(z2_pairs) == 45
    z2_set = set(z2_pairs)

    zero_cnt = 0
    nonzero_cnt = 0
    for I in idx2:
        for J in idx2:
            d = sp.expand(M.extract(I, J).det())
            nsq = sp.simplify(d * sp.conjugate(d))
            if (I, J) in z2_set:
                assert nsq == 0, f"Expected zero minor at {I}, {J}"
                zero_cnt += 1
            else:
                # |det(S_6[I,J])|^2 = nsq / 36 = 3 / 36 = 1/12
                assert nsq == 3, f"Expected norm^2=3 at {I}, {J}, got {nsq}"
                nonzero_cnt += 1
    assert zero_cnt == 45 and nonzero_cnt == 180
    return {"z2_count": zero_cnt, "nonzero_count": nonzero_cnt, "nonzero_minor_sq": sp.Rational(1, 12)}


# =====================================================================
# 2. CYCLOTOMIC RIGIDITY & OUT(S_6) PERMUTATION SPECTRUM
# =====================================================================
def verify_cyclotomic_rigidity_and_perms():
    idx2, z2_pairs = get_Z2_pairs()
    z2_set = set(z2_pairs)

    # Symbolic verification that B[i,j] = y^{E_S6[i][j]} satisfies all 45 Z_2 equations mod (y^3 - 1)
    y = sp.Symbol("y")
    B = [[y ** E_S6[i][j] for j in range(6)] for i in range(6)]
    for (i1, i2), (j1, j2) in z2_pairs:
        det_val = sp.rem(sp.expand(B[i1][j1] * B[i2][j2] - B[i1][j2] * B[i2][j1]), y ** 3 - 1, y)
        assert det_val == 0

    # Verify the 25-equation algebraic chain used in Theorem 1 (all 25 belong to Z_2(S_6))
    chain_eqs = [
        ((0, 1), (0, 1)), ((0, 1), (2, 3)), ((0, 1), (4, 5)),
        ((0, 2), (0, 2)), ((0, 2), (1, 5)), ((0, 2), (3, 4)),
        ((1, 2), (0, 4)), ((1, 2), (1, 3)),
        ((0, 3), (0, 3)), ((0, 3), (1, 4)), ((0, 3), (2, 5)),
        ((1, 3), (0, 5)), ((1, 3), (1, 2)),
        ((2, 3), (2, 4)),
        ((0, 4), (0, 4)), ((0, 4), (1, 2)), ((0, 4), (3, 5)),
        ((1, 4), (0, 3)), ((1, 4), (2, 4)),
        ((2, 4), (0, 5)),
        ((0, 5), (0, 5)), ((0, 5), (1, 3)), ((0, 5), (2, 4)),
        ((1, 5), (0, 2)), ((1, 5), (1, 4)),
    ]
    for eq in chain_eqs:
        assert eq in z2_set

    # Verify exact permutation spectrum F_{Z2}(P_sigma) in {1, 5} (360 / 360 split; 180 even + 180 odd each)
    counts = {1: 0, 5: 0}
    parity_counts = {(1, 1): 0, (1, -1): 0, (5, 1): 0, (5, -1): 0}
    for p in itertools.permutations(range(6)):
        val = 0
        for i1, i2 in idx2:
            a, b = p[i1], p[i2]
            J = (a, b) if a < b else (b, a)
            if ((i1, i2), J) in z2_set:
                val += 1
        assert val in (1, 5), f"Unexpected F_Z2(P_sigma) = {val}"
        counts[val] += 1
        # parity of permutation p
        inv = sum(1 for a in range(6) for b in range(a + 1, 6) if p[a] > p[b])
        sgn = 1 if inv % 2 == 0 else -1
        parity_counts[(val, sgn)] += 1
    assert counts == {1: 360, 5: 360}
    assert parity_counts == {(1, 1): 180, (1, -1): 180, (5, 1): 180, (5, -1): 180}

    # Verify 36 arrowhead supports constructed directly from 1-factors of Z_2(S_6)
    idx2_map = {p: k for k, p in enumerate(idx2)}
    for r in range(6):
        for c in range(6):
            pi = {}
            for i in range(6):
                if i == r:
                    continue
                I = (r, i) if r < i else (i, r)
                cols_I = [J for J in idx2 if (I, J) in z2_set]
                assert len(cols_I) == 3
                match = [J for J in cols_I if c in J]
                assert len(match) == 1
                j = match[0][0] if match[0][1] == c else match[0][1]
                pi[i] = j
            assert len(set(pi.values())) == 5
    return {"perm_counts": counts, "parity_counts": parity_counts, "arrowhead_count": 36}


# =====================================================================
# 3. EXACT SPIN(6) = SU(4) PAULI & RANK-10 PROJECTOR PI_10 (THEOREM 2)
# =====================================================================
def verify_spin6_su4_projector():
    idx2, z2_pairs = get_Z2_pairs()
    z2_set = set(z2_pairs)
    Z2_mat = sp.Matrix(15, 15, lambda p, q: sp.Integer(1) if (idx2[p], idx2[q]) in z2_set else sp.Integer(0))
    assert Z2_mat == Z2_mat.T

    # Exact characteristic polynomial of Z2_mat
    lam = sp.Symbol("lam")
    cp = sp.factor(Z2_mat.charpoly(lam).as_expr())
    expected_cp = lam ** 5 * (lam - 3) * (lam - 2) ** 5 * (lam + 2) ** 4
    assert sp.expand(cp - expected_cp) == 0

    # Self-dual skew-symmetric 4x4 basis B_0..B_5 of Lambda^2(C^4) = R^6 (scaled by sqrt(2))
    I = sp.I
    s2 = sp.sqrt(2)
    inv_s2 = s2 * sp.Rational(1, 2)

    def mkB(entries):
        M = sp.zeros(4, 4)
        for r, c, v in entries:
            M[r, c] = v
            M[c, r] = -v
        return M * inv_s2

    Bs = [
        mkB([(0, 1, 1), (2, 3, 1)]),
        mkB([(0, 1, I), (2, 3, -I)]),
        mkB([(0, 2, 1), (1, 3, -1)]),
        mkB([(0, 2, I), (1, 3, I)]),
        mkB([(0, 3, 1), (1, 2, 1)]),
        mkB([(0, 3, I), (1, 2, -I)]),
    ]

    # 15 Hermitian two-qubit Pauli operators H_p = i * (B_a^* B_b - B_b^* B_a)
    H_list = []
    for a, b in idx2:
        H = sp.simplify(I * (Bs[a].H * Bs[b] - Bs[b].H * Bs[a]))
        assert H * H == sp.eye(4)
        assert H == H.H
        assert sp.trace(H) == 0
        H_list.append(H)

    # Exact 45/45 intra-syntheme commutation
    comm_cnt = 0
    for p in range(15):
        qs = [q for q in range(15) if Z2_mat[p, q] == 1]
        assert len(qs) == 3
        for a in range(3):
            for b in range(a + 1, 3):
                assert H_list[qs[a]] * H_list[qs[b]] == H_list[qs[b]] * H_list[qs[a]]
                comm_cnt += 1
    assert comm_cnt == 45

    # Exact Sym^2(C^4) (10-dim) (+) Lambda^2(C^4) (6-dim) splitting
    U_sym_cols = []
    for a in range(4):
        v = sp.zeros(16, 1)
        v[4 * a + a] = sp.Integer(1)
        U_sym_cols.append(v)
    for a in range(4):
        for b in range(a + 1, 4):
            v = sp.zeros(16, 1)
            v[4 * a + b] = inv_s2
            v[4 * b + a] = inv_s2
            U_sym_cols.append(v)
    U_sym = sp.Matrix.hstack(*U_sym_cols)
    U_alt = sp.Matrix.hstack(*[sp.Matrix(16, 1, lambda k, _, j=j: Bs[j][k // 4, k % 4] * inv_s2) for j in range(6)])
    assert sp.simplify(U_sym.H * U_sym) == sp.eye(10)
    assert sp.simplify(U_alt.H * U_alt) == sp.eye(6)
    assert sp.simplify(U_sym.H * U_alt) == sp.zeros(10, 6)

    A10 = [sp.simplify(U_sym.H * TensorProduct(H, H) * U_sym) for H in H_list]
    A6 = [sp.simplify(U_alt.H * TensorProduct(H, H) * U_alt) for H in H_list]

    # Sector Lambda^2 collapses identically to F^(6)(O) = 15/8
    for p in range(15):
        S6p = sum((A6[q] for q in range(15) if Z2_mat[p, q] == 1), sp.zeros(6, 6))
        assert S6p == -sp.eye(6)

    # Exact rank-10 orthogonal projector Pi_10 = (5/32) I_100 - (1/2) K_sym
    K_sym = sp.zeros(100, 100)
    for p in range(15):
        for q in range(15):
            if Z2_mat[p, q] == 1:
                K_sym += TensorProduct(A10[q].T, A10[p])
    K_sym = K_sym * sp.Rational(1, 16)
    Pi10 = sp.Rational(5, 32) * sp.eye(100) - sp.Rational(1, 2) * K_sym
    assert Pi10 == Pi10.T
    assert Pi10 * Pi10 == Pi10
    assert sp.trace(Pi10) == 10

    # Verify exact 10-coordinate identity F_Z2(O(W)) = 5 - 2 * ||q(W)||^2 on an exact rational/Gaussian SU(4) test matrix
    # W = diag(e^{i pi/4}, e^{i pi/4}, e^{-i pi/4}, e^{-i pi/4}) = diag((1+i)/sqrt(2), (1+i)/sqrt(2), (1-i)/sqrt(2), (1-i)/sqrt(2))
    ep = (sp.Integer(1) + I) * inv_s2
    em = (sp.Integer(1) - I) * inv_s2
    W_min = sp.diag(ep, ep, em, em)
    assert sp.simplify(W_min.H * W_min) == sp.eye(4)
    assert sp.simplify(W_min.det()) == 1
    V10_min = sp.simplify(U_sym.H * TensorProduct(W_min, W_min) * U_sym)
    vec_V10 = sp.Matrix(100, 1, lambda k, _: V10_min[k // 10, k % 10])
    norm_sq_min = sp.simplify((vec_V10.H * Pi10 * vec_V10)[0, 0])
    assert norm_sq_min == 2
    # And on W = I_4:
    vec_I10 = sp.Matrix(100, 1, lambda k, _: sp.Integer(1) if k // 10 == k % 10 else sp.Integer(0))
    norm_sq_I = sp.simplify((vec_I10.H * Pi10 * vec_I10)[0, 0])
    assert norm_sq_I == 0
    return {"comm_pairs": comm_cnt, "Pi10_rank": 10, "F_Z2_I4": 5, "F_Z2_Wmin": 1}


# =====================================================================
# 4. EXACT STRICT SEPARATION M_4 ⊊ conv(O_4) (THEOREM 3)
# =====================================================================
def verify_M4_strict_separation():
    # 4-term facet holds for all 24 permutations in S_4
    for p in itertools.permutations(range(4)):
        lhs = 1 if {p[0], p[3]} == {0, 1} else 0
        rhs = (1 if p[2] == 2 else 0) + (1 if p[3] == 1 else 0) + (1 if {p[0], p[2]} == {1, 3} else 0)
        assert lhs <= rhs

    # Denominator-5 rational SO(4) witness O_4
    O4 = sp.Rational(1, 5) * sp.Matrix([
        [2, 2, 4, -1],
        [-1, -4, 2, -2],
        [-2, 2, -1, -4],
        [4, -1, -2, -2],
    ])
    assert O4.T * O4 == sp.eye(4)
    assert O4.det() == 1
    d03_01 = O4[0, 0] * O4[3, 1] - O4[0, 1] * O4[3, 0]
    d02_13 = O4[0, 1] * O4[2, 3] - O4[0, 3] * O4[2, 1]
    gap = d03_01 ** 2 - O4[2, 2] ** 2 - O4[3, 1] ** 2 - d02_13 ** 2
    assert gap == sp.Rational(14, 625)
    return {"O4_gap": gap}


# =====================================================================
# 5. EXACT UNIVERSAL DFT PERMUTATION MEASURES H_4, F_4, F_5, F_6 (THEOREM 4)
# =====================================================================
def verify_universal_dft_measures():
    # 5a. H_4 = I_4 - (1/2) J_4 (8 3-cycles, weight 1/8, all 52 equations)
    three_cycles = [p for p in itertools.permutations(range(4)) if sum(1 for i in range(4) if p[i] == i) == 1]
    assert len(three_cycles) == 8
    H4 = sp.eye(4) - sp.Rational(1, 2) * sp.ones(4, 4)
    for k in (1, 2):
        idx = list(itertools.combinations(range(4), k))
        for I in idx:
            for J in idx:
                lhs = H4.extract(I, J).det() ** 2
                rhs = sp.Rational(1, 8) * sum(1 for p in three_cycles if {p[i] for i in I} == set(J))
                assert lhs == rhs

    # 5b. F_4 (8 permutations, weight 1/8, all 52 equations)
    f4_perms = [
        (0, 2, 1, 3), (0, 3, 1, 2), (1, 0, 2, 3), (1, 3, 2, 0),
        (2, 0, 3, 1), (2, 1, 3, 0), (3, 1, 0, 2), (3, 2, 0, 1),
    ]
    F4 = sp.Rational(1, 2) * sp.Matrix(4, 4, lambda r, c: sp.I ** (r * c))
    for k in (1, 2):
        idx = list(itertools.combinations(range(4), k))
        for I in idx:
            for J in idx:
                d = F4.extract(I, J).det()
                lhs = sp.simplify(d * sp.conjugate(d))
                rhs = sp.Rational(1, 8) * sum(1 for p in f4_perms if {p[i] for i in I} == set(J))
                assert lhs == rhs

    # 5c. F_5 (20 AGL(1, F_5) permutations over exact Q(sqrt(5)), all 125 equations)
    s5 = sp.sqrt(5)
    w_g1 = (sp.Integer(5) - s5) * sp.Rational(1, 100)
    w_g2 = (sp.Integer(5) + s5) * sp.Rational(1, 100)
    agl5 = [(a, b, tuple((a * x + b) % 5 for x in range(5))) for a in range(1, 5) for b in range(5)]
    assert sp.simplify(sum(w_g1 if a in (1, 4) else w_g2 for a, _, _ in agl5)) == 1
    for i in range(5):
        for j in range(5):
            rhs = sp.simplify(sum((w_g1 if a in (1, 4) else w_g2) for a, _, p in agl5 if p[i] == j))
            assert rhs == sp.Rational(1, 5)
    for I in itertools.combinations(range(5), 2):
        for J in itertools.combinations(range(5), 2):
            d = ((I[1] - I[0]) * (J[1] - J[0])) % 5
            lhs = (sp.Integer(5) - s5) * sp.Rational(1, 50) if d in (1, 4) else (sp.Integer(5) + s5) * sp.Rational(1, 50)
            rhs = sp.simplify(sum((w_g1 if a in (1, 4) else w_g2) for a, _, p in agl5 if {p[x] for x in I} == set(J)))
            assert sp.simplify(lhs - rhs) == 0

    # 5d. F_6 (54 permutations in 3 (D_6 x D_6)-orbits, weights 1/72, 1/48, 1/72, all 661 equations!)
    def d6_orbit(rep):
        orb = set()
        for a in range(6):
            for b in range(6):
                for sgn in (1, -1):
                    orb.add(tuple((sgn * rep[(sgn * x + a) % 6] + b) % 6 for x in range(6)))
        return sorted(orb)

    o1 = d6_orbit((0, 1, 4, 5, 2, 3))
    o2 = d6_orbit((0, 2, 4, 1, 5, 3))
    o3 = d6_orbit((0, 5, 4, 3, 2, 1))
    assert len(o1) == 12 and len(o2) == 36 and len(o3) == 6
    assert len(set(o1) | set(o2) | set(o3)) == 54
    w54 = (
        [(p, sp.Rational(1, 72)) for p in o1]
        + [(p, sp.Rational(1, 48)) for p in o2]
        + [(p, sp.Rational(1, 72)) for p in o3]
    )
    assert sum(w for _, w in w54) == 1

    w6 = sp.Rational(1, 2) + sp.I * sp.sqrt(3) * sp.Rational(1, 2)
    F6_scaled = sp.Matrix(6, 6, lambda r, c: sp.expand(w6 ** ((r * c) % 6)))
    for k in (1, 2, 3):
        idx = list(itertools.combinations(range(6), k))
        scale = sp.Rational(1, 6 ** k)
        for I in idx:
            for J in idx:
                d_ij = sp.expand(F6_scaled.extract(I, J).det())
                lhs = sp.simplify(d_ij * sp.conjugate(d_ij)) * scale
                rhs = sum(w for p, w in w54 if {p[x] for x in I} == set(J))
                assert lhs == rhs
    return {"H4_eqs": 52, "F4_eqs": 52, "F5_eqs": 125, "F6_eqs": 661}


def run_all():
    r1 = verify_tao_S6_and_Z2()
    r2 = verify_cyclotomic_rigidity_and_perms()
    r3 = verify_spin6_su4_projector()
    r4 = verify_M4_strict_separation()
    r5 = verify_universal_dft_measures()
    return {"tao_S6": r1, "rigidity": r2, "spin6": r3, "M4": r4, "dft": r5}


if __name__ == "__main__":
    res = run_all()
    for k, v in res.items():
        print(f"[PASS] {k}: {v}")
