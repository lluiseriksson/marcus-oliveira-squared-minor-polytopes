"""
Exploratory floating-point computational probes for Section 6 of:
  "The Squared-Minor Polytope Hierarchy for the Marcus-de Oliveira Conjecture"

NOTE: Unlike scripts/verify_zero_float.py (which is strictly AST-audited zero-float
and certifies the main theorems algebraically), this standalone script reproduces the
floating-point numerical observations reported in Section 6 (MOC sanity check on Tao's
S_6, F_7 HiGHS linear program, and Riemannian/Hessian exploration of Conjecture 6.2).
"""

import itertools
import numpy as np
from scipy.optimize import linprog


E_S6 = np.array([
    [0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 2, 2],
    [0, 1, 0, 2, 2, 1],
    [0, 1, 2, 0, 1, 2],
    [0, 2, 2, 1, 0, 1],
    [0, 2, 1, 2, 1, 0],
])


def convex_hull_escape_lp(target: complex, zs: np.ndarray) -> float:
    """Compute min_{lam in Delta} ||sum lam_i z_i - target||_1 via HiGHS LP (handles collinear points)."""
    n = len(zs)
    # Variables: [lam_0..lam_{n-1}, e_re+, e_re-, e_im+, e_im-]
    c = np.zeros(n + 4)
    c[n:] = 1.0
    A_eq = np.zeros((3, n + 4))
    A_eq[0, :n] = 1.0
    A_eq[1, :n] = zs.real
    A_eq[1, n] = 1.0
    A_eq[1, n + 1] = -1.0
    A_eq[2, :n] = zs.imag
    A_eq[2, n + 2] = 1.0
    A_eq[2, n + 3] = -1.0
    b_eq = np.array([1.0, target.real, target.imag])
    res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
    return float(res.fun) if res.success else float("inf")


def probe_moc_on_tao_S6(n_trials: int = 150, seed: int = 42) -> float:
    """Check det(diag(a) + S_6 diag(b) S_6^*) in conv{z_sigma} across random spectra."""
    rng = np.random.default_rng(seed)
    omega = np.exp(2j * np.pi / 3.0)
    S6 = (omega ** E_S6) / np.sqrt(6.0)
    perms = list(itertools.permutations(range(6)))
    max_escape = 0.0
    for t in range(n_trials):
        if t < 50:
            a = rng.normal(size=6) + 1j * rng.normal(size=6)
            b = rng.normal(size=6) + 1j * rng.normal(size=6)
        elif t < 100:
            a = np.exp(1j * rng.uniform(0, 2 * np.pi, size=6))
            b = np.exp(1j * rng.uniform(0, 2 * np.pi, size=6))
        else:
            a = omega ** rng.integers(0, 3, size=6) + 0.05 * (rng.normal(size=6) + 1j * rng.normal(size=6))
            b = omega ** rng.integers(0, 3, size=6) + 0.05 * (rng.normal(size=6) + 1j * rng.normal(size=6))
        target = np.linalg.det(np.diag(a) + S6 @ np.diag(b) @ S6.conj().T)
        zs = np.array([np.prod(a + b[list(p)]) for p in perms])
        d = convex_hull_escape_lp(target, zs)
        max_escape = max(max_escape, d)
    return max_escape


def probe_F_Z2_hessian_at_Wmin():
    """Verify F_{Z2}(pi(W_min)) = 1 and Hessian signature (0^(10), +32^(5)) on unnormalized Pauli basis of su(4)."""
    def q_vec(W):
        A, B, C, D = W[:2, :2], W[:2, 2:], W[2:, :2], W[2:, 2:]
        def q0123(M):
            return [
                (M[0, 0] * M[0, 2] + M[1, 0] * M[1, 2] + M[2, 1] * M[2, 3] + M[3, 1] * M[3, 3]) / np.sqrt(2.0),
                (M[0, 0] * M[0, 3] - M[1, 0] * M[1, 3] - M[2, 1] * M[2, 2] + M[3, 1] * M[3, 2]) / np.sqrt(2.0),
                (M[0, 1] * M[0, 2] - M[1, 1] * M[1, 2] - M[2, 0] * M[2, 3] + M[3, 0] * M[3, 3]) / np.sqrt(2.0),
                (M[0, 1] * M[0, 3] + M[1, 1] * M[1, 3] + M[2, 0] * M[2, 2] + M[3, 0] * M[3, 2]) / np.sqrt(2.0),
            ]
        q4 = ((A[0, 0] * A[1, 1] + A[0, 1] * A[1, 0]) - (D[0, 0] * D[1, 1] + D[0, 1] * D[1, 0])) / np.sqrt(2.0)
        q5 = ((B[0, 0] * B[1, 1] + B[0, 1] * B[1, 0]) - (C[0, 0] * C[1, 1] + C[0, 1] * C[1, 0])) / np.sqrt(2.0)
        return np.array(q0123(W) + [q4, q5] + q0123(W.T))

    ep = np.exp(1j * np.pi / 4.0)
    em = np.exp(-1j * np.pi / 4.0)
    Wmin = np.diag([ep, ep, em, em])
    paulis = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]])]
    basis = [np.kron(paulis[a], paulis[b]) for a in range(4) for b in range(4) if not (a == 0 and b == 0)]

    def f(X):
        w, v = np.linalg.eigh(X)
        U = v @ np.diag(np.exp(1j * w)) @ v.conj().T
        return 5.0 - 2.0 * float(np.sum(np.abs(q_vec(Wmin @ U)) ** 2))

    eps = 1e-5
    H = np.zeros((15, 15))
    for i in range(15):
        for j in range(i, 15):
            val = (f(eps * (basis[i] + basis[j])) - f(eps * (basis[i] - basis[j]))
                   - f(eps * (-basis[i] + basis[j])) + f(eps * (-basis[i] - basis[j]))) / (4.0 * eps * eps)
            H[i, j] = H[j, i] = val
    return f(np.zeros((4, 4))), np.linalg.eigvalsh(H)


def probe_F7_lp():
    """Floating-point HiGHS LP check for m(F_7) in M_7 across k = 1, 2, 3 (1,715 equations)."""
    n = 7
    w7 = np.exp(2j * np.pi / n)
    F7 = (w7 ** np.outer(np.arange(n), np.arange(n))) / np.sqrt(n)
    perms = list(itertools.permutations(range(n)))
    eq_rows = []
    rhs = []
    for k in (1, 2, 3):
        idx = list(itertools.combinations(range(n), k))
        for I in idx:
            for J in idx:
                target = abs(np.linalg.det(F7[np.ix_(I, J)])) ** 2
                rhs.append(target)
                Jset = set(J)
                eq_rows.append([1.0 if {p[x] for x in I} == Jset else 0.0 for p in perms])
    A_eq = np.array(eq_rows)
    b_eq = np.array(rhs)
    res = linprog(np.zeros(len(perms)), A_eq=A_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs")
    max_resid = float(np.max(np.abs(A_eq @ res.x - b_eq))) if res.success else float("inf")
    supp = int(np.sum(res.x > 1e-12)) if res.success else -1
    return res.success, max_resid, supp


if __name__ == "__main__":
    esc = probe_moc_on_tao_S6()
    print(f"MOC sanity check on Tao's S_6 (150 trials): max_escape = {esc:.3e}")
    f0, eigs = probe_F_Z2_hessian_at_Wmin()
    print(f"F_Z2(pi(W_min)) = {f0:.10f}; Hessian eigenvalues (rounded): {np.round(eigs, 3)}")
    ok, resid, supp = probe_F7_lp()
    print(f"F_7 HiGHS LP (1,715 eqs): success={ok}, max_resid={resid:.3e}, support={supp}")
