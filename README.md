# Refutation of the Orthogonal Squared-Minor Hull for $n \ge 6$ via Tao's $S_6$ and $\mathrm{Out}(S_6)$, Exact $\mathrm{Spin}(6) \cong \mathrm{SU}(4)$ Collapse, and Universal DFT Measures

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`)  
**Licenses:** Manuscript CC-BY-4.0 · Code & Lean 4 formalization MIT

## Summary of Main Theorems

For $U \in U(n)$, let $m_k(U)$ denote the $\binom{n}{k} \times \binom{n}{k}$ matrix of squared minor moduli $|\det U[I,J]|^2$, and consider the squared-minor polytope hierarchy
$$\mathcal{M}_n := \operatorname{conv}\{m(P_\sigma) : \sigma \in S_n\} \;\subseteq\; \operatorname{conv}(\mathcal{O}_n) \;\subseteq\; \operatorname{conv}(\mathcal{U}_n)$$
underlying the **Marcus–de Oliveira Conjecture (1973/1982)** and Dongzhe Zheng's October 2026 $n=4$ breakthrough ($\mathcal{U}_4 \subseteq \operatorname{conv}(\mathcal{O}_4)$).

1. **Theorem 1 (Unconditional Refutation of $\mathcal{U}_n \subseteq \operatorname{conv}(\mathcal{O}_n)$ for all $n \ge 6$, already at $k=2$):** Tao's isolated $6\times 6$ complex Hadamard matrix $S_6 \in U(6)$ has $45$ zero $2\times 2$ minors $Z_2(S_6)$ realizing the exact duad–syntheme incidence graph of Sylvester's outer automorphism $\Phi \in \mathrm{Out}(S_6)$. Over any formally real field $F$ (and any field with $y^2 + y + 1 \neq 0$), no orthogonal matrix $O \in O(6,F)$ can vanish on $Z_2(S_6)$ (proved unconditionally via Support Rigidity + Cyclotomic Rigidity). Hence $\min_{O \in O(6)} F_{Z_2}(O) > 0 = F_{Z_2}(S_6)$, and $S_6 \oplus I_{n-6}$ refutes $\mathcal{U}_n \subseteq \operatorname{conv}(\mathcal{O}_n)$ for all $n \ge 6$.
2. **Theorem 2 (Exact $\mathrm{Spin}(6) \cong \mathrm{SU}(4)$ Spectral Projector Identity):** Under $\Lambda^2(\mathbb{R}^6) \cong \mathfrak{su}(4)$, all $45$ pairs in $Z_2(S_6)$ map to commuting 2-qubit Pauli pairs ($\mathrm{GQ}(2,2)$), $\ker(Z_2) = \mathbf{5}_{\mathrm{std}}$, and for every $W \in \mathrm{SU}(4)$ and $O = \pi(W) \in O(6)$,
   $$F_{Z_2}(O(W)) = 5 - 2\bigl\|\Pi_{10}\operatorname{vec}(\mathrm{Sym}^2 W)\bigr\|_F^2 \le 5$$
   for an explicit rational rank-$10$ orthogonal projector $\Pi_{10}$. Over all $720$ permutations $\sigma \in S_6$, $F_{Z_2}(P_\sigma) \in \{1, 5\}$ ($360/360$ split).
3. **Theorem 3 (Strict Separation $\mathcal{M}_n \subsetneq \operatorname{conv}(\mathcal{O}_n)$ for all $n \ge 4$):** The exact 4-term facet $m_2[\{0,3\},\{0,1\}] \le m_1[2,2] + m_1[3,1] + m_2[\{0,2\},\{1,3\}]$ holds on $\mathcal{M}_4$ and is violated by a denominator-$5$ matrix $O_4 \in \mathrm{SO}(4)$ by exact margin $+14/625$.
4. **Theorem 4 (Universal Eigenvalue-Independent DFT Permutation Measures):** Explicit exact permutation convex combinations certify $m(U) \in \mathcal{M}_n$ across *all* minor orders $k = 1,\dots,n-1$ simultaneously for $H_4 = I_4 - \frac{1}{2}J_4$, $F_4$, $F_5$ (over $\mathbb{Q}(\sqrt{5})$ on $\mathrm{AGL}(1,\mathbb{F}_5)$), and $F_6$ (54 permutations in 3 orbits of the index-$2$ coupled dihedral subgroup of $D_6 \times D_6$, all $661$ equations exact over $\mathbb{Q}$).

## Repository Layout

- `lean/` — Standalone Mathlib-free **Lean 4.36.0** formalization (`21` audited theorems, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard Lean 4 core axioms only: `[]`, `[propext]`, or `[propext, Classical.choice, Quot.sound]`):
  - `lean/MarcusOliveira/SupportCert.lean` — Exhaustive kernel-checked support rigidity via $\mathrm{Out}(S_6)$ 2-generator symmetry and flat bytecode refutation tree.
  - `lean/MarcusOliveira/Basic.lean` — All main algebraic, combinatorial, cyclotomic, polytope, Pauli, and DFT theorems.
  - `lean/AuditAxioms.lean` — Automated `#print axioms` audit for all 21 theorems.
- `scripts/verify_zero_float.py` & `tests/test_marcus_oliveira.py` — AST-audited zero-float (`0` float literals, `0` `ast.Div`) SymPy verification suite (`6/6 pytest` passing), including exact rational construction of $\Pi_{10}$ on $\mathrm{Sym}^2(\mathbb{C}^4)$ and the $100\times 100$ spectral identity.
- `paper/paper.tex` — Publication-grade A4 LaTeX manuscript.

## Reproduction

```bash
# 1. Lean 4.36.0 standalone build & axiom audit (no Mathlib required)
cd lean
lake build
lake env lean AuditAxioms.lean

# 2. Zero-float AST-audited SymPy verification suite
cd ..
pytest -v tests/test_marcus_oliveira.py
```
