# RAD-P v0.1 review and canonical RAD/SSM split (9 Nov 2026)

Author's canonical distinction (Joshua Matthew Carter): RAD describes the relational dynamics of potential; SSM formally addresses which possible continuations satisfy specified survival or viability conditions. Complementary, not mathematically identical responsibilities.

Primer vocabulary (canonical, author's words): potential = substrate; P = potentiation (possibility): possible potential / potential possibility; N = negation (admissibility): admissible potential / potential admissibility; Q = emergent realization, not a primitive: realization potential / potential realization. P and N co-present, not sequential. GHOST/Genesis optional supervisors. Fourfold notation and scale tower optional.

Package checked: SHA256SUMS all OK; 20/20 tests pass (python3 -m unittest).

Findings to carry into the unified draft:
1. In RAD-P, K_Q(i,j) is a softmax of p(j)+n(j) over certified reachable edges (verified numerically to 1e-12). P and N enter Q only through their sum, so Q cannot distinguish possibility from admissibility, and p,n depend on the target mode only.
2. The RAD-P weights are diagonal multiplicative factors, so they commute: the commutator defect is zero. RAD v7 Postulate 2.4 ([P,N] != 0) and v9-v11 Q = 1/2[P,N] (BCH second-order term) are absent. Reading: RAD-P is the abelian sector of RAD; v11 is the non-abelian sector. Under BCH, simultaneous action exp(X+Y) differs from sequential exp(X)exp(Y) by 1/2[X,Y] at second order, which gives one definition of Q covering both.
3. The earlier candidate "negation is deflationary" axiom (7 Nov) is contradicted by the primer for RAD: N can restrain, regulate or release, and RAD-P's e^{n}, n in (-1,1), can raise relative weight. Deflation holds only at the SSM level (survival morph is a subset of continuations). Drop it as a RAD axiom.
4. Six dual expressions as forward/adjoint actions: well-typed; author validation still open.
Plan: unified prime draft in Markdown with LaTeX equations; withdrawn historical claims go to a separate supporting record, never the main paper; main paper carries no test results.
