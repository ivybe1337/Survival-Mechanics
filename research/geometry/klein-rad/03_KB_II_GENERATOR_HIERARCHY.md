# 03 — KB-II: hierarchical skew generators

## Topology versus algebra
Klein bottle is two Möbius bands glued along boundary circles: K=M1∪_{S¹}M2. Each boundary wraps twice around its core. With aligned orientations π1(K)=<r,s | r²=s²>, equivalently <a,b | bab⁻¹=a⁻¹>. Non-Abelian; index-two Abelian subgroup <a,b²>; derived subgroup <a²>; solvable (metabelian). Torus π1 is Z². The bracket of operators assigned to core loops is not a surface or a new topological manifold. It may produce a larger Lie algebra if the chosen carrier allows it. Selected holonomies may satisfy Klein relation while trainable transitions generate a richer group. A strict image of π1(K) is solvable, cannot surject onto A5 or contain A5 as subgroup. Q8 is an eight-element quotient, not a faithful representation of the full Klein group. This does not prove all nonlinear architectures using a Klein scaffold fail state tracking.

## Exact four-primitive witness
On H with basis (1,i,j,k), define L_p(q)=pq, R_p(q)=qp. For unit imaginary p, L_p and R_p are real skew-symmetric orthogonal 4×4 matrices. L and R commute with one another; [L_p,L_q]=L_{pq−qp}. Note right multiplication composition reverses quaternion order. Use four linearly independent skew primitives:

A1=L_j+R_i, A2=L_k+R_i,
B1=(L_i+L_k)/sqrt(2)+R_j,
B2=(L_i−L_k)/sqrt(2)+R_j.

Then U=[A1,A2]/2=L_i and V=[B1,B2]/2=L_j. Indeed the right terms cancel within each bracket; (i+k)×(i−k)/2=j. U²=V²=−I, UV=−VU. Higher direction H=[U,V]/2=L_k. H is independent of U,V but remains inside the original left quaternionic su(2); repeated bracketing does not yield an unbounded tower. Primitive set includes right directions; no claim that the derived trio spans all of so(4). Four primitives are independent because their right-i and right-j coefficients constrain pairwise sums and remaining left differences independent.

Selected finite holonomies R=exp(πU/2)=U and S=exp(πV/2)=V satisfy R²=S²=−I. Thus they define a Klein-compatible representation into SO(4) with image Q8. Group commutator RSR⁻¹S⁻¹=−I differs from Lie bracket [U,V]=2H. If asking for both Möbius operations to be real 2×2 skew, impossible to get noncommuting pair: all are multiples of J. Complex two-dimensional skew-Hermitian equivalent or real four-dimensional quaternionic works.

## Exact projected defect witness
Retain W=span{1,k}, T selects first and fourth coordinates, Π=TᵀT. U,V take W into W⊥=span{i,j}; TUTᵀ=TVTᵀ=0. UV=L_k, VU=−L_k and UV preserves W. Then Δ_Q(U,V)=2[[0,−1],[1,0]]. All projected two-step antisymmetric response is absent from compressed one-step operators. This is not identical to finite group commutator; compressed holonomies are noninvertible. Same witness works without Klein geometry, Δ_Q=0 for Π=I; no topological invariant. Phase/sign information needs observable relative interference or signed readout. W is not invariant under U,V, so global projected subbundle needs equivariant transport of frames/projector.

## Relaxed hierarchy for race
Use d≥4 (candidate d=8,16,32). Train four token-conditioned skew matrices A1(x),A2(x),B1(x),B2(x) via low-rank or dense skew parameterization. Set U=[A1,A2]/2, V=[B1,B2]/2, H=[U,V]/2. Each skew automatically. Normalize Frobenius norm or bound generator norm with documented epsilon and loss; normalization changes scales. Use two separate arms:

- **KB-II-strict**: fixed witness U,V as above on a four-dimensional block; apply token-dependent learned linear combinations of U,V,H or extra trainable skew operators in a separately identified carrier. Exact finite seam holonomies satisfy equality; learned token operators not restricted to Q8. Control: same fixed basis without seam.
- **KB-II-relaxed**: train primitives; use L_x=c_u(x)U+c_v(x)V+c_h(x)H (plus optional explicit independent base directions, tested separately). Orthogonal O_x=cayley(L_x) or exp(L_x). If selected seam holonomies R=exp(τU), S=exp(τV), penalize ||R²−S²||²_F/d for soft Klein relation, report residual and invertibility. A penalty alone does not establish representation, and imposing equality can collapse U,V. Add independence/anti-collapse checks; compare penalty off. Use learned token-dependent parameters and fixed global seam generators separately if claiming a single fundamental-group representation (token-specific pairs do not constitute one fixed representation).

Expressivity control: use E_ij skew plane basis in so(d), [E12,E23]=E13, [E34,E45]=E35, [E13,E35]=E15. This produces nested brackets but arbitrary exponentials do not obey Klein relation. Use this as a relaxed algebraic sanity witness rather than calling it a Klein bottle. For higher rank, calculate numerical Lie closure by iteratively appending independent brackets under a declared tolerance, compare theoretical d(d−1)/2 bound. Bracket nesting does not prove new independent state dimensions.

## Experimental discriminator
Match latent dimension, trainable parameter count and FLOPs against direct skew basis, random/fixed orthogonal recurrence, and KB-I. H-off and replace-H-with-independent-skew controls distinguish hierarchy from simply adding parameters. Use norm and spectral checks, gradient stats, commutator rank, seam residual, effective algebra dimension, phase-aware vs phase-blind readout. Compare strict vs relaxed; if strict loses and relaxed wins, do not ascribe win to exact Klein topology unless twist ablation establishes it. Do not embed group target permutation matrices or multiplication labels in trainable input features. Exact algebraic oracle permitted only as separately labeled ceiling.
