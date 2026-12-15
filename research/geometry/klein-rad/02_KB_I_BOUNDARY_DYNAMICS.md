# 02 — KB-I: Möbius boundary dynamics

## A. Recursive possibility and measure
Finite X, logical possibility indicator χ_t, nonnegative unnormalized weights w_t, Z_t=Σχ_t w_t>0. μ_t(x)=χ_t(x)w_t(x)/Z_t. Support need not equal logical possibility unless all possible atoms have positive weights. Weights are scale-unidentifiable (w and cw yield same law); no physical conservation follows.

Specify an admissibility mask V_t(x)=1 if x satisfies a declared condition g(x,μ_t,h_t)≥0. Probability-dependent gates are policy, not proof of objective impossibility. Separate certified exclusion from unresolved and heuristic rejection. With enforceable selection, A_t={x∈S_t:V_t(x)=1}, S_{t+1}=R_t[A_t]; w_{t+1} must be supplied by transition law. Empty domain is explicit failure. This is causal unless future boundary conditions are imposed globally.

Exact toy cycle: w(a,b,c)=(3,1,2); gate μ≥2/3; R(a)={b,c}, R(c)={a,b}; S0={a,b}, S1={b,c}, S2=S0. Same weights and gate, different domains. No claim of unique normalization from possibility alone.

## B. RAD normalization coordinate
Candidate application (not redefinition of canonical general P/N): P=w(A), N=w(S\A), M=P+N>0, δ=(P−N)/M. Thus μ(A)=(1+δ)/2. For μ(A)>0:

- μ_A(x)=1_A(x)·2μ(x)/(1+δ)
- TV(μ,μ_A)=(1−δ)/2
- KL(μ_A||μ)=log(2/(1+δ))
- For any survivor pair odds are unchanged.

Proof: on A, μ_A≥μ and summed difference is 1−μ(A); outside A the removed mass is 1−μ(A). KL is the constant log(1/μ(A)) averaged over μ_A. With regularizer ε in δ, replace δ in these formulas by δ(1+ε/M). δ=−1 means undefined conditioned law. BAND [.20,.52] corresponds to retained mass [.60,.76] and TV [.24,.40] only under this interpretation; optimality unproved. δ does not identify the shape of μ_A or Q.

## C. Two temporal boundaries
For row-stochastic G_t, forward column α_{t+1}=G_tᵀα_t, backward β_t=G_tβ_{t+1}, terminal β_T=g≥0. For nonzero Z=α_tᵀβ_t, ρ_t=α_t⊙β_t/Z. Z is invariant. If g is terminal indicator, ρ_t is the conditional marginal. Boolean forward reachability F and backward feasibility B satisfy C=F∧B on a graph that includes all required constraints in its state. With positive edge weights, positivity of messages corresponds to reachability. β is a weighted terminal-event summary, not the full residual language κ; α is not automatically a causal state ε.

Continuous analogue: α̇=Lα, β̇=−Lᵀβ, derivative of βᵀα zero; follows from action ∫βᵀ(α̇−Lα)dt with appropriate endpoint variations. These are standard adjoint equations, not the relativistic Dirac equation. Known terminal goal ≠ unknown future fact. Online race must not use unseen future tokens.

## D. Exact twisted transport scaffold
K=R²/<a,b>, a(x,y)=(x+Lx,y), b(x,y)=(−x,y+Ly). b a b⁻¹=a⁻¹. Orientable double cover torus. For rank-two complex field Ψ=(u,v), choose a-holonomy I and b-holonomy J=[[0,1],[-1,0]]=iσ_y. Equivariance Ψ(aq)=Ψ(q), Ψ(bq)=JΨ(q). Jᵀ=−J, J²=−I, J⁴=I. This defines an internal flat local system; identify its tangent Pin structure only after checking Clifford convention and gluing. A conventional global tangent Spin structure is unavailable on nonorientable K.

Local D=−i(σ_z∂_x+σ_y∂_y). J anticommutes with σ_z and commutes with σ_y, so D descends on these equivariant sections. D²=−Δ I for smooth fields. This is a Euclidean Dirac-type operator, not a relativistic probability model. For temporal phase t mod T, Ψ(θ,t+T)=JΨ(−θ,t), after two periods −Ψ, after four Ψ. Physical elapsed time remains unwrapped. Smooth invertible flow on a circle cannot implement a reflection starting from identity; this is specified gluing or an enlarged lift, not automatic dynamics.

The sign-changing J cannot map probabilities to probabilities. Candidate amplitude readout ρ_i∝|u_i v_i|² is invariant under signed swap where the normalizer is nonzero; it is not automatically a Markov conditional marginal. Use separate positive messages for exact classical two-boundary semantics. If coupling complex amplitudes to weights, prove positivity, normalization, phase sensitivity, and consistency separately. Magnitude-only readouts cannot detect global sign. Do not present arbitrary amplitudes as calibrated likelihoods.

## E. Projected transport
Use fixed orthonormal T, Π=TᵀT. Δ_Q=T A(I−Π)B Tᵀ−T B(I−Π)A Tᵀ. For spatial/temporal connection coefficients A,B, F_xt=∂_x B−∂_t A+[A,B]. Compressed connection curvature F^W=T F Tᵀ−Δ_Q for constant T. For varying subbundle use PFP+P(∇P∧∇P)P and account for frame/gauge terms. Flat global holonomy is not local curvature; finite loop matrices are not automatically connection coefficients.

## F. Implementable race cell specification
Use unwrapped token index and a seam schedule independent of labels. Let z∈R^d (even d) and lift dimensions m<d. S=I_{d/2}⊗J; exact seam map has S²=−I. On phase wrap reflect the discrete configuration phase coordinate. Train token-dependent skew generator L(x), e.g. L=M−Mᵀ, use Cayley transform (I−L/2)⁻¹(I+L/2), or matrix exp. Define explicit projected Q feature from two chosen skew operators (not arbitrary previous/next token leakage). Candidate update z′=S^wrap O_x z, decoder from Tz plus optional Δ_Q Tz; phase convention and equivariant readout must be documented. To enforce genuine topology use quotient-equivalent coordinate frames with transported readout and generator covariance O_x(bq)=S O_x(q) S⁻¹; otherwise call it a seam-inspired recurrence, not a bundle implementation. Add positive channel for domain and conditional law only when certified constraints supplied; plain Cayley task can use full domain, separately measure gate/δ on constrained variants. Train end-to-end with current prefix labels only. Compare to identity seam, ordinary swap, generic orthogonal cell and Q-off. No strict Klein group restriction on O_x. A model receiving target group matrices is oracle/control, not learned architecture.

Open problem: produce sound domain update without using ground-truth Cayley state at inference. If no proof, retain all candidates as unresolved and report that channel unvalidated. No model is required to guess future constraints it has not been given.
