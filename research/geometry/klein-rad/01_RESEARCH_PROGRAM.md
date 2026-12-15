# 01 — Research program: boundary-conditioned informational transport

## Thesis and scope
Investigate whether an explicit separation of feasible domains, weighted measures and intervention-dependent continuation, together with nonorientable transport and projection-aware commutators, improves learning or reasoning under fixed resources. Do not conflate this with a new physical law. Keep three separable contributions: (i) informational sufficiency and minimality, (ii) geometry/algebra, (iii) empirical architecture.

The original paper establishes joint predictive/residual reporting under specified assumptions. The extension asks when forecasting is necessary, how discovering or enforcing a constraint changes future possibilities, and whether a structured state representation can preserve useful information under compression.

## Core formal problem
Let history h, finite carrier X, process transition R, declared constraints C, possible set S(h), probability law μ(h), and rule V(hz). Define objective G and certified feasibility separately from belief. With sound known possibility set S, a property G is determined without probability iff G is constant on S (assuming all S are compatible with available information). If compatible laws form M, an action common to all argmax_a E_μ U(a,F), μ∈M, is robustly optimal under that criterion without identifying μ. Empty intersection does not imply full distribution necessary. These facts are elementary; use them as scaffolding, not claimed novelty.

### Candidate novel theorem T1: minimal controlled boundary-relative state
Let finite action-observation histories h have admissible policy/test futures. Define predictive equivalence by equality of conditional distributions for all allowed future experiments; define residual equivalence by equality of declared admissible action-observation words (including counterfactual histories where meaningful). Propose a joint quotient J=(ε,κ). Specify controlled semantics, interventions, supported histories, and whether admissibility is existential, robust or almost-sure. Prove right congruence and minimal sufficiency for explicitly chosen output family, or exhibit counterexamples. Determine when one coordinate is redundant. Compare controlled PSRs, automata products and bisimulation. Novelty requires more than product-state minimality: seek sharp size/information bounds for objective-restricted test families or boundary-dependent updates.

### Candidate T2: reflexive certification
Use query instruments K_q(s,dy,ds′) for observations plus state transitions. Distinguish conditioning from intervention: an observed fact need not change physical dynamics; an instrument can. A sound certification may become invalid at the post-query state. Define stable certification and prove necessary/sufficient conditions for preservation on successful outputs. Investigate endogenous terminal rule g(ρ) and fixed point of normalized two-boundary inference. Establish existence via continuity/compact convex domains if applicable, uniqueness via contraction if available, counterexamples for discontinuous thresholds. Empty normalization must remain explicit failure. Prior art includes performative prediction and measurement instruments; novelty is not self-reference alone.

### Candidate T3: Q-defect as missing observable transport
For orthonormal rows T and Π=TᵀT, Δ_Q(A,B)=T A(I−Π)B Tᵀ−T B(I−Π)A Tᵀ. Exact compression identity T[A,B]Tᵀ=[TATᵀ,TBTᵀ]+Δ_Q. For skew A,B, Δ_Q is skew. With codimension q, rank ≤ min(m,2q), factor through excluded coordinates. This identifies missing leading commutator response, not all hidden dynamics. Seek sharp resource lower/upper bounds for recovering order-sensitive outputs from Δ_Q features and a theorem stating when a Q-augmented representation is sufficient. Counterexample: higher-order terms or symmetric products can contain hidden information even if Δ_Q=0. Never equate it to the complete Mori–Zwanzig memory kernel.

### Candidate T4: constrained monodromy as useful inductive bias
A torus/Klein bottle distinction is a global gluing rule. Prove equivariance of dynamics and readout under seam transformations. Compare geometry-matched models on explicitly twisted tasks and general state tracking. Aim for a theorem about representation size, invariants or generalization conditional on a task symmetry. A pure Q8 realization is insufficient for general A5. Novelty requires a benefit not reducible to generic orthogonal recurrence, added capacity, known bundle holonomy or positional tagging.

## Attack sequence / kill criteria
1. Formal: reproduce exact identities; find counterexamples to universal claims (same constraints => same predicate; full-support finite law determines its support; no new probability from support alone; no backwards physical signal). Failure of seam equivariance or positivity blocks geometry claim.
2. Prior art: compare controlled PSR, computational mechanics, Myhill–Nerode, forward–backward/Doob, Schrödinger bridge, performative prediction, viability, Pin/Dirac, projected connections, Lie-algebra recurrent networks and state tracking. Map claim → closest theorem → actual difference. Do not use lack of search hits as novelty evidence.
3. Empirical: fixed train/test split, matched parameters/state/compute; Q-free, twist-free, commutator-free, generic SO(d), and exact finite-state controls. If improvement disappears when matched, reject proposed causal mechanism. A synthetic topology-matched win alone is insufficient for general intelligence claims.

## Research roadmap and milestones
- M0: freeze definitions, recover original paper version and Cayley Race commit, reproduce baselines.
- M1: prove T1/T2 candidate statements or publish explicit counterexamples; write precise theorem dependencies and Lean targets.
- M2: verify KB-I/II operators, holonomy, rank, norm, closure, seam equivariance, phase observability. Separate strict witness from learned relaxation.
- M3: preregister race, run smoke then multi-seed sweeps, record all failures. Evaluate exact tracking, OOD lengths and interventions.
- M4: strongest surviving claim gets paper. If no empirical win, report negative results and algebraic limits rather than retrofitting a narrative.

Deliverables: versioned spec, proofs and counterexamples, reproducible source, notebook, environment lock, raw results, benchmark provenance, ablation table, manuscript rewrite diff, claim ledger. No physics claim without independent physical model and experiment.
