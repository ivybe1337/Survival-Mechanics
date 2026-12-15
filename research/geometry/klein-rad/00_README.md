# Klein–Möbius informational dynamics
## Research handoff • 2026-12-09 • draft v0.1

**Owner:** Joshua Carter (Vybe). **Status:** research proposal and exact algebraic witnesses, not a validated architecture or a novelty claim. Working names KB-I and KB-II are provisional. This package is intentionally separate from the existing Survival Mechanics manuscript.

### Read in this order
1. `01_RESEARCH_PROGRAM.md` — precise research claims, novelty targets, known precedents, attack criteria.
2. `02_KB_I_BOUNDARY_DYNAMICS.md` — recursive possibility/probability/admissibility, RAD normalization, twisted two-boundary transport and Q-defect.
3. `03_KB_II_GENERATOR_HIERARCHY.md` — four skew generators, two derived generators, third bracket, exact Klein-compatible witness and relaxed generalization.
4. `04_LIKELY_AND_ALLOWED_REVIEW.md` — adversarial review and manuscript rewrite requirements, including a concrete recurrence bug.
5. `05_CAYLEY_RACE_PROTOCOL.md` — experiment preregistration, implementation specification, leakage and fairness checks, Kaggle gate.
6. `06_AGENT_HANDOFF.md` — copy-ready task directive and deliverables.
7. `07_PRIOR_ART.md` — verified starting references and novelty search plan.
8. `verify_witnesses.py` and `witness_results.json` — reproducible algebra/conditioning checks (NumPy, Python 3).

### Non-negotiable boundaries
- Possibility and admissibility are equivalent under identical constraints and semantics. Their roles can differ with boundary conditions, time, policy and information.
- ε and κ are informational coordinates, not autonomous agents. The prime model reasons; coordinates provide information.
- Keep the actual Q-defect, ordinary Lie bracket and finite group commutator distinct.
- No access to an unknown actual future. “Acausal” denotes two-boundary inference only unless separately proved otherwise.
- A Klein-bottle relation on selected holonomies is not a restriction on every trainable transition. Strict Klein-only dynamics cannot faithfully represent A5; the full architecture needs a richer carrier.
- No invented scores, no leakage, no alteration of existing paper or canonical race files without explicit review. No Kaggle upload or training has been performed for this package.

Run `python verify_witnesses.py` from this directory. The included result file is a local exact-construction numerical check, not a learning benchmark. The canonical Cayley Race source/protocol was not recovered in this turn; integration is a required next step.
