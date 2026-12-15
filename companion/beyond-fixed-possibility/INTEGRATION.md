# Integration note: Likely and Allowed v1.2 / The Possibility Expansion v0.2

**Editorial decision:** standalone research supplement and proposed insertion, not a silent rewrite of either parent manuscript. The supplied archive contains the previous proof tree but not the complete current parent manuscripts in directly editable form; previous Project file export was denied. No repository, DOI, or arXiv submission has been changed.

## Likely and Allowed: proposed insertion after the finite-horizon recovery / reporting discussion

### Robust reporting when exact recovery is not possible

Fix a finite outcome carrier X and a target future law P_h for each history h. For a report phi(h)=z, define its ambiguity family U(z)={P_h : phi(h)=z}. The optimal worst-case TV reporting error at z is the radius R(U(z))=inf_{q in Delta(X)} sup_{p in U(z)} TV(q,p). It is zero precisely when the target law is constant on the report fiber. This complements, rather than modifies, the existing exact-recovery results: the target law here may differ from the original ordinary future law, so the original joint-state theorem applies only within its stated scope. If phi=g∘phi' then the new fiber is a subset of the old one and its optimal radius cannot increase. This statement concerns refinement of the same target family, not a change of objective or law.

When U(z) is exactly a finite union of old subprobability vectors paired with arbitrary allocations of their new-block masses, the companion supplement *Beyond Fixed Possibility* gives an exact symmetry-reduced overlap linear program and a dual optimality certificate. If that modeled family is only a superset of the realized report fiber, its radius is an upper bound. Pairwise TV distances, even a full distance matrix, do not suffice in general to determine the radius. The companion's equal-distance/unequal-radius example proves this directly. No claim of predictive necessity beyond the specified reporting task follows.

**Suggested bibliography entry:** J. M. Carter, *Beyond Fixed Possibility: Minimax Forecasting Under Multi-Regime Admissibility Drift*, research supplement 0.1 (14 December 2026). Cite as an author working manuscript until deposited.

## The Possibility Expansion: suggested insertion after the interval expansion/drift discussion

Retain the two-regime closed form from `Drift.md`, explicitly distinguish its proof receipt from the new results, then reference Sections 2–6 of the new supplement for the arbitrary finite regime theorem, dual, edge cases, counterexamples and reporting interpretation. The parent paper's old-odds assumptions are not silently changed. If integrating the full supplement rather than citing it, retain all assumptions (fixed common carrier, all allocations on the same new block, unrestricted forecasts) and re-number theorems/references. The supplement is self-contained enough to publish as a companion instead.

## Verification boundary and merge gate

- New results have text proofs and executable independent primal/dual/vertex LP comparisons; no fresh Lean kernel proof of the full generalization.
- `lean/LikelyAllowed/MultiRegime.lean` is a candidate for the endpoint/auxiliary overlap lemmas. It must not be listed as machine checked before compilation and axiom inspection.
- Overlay it on a clean copy of the supplied `Expansion-Drift.zip` tree; run `lake exe cache get`, `lake build`, then `lake env lean LikelyAllowed/MultiRegime.lean`. Add `import LikelyAllowed.MultiRegime` only after successful compilation, rerun the original project audit and explicitly `#print axioms` for the three new lemmas. Fix any errors before release. Formalize the symmetry optimization, duality, radius and counterexamples separately before claiming full Lean coverage.
- Prior archive reports `Drift.minimax` checked under Lean 4.35.0-rc3; current environment did not re-run Lean.
- Before updating Zenodo/arXiv: merge against the actual latest parent manuscript, re-run references and proof coverage, compare published metadata, check novelty/priority against the literature, review author wording. Neither source is relabeled as fully verified here.

## Remembered possibility

Maintain separate research status. The radius theorem justifies a measure of information refinement but does not establish a third independent cognitive state, generative learning, or recursive self-improvement. A new paper requires matched-budget discovery evidence and a stronger baseline.
