# RAD-P → Canonical Survival State Mechanics: Integration Contract

**Research originator:** Joshua Matthew Carter. **Version:** 0.1, 2026-11-08. **Status:** Proposed stable interface only; does not redefine canonical SSM.

## Why the contract is narrow

RAD's working vocabulary is *potential, possibility, admissibility, realization*. SSM's hard semantic notion of admissibility is **not** identical to the RAD model's learned N influence or its safe-execution mask. No threshold on a smooth N score, Q probability, model reward, or potential weight may certify SSM truth.

## Typed data model

- `PotentialModeID`: opaque context-versioned reference to a potential carrier element. Must not pretend to represent a universal physical particle.
- `HistoryID`, `PolicyID`, `ContinuationID`: canonical identifiers whose alignment is declared; do not compare κ morphs that use different continuation universes.
- `SemanticEpochID`: exact ruleset and relevant policy-domain version. Mismatches invalidate equality comparisons unless a formal translation exists.
- `SSMQuery(h, pi, omega, epoch)`: asks whether one **complete** continuation is admissible under the declared rules.
- `SSMAnswer`: enum `A`, `X`, or `U` plus scope and receipt. `A` and `X` require accepted independent proof; `U` means no established answer. The underlying semantic predicate still has truth values 0 or 1; `U` reports *epistemic uncertainty*.
- `SurvivalMorph(h, pi, epoch)`: set of aligned admissible continuations, exact if the required domain is exhaustively certified; otherwise partial with an explicit completeness flag.
- `KappaState`: equivalence class under **equal full policy-indexed survival morphs**. Never manufacture an exact κ state from a partial set unless an independent completeness argument exists.
- `CertifiedAction(h, a, epoch, assumptions, receipt)`: an **independent robust controlled-invariance** claim for execution, not synonymous with SSM-admissible existence of one continuation.
- `RADPotentialState(phi, carrier, epoch)`: context-specific potential measure.
- `RADInfluenceState(p, n, model_version)`: co-present fixed-point result with solver tolerance, coupling parameters and derivative evidence.
- `RADRealization(Q, plant_model, model_version)`: derived attempt transition kernel, with an explicit model-versus-real-plant distinction.

## Required operations

1. `query_survival(h, pi, omega, epoch)` → `A|X|U` with verifiable provenance.
2. `enumerate_morph(h, pi, domain, epoch)` → partial or complete object with explicit completeness status.
3. `compare_kappa(h1,h2,aligned_domain,epoch)` → `EQUAL|DISTINCT|UNRESOLVED`; `EQUAL` only if the full required morph can be proved equal. The deterministic quotient additionally requires right-congruence.
4. `certify_executable_action(state,action,plant,disturbances,epoch)` → certified robust-safe action or U. An existential SSM success trace is insufficient.
5. `rad_update(potential,certified_action_set,model,epoch)` → new potential plus derived Q or `NO_CERTIFIED_SUCCESSOR`.
6. `invalidate_semantics(changed_dependency,new_epoch)` → affected proof receipts, cached κ classes, and compressed state IDs must be invalidated or revalidated.

## No-silent-conversion invariants

- `U` never becomes `A` because Q assigns it high probability or its N score is high.
- `p(omega)=0` is not a proof that `omega` is structurally impossible or inadmissible.
- A robust-safe one-step action and an SSM-complete admissible future are not interchangeable claims.
- A hard truth change needs updated semantics and proof, not N's automatic release/withdrawal.
- A state quotient preserving κ alone need not preserve P/N influences, Q or other control-relevant information.
- A hash provides integrity, not theorem validation. All receipts must declare the verification method, premise set and scope.
- Failure of the safety oracle is a **reported limitation**. The RAD implementation cannot silently execute an unresolved continuation under a guaranteed-safe label.

## Recommended staged build

**Stage 1 — Canonical SSM.** Freeze exact formal definitions and admissibility policy indexing. Validate A/X/U reporting and κ/right-congruence fixtures independent of RAD-P.

**Stage 2 — Verified adapter.** Bind real certificate receipts to the certified-support mask in RAD-P. Test support exhaustion, stale scopes, semantic revisions, absent safe actions, model misspecification and disturbances.

**Stage 3 — Joint benchmark.** Measure correctness, safety, CPU/time overhead, and closed-loop state compression versus simpler controllers and κ-only baselines. A correct integration is a milestone; a novel benefit requires separate evidence.

No SSM canonical implementation is being claimed or commissioned in this package. This is the interface to build against when it is commissioned.
