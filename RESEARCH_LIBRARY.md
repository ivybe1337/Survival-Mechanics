---
title: Possibility Mechanics Research Library
subtitle: Prediction, admissibility, and evolving possibility
author: Joshua Matthew Carter
date: 14 December 2026 — staged research revision
---

# Research library

The foundational result distinguishes predictive and residual admissibility states. The companion research studies changing admissible domains, minimax uncertainty, certified completion width, and a separate hypothesis of generative memory.

| Manuscript | Current research version | Evidence boundary |
|---|---|---|
| [Likely and Allowed](paper.html) | v1.2 candidate | Mathematical text; exact-arithmetic R9/R10; prior core Lean proof suite; migration coverage tracked separately |
| [The Possibility Expansion](papers/possibility-expansion.html) | v0.2 candidate | Text proofs and finite checks; expansion dependency chain compiled in Lean 4.36 |
| [When Expansion Changes the Old Odds](papers/expansion-drift.html) | 14 December supplement | Two-regime drift proof and numerical receipts; targeted Lean compilation and axiom audit |
| [Beyond Fixed Possibility](papers/beyond-fixed-possibility.html) | v0.2 candidate | Multi-regime text proofs, 304 numerical checks, three Lean lemmas compiled; partial formalization |
| [Intelligence Through Remembered Possibility](papers/remembered-possibility.html) | v0.1 research prototype | Transfer demonstration, not a proof of recursive intelligence |

# Reproducibility

- [Full Lean 4.36 audit](verify/release-2026-12-15/fullaudit.tsv): 859 theorem declarations including generated auxiliaries (455 stated theorems and lemmas); standard axioms only. [Build log](verify/release-2026-12-15/build.log): 6462 jobs, successful build.
- [Targeted Lean 4.36 audit](verify/release-2026-12-14/target-audit.tsv): 96 theorem declarations, including generated auxiliaries; standard axioms only.
- [Targeted build log](verify/release-2026-12-14/target-build.log): 6,381 jobs, successful build.
- [R9 mandatory-feasibility receipt](verify/release-2026-12-14/r9_mandatory_feasibility.json): 7,774 families, 15,548 certificates, 33,816 admissions, 64,387 diamonds.
- [R10 width-supermodularity receipt](verify/release-2026-12-14/r10_width_supermodularity.json): 51 posets, 31,880 weighted comparisons, 459 greedy cases.
- [Multi-regime numerical receipt](verify/release-2026-12-14/multi-regime-validation.json): 304 cases, independently encoded primal, dual and vertex optimizations.

The build-job count is not a theorem count. The audit count includes compiler-generated auxiliary declarations. The historical 4.35 archive and new 4.36 audit must not be added together. The research revisions are candidates, not claims of complete Lean coverage, peer review, or established novelty.

[Mathematical simulator and verification](index.html#verify)

## Recovered research branches

See [research recovery ledger](../RECOVERY_LEDGER.md) in the source tree. RAD-P, Klein/RAD, Witnessed Imagination, Prime Mind and the RAI recovery record are separate exploratory branches, not additional verified core theorems.
