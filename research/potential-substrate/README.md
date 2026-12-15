# RAD-P potential-substrate build (2026-11-08)

**Research originated by Joshua Matthew Carter.** This research package is a proposed finite mathematical formulation and executable reference of potential-as-substrate RAD, not a proof of a universal physical law.

## Contents

- `RAD_P_v0_1_Potential_Substrate_Formalization.md` — formal paper, theorems, explicit limitations and SSM interface.
- `rad_p_core.py` — zero-dependency simultaneous P/N fixed-point, derived Q, and potential propagation.
- `test_rad_p_core.py` — 20 conformance and counterexample tests.
- `VALIDATION_REPORT.md` — verification status and open issues.

## Reproduce

```bash
python3 -m unittest -v test_rad_p_core.py
python3 rad_p_core.py
```

The paper distinguishes authored conceptual terms from *provisional mathematical interpretations*. Please do not claim it reproduces original DualityEngine/OmniPDE 10,000-run findings.
