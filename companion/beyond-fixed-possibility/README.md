# Beyond Fixed Possibility — research supplement 0.1

- `main.pdf`: eight-page research manuscript, ready for author review (not claimed final publication).
- `main.tex`: complete standalone LaTeX source; `pdflatex main.tex` twice.
- `verify.py`, `validation.json`: independent SciPy/HiGHS compact primal, dual and absolute-deviation vertex reference. Run `python verify.py` with NumPy and SciPy. The 304-case suite, including 38 comparisons with the existing two-regime formula, is deterministic. Two explicit pairwise-distance witnesses are also checked.
- `INTEGRATION.md`: proposed text for Likely and Allowed and placement for Possibility Expansion; does not overwrite source manuscripts.
- `lean/LikelyAllowed/MultiRegime.lean`: uncompiled candidate lemmas dependent on the exact supplied Expansion-Drift tree; see integration note. No claim of kernel verification or coverage of duality, geometry, or representation theorem.

The old two-regime theorem is attributed to the supplied Drift.md and Drift.lean; not rederived or independently kernel-checked here. The new mathematical claims are scoped finite-dimensional text proofs. General Chebyshev-center and LP theory is established prior art; novelty is not certified. This is not evidence for recursive cognition.
