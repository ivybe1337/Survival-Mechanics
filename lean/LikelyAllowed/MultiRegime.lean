import LikelyAllowed.Drift

/- Candidate extension; not kernel-checked in this delivery.
   The full LP duality and optimization results are text proofs. -/
namespace MultiRegime
open PossibilityExpansion
noncomputable section
variable {S B H : Type*} [Fintype S] [Fintype B] [Nonempty B] [DecidableEq B]

/-- Lift the archived endpoint equivalence to an arbitrary family of regimes. -/
theorem all_endpoints (q : S ⊕ B → ℝ) (hq : IsLaw q)
    (a : H → S → ℝ) (e : H → ℝ) (r : ℝ)
    (ha : ∀ h, ∑ i, a h i = 1 - e h) (he : ∀ h, 0 ≤ e h) :
    (∀ h, Drift.test q (a h) (e h) r) ↔
    (∀ h (v : B → ℝ), IsLaw v →
      tv q (Sum.elim (a h) (fun j => e h * v j)) ≤ r) := by
  constructor
  · intro f h v hv
    exact (Drift.endpoint q hq (a h) (e h) r (ha h) (he h)).mp (f h) v hv
  · intro f h
    exact (Drift.endpoint q hq (a h) (e h) r (ha h) (he h)).mpr (f h)

/-- The auxiliary linear inequalities exactly express the overlap inequality. -/
theorem auxiliary_iff (q a : S → ℝ) (m e V : ℝ)
    (hq : ∀ i, 0 ≤ q i) (ha : ∀ i, 0 ≤ a i)
    (hm : 0 ≤ m) (he : 0 ≤ e) :
    (∃ (z : S → ℝ) (t : ℝ),
      (∀ i, 0 ≤ z i ∧ z i ≤ q i ∧ z i ≤ a i) ∧
      (0 ≤ t ∧ t ≤ m ∧ t ≤ e) ∧ V ≤ (∑ i, z i) + t) ↔
    V ≤ (∑ i, min (q i) (a i)) + min m e := by
  constructor
  · rintro ⟨z, t, hz, ht, hV⟩
    have hs : (∑ i, z i) ≤ ∑ i, min (q i) (a i) := by
      apply Finset.sum_le_sum
      intro i _
      exact le_min (hz i).2.1 (hz i).2.2
    exact hV.trans (add_le_add hs (le_min ht.2.1 ht.2.2))
  · intro hV
    refine ⟨fun i => min (q i) (a i), min m e, ?_, ?_, hV⟩
    · intro i
      exact ⟨le_min (hq i) (ha i), min_le_left _ _, min_le_right _ _⟩
    · exact ⟨le_min hm he, min_le_left _ _, min_le_right _ _⟩

/-- Uniform new coordinates reduce all endpoint tests to a single inequality. -/
theorem uniform_test (q : S ⊕ B → ℝ) (a : S → ℝ) (m e r : ℝ)
    (hu : ∀ j : B, q (.inr j) = m) :
    Drift.test q a e r ↔ 1-r ≤ Drift.overlap q a + min m e := by
  constructor
  · intro h
    obtain ⟨j⟩ := ‹Nonempty B›
    have hj := h j
    rwa [hu j] at hj
  · intro h j
    rw [hu j]
    exact h

end
end MultiRegime
