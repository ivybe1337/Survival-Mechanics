import LikelyAllowed.MultiRegime

namespace MultiRegime
open PossibilityExpansion
noncomputable section
variable {S B H : Type*} [Fintype S] [Fintype B] [Nonempty B]

/-- Mean of the forecast's new-block coordinates. -/
def averageNew (q : S ⊕ B → ℝ) : ℝ :=
  (∑ j : B, q (.inr j))/(Fintype.card B : ℝ)

/-- Equalize only the new block; preserve the old coordinates. -/
def equalized (q : S ⊕ B → ℝ) : S ⊕ B → ℝ :=
  Sum.elim (fun i => q (.inl i)) (fun _ => averageNew q)

theorem averageNew_nonneg (q : S ⊕ B → ℝ) (hq : IsLaw q) :
    0 ≤ averageNew q := by
  unfold averageNew
  exact div_nonneg (Finset.sum_nonneg (fun j _ => hq.1 (.inr j))) (by positivity)

theorem equalized_law (q : S ⊕ B → ℝ) (hq : IsLaw q) :
    IsLaw (equalized q) := by
  have hk : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · intro x
    cases x with
    | inl i => exact hq.1 (.inl i)
    | inr j => exact averageNew_nonneg q hq
  · have hs := hq.2
    rw [Fintype.sum_sum_type] at hs ⊢
    change (∑ i : S, q (.inl i)) + ∑ j : B, averageNew q = 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have heq : (Fintype.card B : ℝ) * averageNew q = ∑ j : B, q (.inr j) := by
      unfold averageNew
      field_simp [ne_of_gt hk]
    rw [heq]
    exact hs

/-- The symmetry reduction preserves feasibility simultaneously for every regime. -/
theorem equalized_test (q : S ⊕ B → ℝ) (a : S → ℝ) (e r : ℝ)
    (ht : Drift.test q a e r) : Drift.test (equalized q) a e r := by
  obtain ⟨j, hj⟩ := exists_le_average (fun j : B => q (.inr j))
  intro b
  change 1-r ≤ Drift.overlap q a + min (averageNew q) e
  exact (ht j).trans (add_le_add_right (min_le_min_right e hj) _)

theorem equalized_all (q : S ⊕ B → ℝ) (hq : IsLaw q)
    (a : H → S → ℝ) (e : H → ℝ) (r : ℝ)
    (ht : ∀ h, Drift.test q (a h) (e h) r) :
    IsLaw (equalized q) ∧ ∀ h, Drift.test (equalized q) (a h) (e h) r :=
  ⟨equalized_law q hq, fun h => equalized_test q (a h) (e h) r (ht h)⟩

/-- Exact feasibility equivalence for the compact overlap program.
The per-regime auxiliary variables may be chosen independently. -/
theorem compact_feasible (a : H → S → ℝ) (e : H → ℝ) (r : ℝ)
    (ha : ∀ h i, 0 ≤ a h i) (he : ∀ h, 0 ≤ e h) :
    (∃ q : S ⊕ B → ℝ, IsLaw q ∧ ∀ h, Drift.test q (a h) (e h) r) ↔
    (∃ (x : S → ℝ) (m : ℝ),
      (∀ i, 0 ≤ x i) ∧ 0 ≤ m ∧
      (∑ i, x i) + (Fintype.card B : ℝ) * m = 1 ∧
      ∀ h, ∃ (z : S → ℝ) (t : ℝ),
        (∀ i, 0 ≤ z i ∧ z i ≤ x i ∧ z i ≤ a h i) ∧
        (0 ≤ t ∧ t ≤ m ∧ t ≤ e h) ∧ 1-r ≤ (∑ i, z i) + t) := by
  classical
  constructor
  · rintro ⟨q,hq,ht⟩
    let u := equalized q
    let m := averageNew q
    have hu : IsLaw u := equalized_law q hq
    have htu : ∀ h, Drift.test u (a h) (e h) r := fun h =>
      equalized_test q (a h) (e h) r (ht h)
    have hnorm := hu.2
    rw [Fintype.sum_sum_type] at hnorm
    change (∑ i : S, q (.inl i)) + ∑ j : B, m = 1 at hnorm
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hnorm
    refine ⟨fun i => q (.inl i), m, fun i => hq.1 (.inl i), averageNew_nonneg q hq, hnorm, ?_⟩
    intro h
    obtain ⟨j⟩ := (inferInstance : Nonempty B)
    have hh := htu h j
    change 1-r ≤ (∑ i : S, min (q (.inl i)) (a h i)) + min m (e h) at hh
    exact (auxiliary_iff (fun i : S => q (.inl i)) (a h) m (e h) (1-r)
      (fun i => hq.1 (.inl i)) (ha h) (averageNew_nonneg q hq) (he h)).mpr hh
  · rintro ⟨x,m,hx,hm,hn,ht⟩
    let q : S ⊕ B → ℝ := Sum.elim x (fun _ => m)
    refine ⟨q, ?_, ?_⟩
    · constructor
      · intro y
        cases y with
        | inl i => exact hx i
        | inr j => exact hm
      · rw [Fintype.sum_sum_type]
        change (∑ i : S, x i) + ∑ j : B, m = 1
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hn
    · intro h j
      change 1-r ≤ (∑ i : S, min (x i) (a h i)) + min m (e h)
      exact (auxiliary_iff x (a h) m (e h) (1-r) hx (ha h) hm (he h)).mp (ht h)

/-- Every feasible tolerance remains feasible when the target family is refined. -/
theorem refinement_feasible {X : Type*} [Fintype X] (U W : Set (X → ℝ))
    (hWU : W ⊆ U) (r : ℝ)
    (h : ∃ q : X → ℝ, IsLaw q ∧ ∀ p ∈ U, tv q p ≤ r) :
    ∃ q : X → ℝ, IsLaw q ∧ ∀ p ∈ W, tv q p ≤ r := by
  obtain ⟨q,hq,ht⟩ := h
  exact ⟨q,hq,fun p hp => ht p (hWU hp)⟩

end
end MultiRegime
