import LikelyAllowed.PossibilityExpansion
namespace ExpansionRegret
open PossibilityExpansion
variable {B A : Type*} [Fintype B] [DecidableEq B]

/-- A budget holds for every allocation and mass exactly when all vertices pass.
D and g are challenger advantages on old and new outcomes. -/
theorem vertex_test (D : A → ℝ) (g : A → B → ℝ) (l u t : ℝ)
    (hu : l ≤ u) :
    (∀ b e, l ≤ e → e ≤ u → ∀ v : B → ℝ, IsLaw v →
       (1-e)*D b + e*expect v (g b) ≤ t) ↔
    ∀ b x, (1-l)*D b + l*g b x ≤ t ∧ (1-u)*D b + u*g b x ≤ t := by
  constructor
  · intro h b x
    have a := h b l le_rfl hu _ (point_law x)
    have c := h b u hu le_rfl _ (point_law x)
    rw [expect_point] at a c
    exact ⟨a,c⟩
  intro h b e he eu v hv
  have point : ∀ x, (1-e)*D b + e*g b x ≤ t := by
    intro x
    rcases le_total (g b x) (D b) with lt|lt
    · nlinarith [(h b x).1,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr lt)]
    · nlinarith [(h b x).2,mul_nonneg (sub_nonneg.mpr eu) (sub_nonneg.mpr lt)]
  have bound : (∑ x, v x * ((1-e)*D b + e*g b x)) ≤ ∑ x, v x * t :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (point x) (hv.1 x)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hv.2,one_mul] at bound
  unfold expect
  rw [Finset.mul_sum]
  simpa only [mul_left_comm e] using bound

theorem common_selector {H S : Type*} (J : H → S) (U : H → A → ℝ) :
    (∃ f : S → A, ∀ h b, U h b ≤ U h (f (J h))) ↔
      ∀ s, ∃ a, ∀ h, J h = s → ∀ b, U h b ≤ U h a := by
  constructor
  · rintro ⟨f,hf⟩ s
    exact ⟨f s, fun h eq b => eq ▸ hf h b⟩
  intro h
  choose f hf using h
  exact ⟨f,fun x => hf _ x rfl⟩
end ExpansionRegret
