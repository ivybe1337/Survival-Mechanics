/-
Copyright (c) 2026 Joshua Matthew Carter. Released under the PolyForm Noncommercial License 1.0.0.
-/
import LikelyAllowed.Exactness

/-! Proposition 5.12, report equivalence: the killed series of a history carries
    exactly the information in its finite survival reports. -/
namespace LikelyAllowed
universe u
variable {α : Type u} [Fintype α]
namespace Process
variable (P : Process α) (V : List α → Bool)

noncomputable def killedSeries (h z : List α) : ℝ :=
  P.pred h z * bit (V (h ++ z))

theorem killedSeries_nonneg (h z : List α) : 0 ≤ P.killedSeries V h z :=
  mul_nonneg (P.pred_nonneg h z) (bit_nonneg _)

theorem killedSeries_le_survProb (h z : List α) :
    P.killedSeries V h z ≤ P.survProb V z.length h := by
  exact Finset.single_le_sum (f := fun y => P.killedSeries V h y)
    (fun y _ => P.killedSeries_nonneg V h y) (mem_words.mpr rfl)

theorem killedSeries_eq_surv_mul_cond (h z : List α) :
    P.killedSeries V h z =
      P.survProb V z.length h * P.condLaw V z.length h z := by
  by_cases hs : P.survProb V z.length h = 0
  · have hk := P.killedSeries_le_survProb V h z
    rw [hs] at hk
    have hz := le_antisymm hk (P.killedSeries_nonneg V h z)
    simp [hs, hz]
  · change P.killedSeries V h z =
      P.survProb V z.length h *
        (P.killedSeries V h z / P.survProb V z.length h)
    rw [mul_comm (P.survProb V z.length h)]
    exact (div_mul_cancel₀ _ hs).symm

/-- The killed series is exactly the information in the finite survival reports.
    The zero-mass conditional is represented by zero in Lean; the paper calls it undefined. -/
theorem killedSeries_eq_iff_reports {h h' : List α} :
    (∀ z, P.killedSeries V h z = P.killedSeries V h' z) ↔
    ((∀ n, P.survProb V n h = P.survProb V n h') ∧
      ∀ n, ∀ z ∈ words α n, P.condLaw V n h z = P.condLaw V n h' z) := by
  constructor
  · intro hk
    have hs : ∀ n, P.survProb V n h = P.survProb V n h' := by
      intro n
      unfold survProb
      exact Finset.sum_congr rfl (fun z _ => hk z)
    refine ⟨hs, ?_⟩
    intro n z _
    change P.killedSeries V h z / P.survProb V n h =
      P.killedSeries V h' z / P.survProb V n h'
    rw [hk z, hs n]
  · rintro ⟨hs, hq⟩ z
    rw [P.killedSeries_eq_surv_mul_cond V h z,
      P.killedSeries_eq_surv_mul_cond V h' z,
      hs z.length, hq z.length z (mem_words.mpr rfl)]

end Process
end LikelyAllowed
