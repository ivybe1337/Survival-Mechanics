import LikelyAllowed.Support
import Mathlib.Tactic
import Mathlib.Topology.Order.MonotoneConvergence
open Filter
namespace LikelyAllowed.Process
variable {α : Type*} [Fintype α] (P : Process α) (V : List α → Bool)
theorem survival_decreases (mono : AdmMonotone V) (h : List α) :
    Antitone (fun n => P.survProb V n h) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing h with
  | zero =>
    by_cases hh : P.p h = 0
    · simp [survProb, pred, hh]
    rw [P.survProb_succ V mono, P.survProb_zero V hh]
    apply mul_le_of_le_one_right (bit_nonneg _)
    have hs : ∑ x, P.pred h [x] = 1 := by
      unfold pred
      rw [← Finset.sum_div, ← P.p_sum h,div_self hh]
    refine le_trans ?_ hs.le
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_of_le_one_right (P.pred_nonneg _ _)
    by_cases hx : P.p (h ++ [x]) = 0
    · simp [survProb,pred,hx]
    rw [P.survProb_zero V hx]
    unfold bit
    split <;> norm_num
  | succ n ih =>
    rw [P.survProb_succ V mono (n+1), P.survProb_succ V mono n h]
    apply mul_le_mul_of_nonneg_left _ (bit_nonneg _)
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih _) (P.pred_nonneg _ _)

theorem survival_limit (mono : AdmMonotone V) (h : List α) :
    Tendsto (fun n => P.survProb V n h) atTop (nhds (⨅ n, P.survProb V n h)) := by
  apply tendsto_atTop_ciInf (P.survival_decreases V mono h)
  exact ⟨0,by rintro _ ⟨n,rfl⟩; exact P.survProb_nonneg V n h⟩

theorem marginal_limit_transfer {h k : List α} (hj : P.JEquiv V h k) (hh : P.p h ≠ 0)
    (marg : ℕ → (List α → ℝ) → ℝ) (a : ℝ)
    (ht : Tendsto (fun n => marg n (P.condLaw V n h)) atTop (nhds a)) :
    Tendsto (fun n => marg n (P.condLaw V n k)) atTop (nhds a) := by
  have e : ∀ n, P.condLaw V n h = P.condLaw V n k :=
    fun n => funext fun z => P.condLaw_eq_of_jEquiv V n hj hh z
  simp_rw [e] at ht
  exact ht
end LikelyAllowed.Process
