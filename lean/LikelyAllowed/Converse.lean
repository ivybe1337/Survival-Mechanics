import LikelyAllowed.DecemberExtensions
import LikelyAllowed.IntervalExpansion
namespace LikelyAllowed
variable {α : Type*}
namespace Process
variable [Fintype α] (P : Process α) (V : List α → Bool)

theorem killed_margin_residual [Finite (Quotient (resSetoid V))]
    (h k : List α) (L : ℕ) (b δ : ℝ)
    (hL : Nat.card (Quotient (resSetoid V)) - 2 ≤ L)
    (hb : δ < b)
    (hp : ∀ z : List α, z.length ≤ L → b ≤ P.pred h z ∧ b ≤ P.pred k z)
    (hd : ∀ n ≤ L, ∑ z ∈ words α n,
      |P.killedSeries V h z - P.killedSeries V k z| ≤ δ) :
    ResEquiv V h k := by
  have t : LenTest V L h k := P.killed_margin_horizon V h k L b δ hb hp hd
  by_cases hk : 2 ≤ Nat.card (Quotient (resSetoid V))
  · exact (resEquiv_iff_lenTest hk h k).mpr (t.anti hL)
  · have : Subsingleton (Quotient (resSetoid V)) :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact Quotient.exact (Subsingleton.elim (Quotient.mk (resSetoid V) h) (Quotient.mk _ k))

/-- Weighted error over all mask disagreements. No positivity floor. -/
theorem weighted_disagreement (h k : List α) (Z : Finset (List α)) :
    (∑ z ∈ Z, if V (h ++ z) = V (k ++ z) then 0 else min (P.pred h z) (P.pred k z)) ≤
      ∑ z ∈ Z, |P.killedSeries V h z - P.killedSeries V k z| := by
  apply Finset.sum_le_sum
  intro z _
  split
  · exact abs_nonneg _
  · rename_i ne
    cases a : V (h ++ z) <;> cases b : V (k ++ z) <;>
      simp [a,b,killedSeries,bit,abs_of_nonneg (P.pred_nonneg h z),
        abs_of_nonneg (P.pred_nonneg k z)] at ne ⊢
    all_goals first | exact min_le_left _ _ | exact min_le_right _ _

theorem null_killed (h : List α) (hh : P.p h = 0) (z : List α) :
    P.killedSeries V h z = 0 := by simp [killedSeries, pred, hh]

theorem zero_branch (mono : AdmMonotone V) (h : List α) (e : α)
    (he : P.pred h [e] > 0) (hz : P.killedSeries V h [e] = 0) (z : List α) :
    P.killedSeries V (h ++ [e]) z = 0 := by
  apply P.killed_dead_update V mono
  cases hv : V (h ++ [e])
  · rfl
  · simp [killedSeries, bit, hv] at hz
    exact False.elim (he.ne' hz)
end Process

theorem finite_domain_repeat [Fintype α]
    (s : Fin (2 ^ Fintype.card α) → Finset α) (hs : ∀ i, (s i).Nonempty) :
    ∃ i j, i ≠ j ∧ s i = s j := by
  by_contra! h
  have inj : Function.Injective s := by
    intro i j e
    by_contra ne
    exact h i j ne e
  have eq : Fintype.card (Fin (2 ^ Fintype.card α)) = Fintype.card (Finset α) := by simp
  have sur := (Fintype.bijective_iff_injective_and_card s).mpr ⟨inj,eq⟩
  obtain ⟨i,hi⟩ := sur.2 ∅
  have := hs i
  simp [hi] at this

theorem deterministic_repeat {X : Type*} (f : X → X) (s : ℕ → X)
    (step : ∀ n, s (n+1) = f (s n)) (i j : ℕ) (h : s i = s j) :
    ∀ n, s (i+n) = s (j+n) := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => rw [← Nat.add_assoc, ← Nat.add_assoc, step, step, ih]

end LikelyAllowed
