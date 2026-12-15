import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-! The concrete stationary separating witness in Theorem 4.5.
The generic almost-everywhere assertion additionally needs the real polynomial
zero-set theorem on stochastic parameter coordinates; not asserted here. -/
namespace LikelyAllowed.HMMWitness
noncomputable section

def update (b : Bool) (x : ℝ) : ℝ :=
  if b then 1 / (6 - 2*x) else (1 + 2*x)/(2 + 2*x)

theorem update_a_range (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1/2 ≤ update false x ∧ update false x ≤ 3/4 := by
  have hden : 0 < 2+2*x := by linarith
  simp only [update, Bool.false_eq_true, ↓reduceIte]
  constructor
  · apply (le_div_iff₀ hden).2
    linarith
  · apply (div_le_iff₀ hden).2
    linarith

theorem update_b_range (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1/6 ≤ update true x ∧ update true x ≤ 1/4 := by
  have hden : 0 < 6-2*x := by linarith
  simp only [update, ↓reduceIte]
  constructor
  · apply (le_div_iff₀ hden).2
    linarith
  · apply (div_le_iff₀ hden).2
    linarith

theorem update_range (b : Bool) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ update b x ∧ update b x ≤ 1 := by
  cases b
  · obtain ⟨h,h'⟩ := update_a_range x h0 h1
    constructor <;> linarith
  · obtain ⟨h,h'⟩ := update_b_range x h0 h1
    constructor <;> linarith

theorem update_inj (b : Bool) (x y : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (he : update b x = update b y) : x = y := by
  cases b
  · have hx' : 2+2*x ≠ 0 := by linarith [hx.1]
    have hy' : 2+2*y ≠ 0 := by linarith [hy.1]
    simp only [update, Bool.false_eq_true, ↓reduceIte] at he
    have hh := (div_eq_div_iff hx' hy').mp he
    nlinarith
  · have hx' : 6-2*x ≠ 0 := by linarith [hx.2]
    have hy' : 6-2*y ≠ 0 := by linarith [hy.2]
    simp only [update, ↓reduceIte] at he
    have hh := (div_eq_div_iff hx' hy').mp he
    linarith

-- Lists are stored newest symbol first; reversal identifies chronological words.
def posterior : List Bool → ℝ
  | [] => 1/3
  | b :: w => update b (posterior w)

theorem posterior_range (w : List Bool) : 0 ≤ posterior w ∧ posterior w ≤ 1 := by
  induction w with
  | nil => norm_num [posterior]
  | cons b w ih => exact update_range b _ ih.1 ih.2

theorem posterior_nonempty_ne_initial (b : Bool) (w : List Bool) :
    posterior (b :: w) ≠ posterior [] := by
  have hw := posterior_range w
  cases b
  · have h := (update_a_range _ hw.1 hw.2).1
    simp only [posterior]
    intro e
    rw [e] at h
    norm_num at h
  · have h := (update_b_range _ hw.1 hw.2).2
    simp only [posterior]
    intro e
    rw [e] at h
    norm_num at h

theorem different_symbols (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) : update false x ≠ update true y := by
  have h := (update_a_range x hx.1 hx.2).1
  have k := (update_b_range y hy.1 hy.2).2
  intro e
  linarith

theorem posterior_injective : Function.Injective posterior := by
  intro h
  induction h with
  | nil =>
    intro k he
    cases k with
    | nil => rfl
    | cons b k => exact False.elim (posterior_nonempty_ne_initial b k he.symm)
  | cons b h ih =>
    intro k he
    cases k with
    | nil => exact False.elim (posterior_nonempty_ne_initial b h he)
    | cons c k =>
      have hb : b = c := by
        cases b <;> cases c
        · rfl
        · exact False.elim (different_symbols _ _ (posterior_range h) (posterior_range k) he)
        · exact False.elim (different_symbols _ _ (posterior_range k) (posterior_range h) he.symm)
        · rfl
      subst c
      congr 1
      exact ih (update_inj b _ _ (posterior_range h) (posterior_range k) he)

def nextA (w : List Bool) : ℝ := 1/4 + posterior w / 4

theorem nextA_injective : Function.Injective nextA := by
  intro h k e
  apply posterior_injective
  unfold nextA at e
  linarith

end
end LikelyAllowed.HMMWitness
