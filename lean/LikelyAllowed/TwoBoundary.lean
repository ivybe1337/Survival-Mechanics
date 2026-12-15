import LikelyAllowed.FiniteExtensions

open Finset
namespace LikelyAllowed.TwoBoundary
noncomputable section
variable {X : Type*} [Fintype X]

def forward (G : X → X → ℝ) (a : X → ℝ) (j : X) := ∑ i, a i * G i j
def backward (G : X → X → ℝ) (b : X → ℝ) (i : X) := ∑ j, G i j * b j
def pairing (a b : X → ℝ) := ∑ i, a i * b i

/-- Companion §8, discrete conserved pairing. -/
theorem pairing_conserved (G : X → X → ℝ) (a b : X → ℝ) :
    pairing (forward G a) b = pairing a (backward G b) := by
  unfold pairing forward backward
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sum_pos_iff (f : X → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 < ∑ i, f i ↔ ∃ i, 0 < f i := by
  constructor
  · intro h
    by_contra! hc
    have he : ∀ i, f i = 0 := fun i => le_antisymm (hc i) (hf i)
    simp [he] at h
  · rintro ⟨i,hi⟩
    exact hi.trans_le (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i))

theorem forward_support (G : X → X → ℝ) (a : X → ℝ)
    (hG : ∀ i j, 0 ≤ G i j) (ha : ∀ i, 0 ≤ a i) (j : X) :
    0 < forward G a j ↔ ∃ i, 0 < a i ∧ 0 < G i j := by
  unfold forward
  rw [sum_pos_iff _ (fun i => mul_nonneg (ha i) (hG i j))]
  apply exists_congr
  intro i
  constructor
  · intro h
    constructor
    · by_contra! hh
      have he := le_antisymm hh (ha i)
      simp [he] at h
    · by_contra! hh
      have he := le_antisymm hh (hG i j)
      simp [he] at h
  · rintro ⟨h1,h2⟩
    exact mul_pos h1 h2

theorem backward_support (G : X → X → ℝ) (b : X → ℝ)
    (hG : ∀ i j, 0 ≤ G i j) (hb : ∀ j, 0 ≤ b j) (i : X) :
    0 < backward G b i ↔ ∃ j, 0 < G i j ∧ 0 < b j := by
  unfold backward
  rw [sum_pos_iff _ (fun j => mul_nonneg (hG i j) (hb j))]
  apply exists_congr
  intro j
  constructor
  · intro h
    constructor
    · by_contra! hh
      have he := le_antisymm hh (hG i j)
      simp [he] at h
    · by_contra! hh
      have he := le_antisymm hh (hb j)
      simp [he] at h
  · rintro ⟨h1,h2⟩
    exact mul_pos h1 h2

theorem joint_support (a b : X → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (Z : ℝ) (hZ : 0 < Z) (i : X) :
    0 < a i * b i / Z ↔ 0 < a i ∧ 0 < b i := by
  rw [div_pos_iff_of_pos_right hZ]
  constructor
  · intro h
    constructor
    · by_contra! hh
      have he := le_antisymm hh (ha i)
      simp [he] at h
    · by_contra! hh
      have he := le_antisymm hh (hb i)
      simp [he] at h
  · rintro ⟨h1,h2⟩
    exact mul_pos h1 h2

theorem conditioned_row_sum (G : X → X → ℝ) (b : X → ℝ) (i : X)
    (h : backward G b i ≠ 0) :
    ∑ j, G i j * b j / backward G b i = 1 := by
  rw [← Finset.sum_div]
  exact div_self h

theorem conditional_law (a b : X → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : 0 < pairing a b) :
    PossibilityExpansion.IsLaw (fun i => a i * b i / pairing a b) := by
  constructor
  · intro i
    exact div_nonneg (mul_nonneg (ha i) (hb i)) h.le
  · rw [← Finset.sum_div]
    exact div_self h.ne'

/-! §9.4(c): stationary law for the Doob transform given positive PF eigenvectors. -/
theorem doob_stationary (K : X → X → ℝ) (ν r : X → ℝ) (ρ : ℝ)
    (hρ : ρ ≠ 0) (hr : ∀ i, r i ≠ 0) (hpair : pairing ν r ≠ 0)
    (hν : ∀ j, ∑ i, ν i * K i j = ρ * ν j) (j : X) :
    ∑ i, (ν i * r i / pairing ν r) * (K i j * r j / (ρ * r i)) =
      ν j * r j / pairing ν r := by
  have he : ∀ i, (ν i * r i / pairing ν r) * (K i j * r j / (ρ * r i)) =
     (ν i * K i j) * (r j / (pairing ν r * ρ)) := by
    intro i
    field_simp [hr i]
  simp_rw [he]
  rw [← Finset.sum_mul, hν j]
  field_simp

end
end LikelyAllowed.TwoBoundary
