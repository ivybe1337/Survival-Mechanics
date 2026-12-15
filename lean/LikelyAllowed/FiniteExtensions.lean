import LikelyAllowed.PossibilityExpansion

open Finset
open scoped BigOperators
namespace LikelyAllowed.FiniteExtensions
open PossibilityExpansion
noncomputable section
variable {X : Type*} [Fintype X]

/-! Proposition 5.11: TV geometry. -/
theorem tv_triangle (p q r : X → ℝ) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  have hh : ∑ i, |p i - r i| ≤ ∑ i, (|p i - q i| + |q i - r i|) := by
    apply Finset.sum_le_sum
    intro i _
    rw [show p i - r i = (p i - q i) + (q i - r i) by ring]
    exact abs_add_le _ _
  rw [Finset.sum_add_distrib] at hh
  linarith

theorem tv_symm (p q : X → ℝ) : tv p q = tv q p := by
  unfold tv
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact abs_sub_comm _ _

def midpoint (p q : X → ℝ) : X → ℝ := fun i => (p i + q i)/2

theorem midpoint_law (p q : X → ℝ) (hp : IsLaw p) (hq : IsLaw q) :
    IsLaw (midpoint p q) := by
  constructor
  · intro i
    exact div_nonneg (add_nonneg (hp.1 i) (hq.1 i)) (by norm_num)
  · unfold midpoint
    rw [← Finset.sum_div, Finset.sum_add_distrib, hp.2, hq.2]
    norm_num

theorem midpoint_tv (p q : X → ℝ) :
    tv (midpoint p q) p = tv p q / 2 := by
  unfold tv midpoint
  have eq : ∀ i, |(p i + q i)/2 - p i| = |p i-q i|/2 := by
    intro i
    rw [show (p i+q i)/2-p i = (q i-p i)/2 by ring, abs_div, abs_sub_comm (q i) (p i)]
    norm_num
  simp_rw [eq]
  rw [← Finset.sum_div]

theorem two_target_lower (f p q : X → ℝ) :
    tv p q / 2 ≤ max (tv f p) (tv f q) := by
  have h := tv_triangle p f q
  rw [tv_symm p f] at h
  have h1 := le_max_left (tv f p) (tv f q)
  have h2 := le_max_right (tv f p) (tv f q)
  linarith

theorem two_target_minimax (p q : X → ℝ) (hp : IsLaw p) (hq : IsLaw q) :
    ∃ f, IsLaw f ∧ max (tv f p) (tv f q) = tv p q / 2 ∧
      ∀ g, tv p q / 2 ≤ max (tv g p) (tv g q) := by
  refine ⟨midpoint p q, midpoint_law p q hp hq, ?_, fun g => two_target_lower g p q⟩
  have h : midpoint p q = midpoint q p := by funext i; unfold midpoint; ring
  rw [midpoint_tv, h, midpoint_tv, tv_symm q p, max_self]

/-! Alphabet ceiling and sharp point-mass lower bound, Proposition 5.11. -/
theorem tv_uniform_ceiling [Nonempty X] (q : X → ℝ) (hq : IsLaw q) :
    tv (uniform X) q ≤ 1 - 1/(Fintype.card X : ℝ) := by
  have hk : 1 ≤ (Fintype.card X : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have hkp : 0 < (Fintype.card X : ℝ) := by linarith
  rw [tv_overlap _ _ (uniform_law X).2 hq.2]
  have he : ∀ i, q i / (Fintype.card X : ℝ) ≤ min (uniform X i) (q i) := by
    intro i
    apply le_min
    · unfold uniform
      exact (div_le_div_iff_of_pos_right hkp).2 (law_le_one q hq i)
    · apply (div_le_iff₀ hkp).2
      exact le_mul_of_one_le_right (hq.1 i) hk
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset X)) => he i)
  rw [← Finset.sum_div, hq.2] at hh
  linarith

theorem tv_point [DecidableEq X] (p : X → ℝ) (hp : IsLaw p) (i : X) :
    tv p (pointLaw i) = 1 - p i := by
  rw [tv_overlap _ _ hp.2 (point_law i).2]
  have he : ∀ j, min (p j) (pointLaw i j) = if j = i then p i else 0 := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [pointLaw, min_eq_left (law_le_one p hp i)]
    · simp [pointLaw, hj, min_eq_right (hp.1 j)]
  simp_rw [he]
  simp

theorem point_family_lower [Nonempty X] [DecidableEq X]
    (p : X → ℝ) (hp : IsLaw p) :
    ∃ i, 1-1/(Fintype.card X : ℝ) ≤ tv p (pointLaw i) := by
  obtain ⟨i, hi⟩ := exists_le_average p
  refine ⟨i, ?_⟩
  rw [tv_point _ hp]
  rw [hp.2] at hi
  linarith

/-! Quantitative converse 5.13(b), norm bound given signed-measure
coefficients and a finite observable inverse. Event evaluations, rather
than a construction of the infinite path measure or Hankel basis. -/
theorem observable_event_bound {I J : Type*} [Fintype I] [Fintype J]
    (v : J → ℝ) (inv : J → I → ℝ) (μ : I → ℝ) (δ : ℝ)
    (hv : ∀ j, |v j| ≤ δ) (hμ : ∀ i, |μ i| ≤ 1) :
    |∑ i, (∑ j, v j * inv j i) * μ i| ≤
      δ * ∑ i, ∑ j, |inv j i| := by
  calc
    _ ≤ ∑ i, |(∑ j, v j * inv j i) * μ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, δ * ∑ j, |inv j i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      calc
        _ ≤ |∑ j, v j * inv j i| := mul_le_of_le_one_right (abs_nonneg _) (hμ i)
        _ ≤ ∑ j, |v j * inv j i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ δ * ∑ j, |inv j i| := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hv j) (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

/-! Proposition 9.5: row tilts, exact equivalence and distance. -/
def weightedMass (p m : X → ℝ) : ℝ := ∑ i, p i * m i
def tilt (p m : X → ℝ) : X → ℝ := fun i => p i * m i / weightedMass p m

theorem tilt_mass_pos (p m : X → ℝ) (hp : IsLaw p) (hm : ∀ i, 0 < m i) :
    0 < weightedMass p m := by
  have hex : ∃ i, 0 < p i := by
    by_contra! hh
    have he : ∀ i, p i = 0 := fun i => le_antisymm (hh i) (hp.1 i)
    have hs := hp.2
    simp [he] at hs
  obtain ⟨i, hi⟩ := hex
  exact (mul_pos hi (hm i)).trans_le (Finset.single_le_sum
    (f := fun j => p j * m j) (fun j _ => mul_nonneg (hp.1 j) (hm j).le) (Finset.mem_univ i))

theorem tilt_eq_iff (p q m : X → ℝ) (hp : IsLaw p) (hq : IsLaw q)
    (hm : ∀ i, 0 < m i) :
    tilt p m = tilt q m ↔ p = q := by
  constructor
  · intro he
    have hP := tilt_mass_pos p m hp hm
    have hQ := tilt_mass_pos q m hq hm
    have hh : ∀ i, p i / weightedMass p m = q i / weightedMass q m := by
      intro i
      have hi := congrFun he i
      unfold tilt at hi
      apply (mul_right_cancel₀ (ne_of_gt (hm i)))
      simpa only [div_mul_eq_mul_div] using hi
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset X)) rfl (fun i _ => hh i)
    rw [← Finset.sum_div, ← Finset.sum_div, hp.2, hq.2] at hs
    have hm' : weightedMass p m = weightedMass q m := by
      field_simp at hs
      linarith
    funext i
    have hi := hh i
    rw [hm'] at hi
    exact (div_left_inj' (ne_of_gt hQ)).mp hi
  · intro he
    rw [he]

theorem tilt_tv_formula (p m : X → ℝ) (hp : IsLaw p) (hm : ∀ i, 0 < m i) :
    tv (tilt p m) p = (∑ i, p i * |m i - weightedMass p m|) / (2 * weightedMass p m) := by
  have hs := tilt_mass_pos p m hp hm
  unfold tv tilt
  have he : ∀ i, |p i * m i / weightedMass p m - p i| =
      (p i * |m i - weightedMass p m|) / weightedMass p m := by
    intro i
    rw [show p i * m i / weightedMass p m - p i =
        p i * (m i - weightedMass p m) / weightedMass p m by field_simp,
      abs_div, abs_mul, abs_of_nonneg (hp.1 i), abs_of_pos hs]
  simp_rw [he]
  rw [← Finset.sum_div]
  ring

/-! Companion §3.3: uniform optimality over every finite law. -/
theorem uniform_optimal_iff {A : Type*} [DecidableEq X] (u : A → X → ℝ) (a : A) :
    (∀ p : X → ℝ, IsLaw p → ∀ b : A, expect p (u b) ≤ expect p (u a)) ↔
    (∀ b : A, ∀ x : X, u b x ≤ u a x) := by
  constructor
  · intro h b x
    have hh := h (pointLaw x) (point_law x) b
    simpa [expect_point] using hh
  · intro h p hp b
    unfold PossibilityExpansion.expect
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h b x) (hp.1 x)

/-! Companion §7 threshold: the obstruction and explicit uniform witness. -/
theorem threshold_obstruction [Nonempty X] (c : ℝ) :
    (∃ p : X → ℝ, IsLaw p ∧ ∀ i, 0 < p i → p i < c) ↔
      1 < (Fintype.card X : ℝ) * c := by
  constructor
  · rintro ⟨p,hp,hc⟩
    have hex : ∃ i, 0 < p i := by
      by_contra! hh
      have he : ∀ i, p i = 0 := fun i => le_antisymm (hh i) (hp.1 i)
      have hs := hp.2
      simp [he] at hs
    obtain ⟨a,ha⟩ := hex
    have hcpos : 0 < c := ha.trans (hc a ha)
    have hlt : ∀ i, p i < c := by
      intro i
      by_cases hi : 0 < p i
      · exact hc i hi
      · exact (le_of_not_gt hi).trans_lt hcpos
    have hsum : ∑ i, p i < ∑ _i : X, c :=
      Finset.sum_lt_sum (fun i _ => (hlt i).le) ⟨a, Finset.mem_univ _, hlt a⟩
    simpa [hp.2, Finset.sum_const, nsmul_eq_mul] using hsum
  · intro h
    refine ⟨uniform X, uniform_law X, ?_⟩
    intro i _
    have hk : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    exact (div_lt_iff₀ hk).2 (by simpa [mul_comm] using h)

end
end LikelyAllowed.FiniteExtensions
