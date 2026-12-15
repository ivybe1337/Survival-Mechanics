import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The Possibility Expansion — companion formalization
Joshua Matthew Carter, Survival Mechanics.
Finite real-valued laws; no physics or learned-model claims.
The minimax theorem is expressed by matching lower/upper witnesses,
which avoids extra nonemptiness and completeness assumptions on `sInf`/`sSup`.
-/

namespace PossibilityExpansion
open scoped BigOperators
noncomputable section

-- Proposition 2.2 and Theorem 3.1.
theorem same_condition {X : Type*} (C : X → Prop) :
    {x | C x} = {x | C x} := rfl

theorem strict_admission {X : Type*} (C V : X → Prop) :
    (∃ x, C x ∧ ¬ V x) ↔
      ¬ ({x | C x} : Set X) ⊆ {x | C x ∧ V x} := by
  classical
  constructor
  · rintro ⟨x, hx, hv⟩ hsub
    exact hv (hsub hx).2
  · intro hn
    by_contra h
    apply hn
    intro x hx
    refine ⟨hx, ?_⟩
    by_contra hv
    exact h ⟨x, hx, hv⟩

theorem probability_free_resolution {X Y : Type*} (S : Set X)
    (g : X → Y) (hne : S.Nonempty) :
    (∃ y, ∀ x ∈ S, g x = y) ↔ ∃ y, g '' S = {y} := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, Set.ext (fun z => ?_)⟩
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_singleton_iff.mpr (hy x hx)
    · intro hz
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, (hy x hx).trans (Set.mem_singleton_iff.mp hz).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, fun x hx => ?_⟩
    have h : g x ∈ g '' S := ⟨x, hx, rfl⟩
    rw [hy] at h
    exact Set.mem_singleton_iff.mp h

-- Section 4: probability law and TV on a finite carrier.
def mass {X : Type*} [Fintype X] (w : X → ℝ) (S : Finset X) : ℝ :=
  ∑ x ∈ S, w x

def restricted {X : Type*} [Fintype X] [DecidableEq X]
    (w : X → ℝ) (S : Finset X) (x : X) : ℝ :=
  if x ∈ S then w x / mass w S else 0

def tv {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

theorem abs_sub_min (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem tv_overlap {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    tv p q = 1 - ∑ x, min (p x) (q x) := by
  unfold tv
  simp_rw [abs_sub_min]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq]
  ring

theorem restricted_sum {X : Type*} [Fintype X] [DecidableEq X]
    (w : X → ℝ) (S : Finset X) (hs : 0 < mass w S) :
    ∑ x, restricted w S x = 1 := by
  classical
  unfold restricted
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun x => x ∈ S) = S := by
    ext x
    simp
  rw [hf, ← Finset.sum_div]
  change mass w S / mass w S = 1
  exact div_self (ne_of_gt hs)

theorem min_div_max (w s t : ℝ) (hw : 0 ≤ w) (hs : 0 < s) (ht : 0 < t) :
    min (w / s) (w / t) = w / max s t := by
  rcases le_total s t with h | h
  · rw [max_eq_right h, min_eq_right (div_le_div_of_nonneg_left hw hs h)]
  · rw [max_eq_left h, min_eq_left (div_le_div_of_nonneg_left hw ht h)]

-- Theorem 4.1, actual finite laws (not merely the scalar simplification).
theorem support_displacement {X : Type*} [Fintype X] [DecidableEq X]
    (w : X → ℝ) (S T : Finset X) (hw : ∀ x, 0 ≤ w x)
    (hs : 0 < mass w S) (ht : 0 < mass w T) :
    tv (restricted w S) (restricted w T) =
      1 - mass w (S ∩ T) / max (mass w S) (mass w T) := by
  rw [tv_overlap _ _ (restricted_sum w S hs) (restricted_sum w T ht)]
  have he : ∀ x, min (restricted w S x) (restricted w T x) =
      if x ∈ S ∩ T then w x / max (mass w S) (mass w T) else 0 := by
    intro x
    by_cases hx : x ∈ S <;> by_cases hy : x ∈ T
    · simp only [restricted, hx, hy, Finset.mem_inter, and_self, if_true]
      exact min_div_max _ _ _ (hw x) hs ht
    · simp [restricted, hx, hy, min_eq_right (div_nonneg (hw x) hs.le)]
    · simp [restricted, hx, hy, min_eq_left (div_nonneg (hw x) ht.le)]
    · simp [restricted, hx, hy]
  simp_rw [he]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun x => x ∈ S ∩ T) = S ∩ T := by
    ext x
    simp
  rw [hf, ← Finset.sum_div]
  rfl

-- Scalar corollary using a = excluded, b = introduced, c = common.
theorem displacement_mass (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : 0 < a+c) (ht : 0 < b+c) :
    1 - c / max (a+c) (b+c) = max a b / (c + max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right (show a+c ≤ b+c by linarith), max_eq_right h]
    have hbc : c+b ≠ 0 := by linarith
    field_simp [ne_of_gt ht, hbc] <;> ring
  · rw [max_eq_left (show b+c ≤ a+c by linarith), max_eq_left h]
    have hac : c+a ≠ 0 := by linarith
    field_simp [ne_of_gt hs, hac] <;> ring

def gamma (a b c : ℝ) : ℝ := (b-a)/(a+b+c)
def turnover (a b c : ℝ) : ℝ := (a+b)/(a+b+c)

-- Theorem 4.4, exact gamma/turnover expression.
theorem turnover_displacement (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : 0 < a+c) (ht : 0 < b+c) :
    max a b / (c + max a b) =
      (turnover a b c + |gamma a b c|) /
      (2 - turnover a b c + |gamma a b c|) := by
  have hm : 0 < a+b+c := by linarith
  rcases le_total a b with h | h
  · have hg : 0 ≤ gamma a b c := div_nonneg (sub_nonneg.mpr h) hm.le
    rw [max_eq_right h, abs_of_nonneg hg]
    unfold turnover gamma
    have hn : (2 : ℝ) - (a+b)/(a+b+c) + (b-a)/(a+b+c) =
        (2*(b+c))/(a+b+c) := by
      field_simp [ne_of_gt hm] <;> ring
    have hu : (a+b)/(a+b+c) + (b-a)/(a+b+c) = 2*b/(a+b+c) := by
      field_simp [ne_of_gt hm] <;> ring
    rw [hn, hu]
    have hbc : b+c ≠ 0 := ne_of_gt ht
    have hcb : c+b ≠ 0 := by linarith
    field_simp [ne_of_gt hm, hbc, hcb] <;> ring
  · have hg : gamma a b c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hm.le
    rw [max_eq_left h, abs_of_nonpos hg]
    unfold turnover gamma
    have hn : (2 : ℝ) - (a+b)/(a+b+c) + -((b-a)/(a+b+c)) =
        (2*(a+c))/(a+b+c) := by
      field_simp [ne_of_gt hm] <;> ring
    have hu : (a+b)/(a+b+c) + -((b-a)/(a+b+c)) = 2*a/(a+b+c) := by
      field_simp [ne_of_gt hm] <;> ring
    rw [hn, hu]
    have hac : a+c ≠ 0 := ne_of_gt hs
    have hca : c+a ≠ 0 := by linarith
    field_simp [ne_of_gt hm, hac, hca] <;> ring

-- Zero net change can mean complete persistence or complete replacement.
theorem signed_insufficient :
    gamma 0 0 2 = gamma 2 2 0 ∧
    max (0:ℝ) 0 / (2 + max 0 0) = 0 ∧
    max (2:ℝ) 2 / (0 + max 2 2) = 1 := by
  norm_num [gamma]

-- Section 4.2, unregularized RAD specialization.
def rad (p n : ℝ) := (p-n)/(p+n)
theorem rad_retained (p n : ℝ) (hp : 0 < p) (hn : 0 ≤ n) :
    p/(p+n) = (1+rad p n)/2 := by
  have h : p+n ≠ 0 := by linarith
  unfold rad
  field_simp [h] <;> ring

theorem rad_tv (p n : ℝ) (hp : 0 < p) (hn : 0 ≤ n) :
    1-p/(p+n) = (1-rad p n)/2 := by
  rw [rad_retained p n hp hn]
  ring

-- Theorem 5.1: key scalar estimate for arbitrary forecast new mass h.
theorem expansion_lower_scalar (e h k : ℝ) (he : 0 ≤ e) (hk : 1 ≤ k) :
    e*(1-1/k) ≤ max h e - min (h/k) e := by
  have hk0 : 0 < k := by linarith
  have hcoef : 0 ≤ 1-1/k := by
    have : 1/k ≤ 1 := (div_le_iff₀ hk0).mpr (by simpa using hk)
    linarith
  rcases le_total h e with hh | hh
  · rw [max_eq_right hh]
    have hm := min_le_left (h/k) e
    have hd : h/k ≤ e/k := div_le_div_of_nonneg_right hh hk0.le
    calc
      e*(1-1/k) = e-e/k := by ring
      _ ≤ e-min (h/k) e := by linarith
  · rw [max_eq_left hh]
    have hm := min_le_left (h/k) e
    calc
      e*(1-1/k) ≤ h*(1-1/k) := mul_le_mul_of_nonneg_right hh hcoef
      _ = h-h/k := by ring
      _ ≤ h-min (h/k) e := by linarith

-- Upper bound for uniform new allocation: each coordinate satisfies min(u,v) ≥ u*v.
theorem min_mul_lower (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : u*v ≤ min u v := by
  apply le_min
  · simpa using mul_le_mul_of_nonneg_left hv1 hu0
  · simpa using mul_le_mul_of_nonneg_right hu1 hv0

-- Theorem 5.1 full finite probability family on a disjoint sum of types.
def IsLaw {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

theorem law_le_one {X : Type*} [Fintype X] (p : X → ℝ) (hp : IsLaw p) (x : X) : p x ≤ 1 := by
  classical
  rw [← hp.2]
  exact Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)

def expanded {S B : Type*} (p : S → ℝ) (e : ℝ) (v : B → ℝ) : S ⊕ B → ℝ
  | Sum.inl x => (1-e)*p x
  | Sum.inr x => e*v x

theorem expanded_law {S B : Type*} [Fintype S] [Fintype B]
    (p : S → ℝ) (v : B → ℝ) (hp : IsLaw p) (hv : IsLaw v)
    (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) : IsLaw (expanded p e v) := by
  constructor
  · intro x
    cases x with
    | inl x => exact mul_nonneg (sub_nonneg.mpr he1) (hp.1 x)
    | inr x => exact mul_nonneg he (hv.1 x)
  · rw [Fintype.sum_sum_type]
    simp only [expanded, ← Finset.mul_sum, hp.2, hv.2]
    ring

def uniform (B : Type*) [Fintype B] : B → ℝ := fun _ => 1/(Fintype.card B : ℝ)

theorem uniform_law (B : Type*) [Fintype B] [Nonempty B] : IsLaw (uniform B) := by
  have hk : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · intro x
    exact div_nonneg (by norm_num) hk.le
  · simp [uniform, Finset.sum_const, nsmul_eq_mul, ne_of_gt hk]

def pointLaw {B : Type*} [DecidableEq B] (j : B) (x : B) : ℝ := if x = j then 1 else 0

theorem point_law {B : Type*} [Fintype B] [DecidableEq B] (j : B) : IsLaw (pointLaw j) := by
  constructor
  · intro x
    by_cases h : x = j <;> simp [pointLaw, h]
  · simp [pointLaw]

theorem sum_min_le {X : Type*} [Fintype X] (f g : X → ℝ) :
    (∑ x, min (f x) (g x)) ≤ min (∑ x, f x) (∑ x, g x) := by
  apply le_min <;> apply Finset.sum_le_sum <;> intro x hx
  · exact min_le_left _ _
  · exact min_le_right _ _

-- Explicit optimal forecast achieves the bound against every allocation.
theorem expansion_upper {S B : Type*} [Fintype S] [Fintype B] [Nonempty B]
    (p : S → ℝ) (hp : IsLaw p) (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1)
    (v : B → ℝ) (hv : IsLaw v) :
    tv (expanded p e (uniform B)) (expanded p e v) ≤
      e*(1-1/(Fintype.card B : ℝ)) := by
  rw [tv_overlap _ _ (expanded_law p (uniform B) hp (uniform_law B) e he he1).2
    (expanded_law p v hp hv e he he1).2, Fintype.sum_sum_type]
  simp only [expanded, min_self, ← Finset.mul_sum, hp.2, mul_one]
  have hu := uniform_law B
  have hl : (∑ x : B, e*(uniform B x*v x)) ≤ ∑ x : B, min (e*uniform B x) (e*v x) := by
    apply Finset.sum_le_sum
    intro x _
    apply le_min
    · exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_left (law_le_one v hv x) (hu.1 x)) he
    · exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right (law_le_one (uniform B) hu x) (hv.1 x)) he
  simp only [uniform, ← Finset.mul_sum, hv.2, mul_one] at hl ⊢
  linarith

-- Finite average lemma: some new coordinate is no larger than the mean.
theorem exists_le_average {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ) :
    ∃ j, f j ≤ (∑ x, f x)/(Fintype.card B : ℝ) := by
  classical
  by_contra h
  push_neg at h
  have hk : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : (∑ _x : B, (∑ x, f x)/(Fintype.card B : ℝ)) < ∑ x, f x := by
    apply Finset.sum_lt_sum
    · intro x _
      exact (h x).le
    · exact ⟨Classical.choice inferInstance, Finset.mem_univ _, h _⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  have heq : (Fintype.card B : ℝ)*((∑ x, f x)/(Fintype.card B : ℝ)) = ∑ x, f x := by
    field_simp [ne_of_gt hk]
  rw [heq] at hh
  exact (lt_irrefl _ hh)

-- Every forecast, including one with incorrect total new mass, has an adversarial vertex.
theorem expansion_lower {S B : Type*} [Fintype S] [Fintype B] [Nonempty B]
    [DecidableEq B] (p : S → ℝ) (hp : IsLaw p) (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1)
    (q : S ⊕ B → ℝ) (hq : IsLaw q) :
    ∃ j : B, e*(1-1/(Fintype.card B : ℝ)) ≤ tv q (expanded p e (pointLaw j)) := by
  classical
  let h : ℝ := ∑ x : B, q (Sum.inr x)
  have hsum : (∑ x : S, q (Sum.inl x)) = 1-h := by
    have hh := hq.2
    rw [Fintype.sum_sum_type] at hh
    dsimp [h]
    linarith
  obtain ⟨j, hj⟩ := exists_le_average (fun x : B => q (Sum.inr x))
  change q (Sum.inr j) ≤ h/(Fintype.card B : ℝ) at hj
  refine ⟨j, ?_⟩
  rw [tv_overlap _ _ hq.2 (expanded_law p (pointLaw j) hp (point_law j) e he he1).2,
    Fintype.sum_sum_type]
  simp only [expanded]
  have hs := sum_min_le (fun x : S => q (Sum.inl x)) (fun x : S => (1-e)*p x)
  rw [hsum, ← Finset.mul_sum, hp.2, mul_one] at hs
  have hb : (∑ x : B, min (q (Sum.inr x)) (e*pointLaw j x)) = min (q (Sum.inr j)) e := by
    calc
      _ = ∑ x : B, if x=j then min (q (Sum.inr j)) e else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x=j
        · subst x
          simp [pointLaw]
        · simp [pointLaw, hx, min_eq_right (hq.1 (Sum.inr x))]
      _ = _ := by simp
  rw [hb]
  have hb' := min_le_min hj (le_refl e)
  have hk : 1 ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hl := expansion_lower_scalar e h (Fintype.card B : ℝ) he hk
  rcases le_total h e with hh | hh
  · rw [max_eq_right hh] at hl
    rw [min_eq_right (by linarith : 1-e ≤ 1-h)] at hs
    linarith
  · rw [max_eq_left hh] at hl
    rw [min_eq_left (by linarith : 1-h ≤ 1-e)] at hs
    linarith

-- Exact minimax certificate in quantified form, no sInf/sSup infrastructure needed.
theorem expansion_minimax {S B : Type*} [Fintype S] [Fintype B] [Nonempty B]
    [DecidableEq B] (p : S → ℝ) (hp : IsLaw p) (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) :
    (∃ q : S ⊕ B → ℝ, IsLaw q ∧ ∀ v : B → ℝ, IsLaw v →
      tv q (expanded p e v) ≤ e*(1-1/(Fintype.card B : ℝ))) ∧
    (∀ q : S ⊕ B → ℝ, IsLaw q → ∃ v : B → ℝ, IsLaw v ∧
      e*(1-1/(Fintype.card B : ℝ)) ≤ tv q (expanded p e v)) := by
  refine ⟨⟨expanded p e (uniform B), expanded_law p _ hp (uniform_law B) e he he1,
    fun v hv => expansion_upper p hp e he he1 v hv⟩, ?_⟩
  intro q hq
  obtain ⟨j, hj⟩ := expansion_lower p hp e he he1 q hq
  exact ⟨pointLaw j, point_law j, hj⟩

-- Corollary 5.2: objective range, attained endpoints and interpolation.
def expect {B : Type*} [Fintype B] (v g : B → ℝ) : ℝ := ∑ x, v x * g x

theorem expect_bounds {B : Type*} [Fintype B] (v g : B → ℝ)
    (hv : IsLaw v) (lo hi : ℝ) (hb : ∀ x, lo ≤ g x ∧ g x ≤ hi) :
    lo ≤ expect v g ∧ expect v g ≤ hi := by
  have hl : (∑ x, v x * lo) ≤ expect v g := by
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (hb x).1 (hv.1 x)
  have hh : expect v g ≤ ∑ x, v x * hi := by
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (hb x).2 (hv.1 x)
  rw [← Finset.sum_mul, hv.2, one_mul] at hl hh
  exact ⟨hl, hh⟩

theorem expect_point {B : Type*} [Fintype B] [DecidableEq B]
    (g : B → ℝ) (j : B) : expect (pointLaw j) g = g j := by
  classical
  unfold expect pointLaw
  simp only [ite_mul, one_mul, zero_mul]
  simp

theorem objective_width (e old lo hi : ℝ) :
    ((1-e)*old+e*hi)-((1-e)*old+e*lo) = e*(hi-lo) := by ring

theorem objective_interpolation {B : Type*} [Fintype B] [DecidableEq B]
    (g : B → ℝ) (j k : B) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ v : B → ℝ, IsLaw v ∧ expect v g = (1-r)*g j+r*g k := by
  let v : B → ℝ := fun x => (1-r)*pointLaw j x+r*pointLaw k x
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro x
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr1) ((point_law j).1 x))
      (mul_nonneg hr ((point_law k).1 x))
  · change (∑ x, ((1-r)*pointLaw j x+r*pointLaw k x)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      (point_law j).2, (point_law k).2]
    ring
  · unfold expect
    change (∑ x, ((1-r)*pointLaw j x+r*pointLaw k x)*g x) = _
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (1-r)*expect (pointLaw j) g+r*expect (pointLaw k) g = _
    rw [expect_point, expect_point]

-- Section 7.1: a normalized retained mass must be one at a fixed point.
theorem conditioning_fixed {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℝ) (hp : IsLaw p) (A : Finset X) (ha : 0 < mass p A) :
    restricted p A = p ↔ mass p A = 1 := by
  classical
  constructor
  · intro h
    have hz : ∀ x ∉ A, p x = 0 := by
      intro x hx
      have h' := congrFun h x
      simpa [restricted, hx] using h'.symm
    have hsum : (∑ x, p x) = ∑ x, if x ∈ A then p x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ A
      · simp [hx]
      · simp [hx, hz x hx]
    rw [← Finset.sum_filter] at hsum
    have hf : Finset.univ.filter (fun x => x ∈ A) = A := by ext x; simp
    rw [hf, hp.2] at hsum
    exact hsum.symm
  · intro h
    have hz : ∀ x ∉ A, p x = 0 := by
      intro x hx
      have hb : (∑ y ∈ insert x A, p y) ≤ ∑ y, p y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hp.1 y)
      rw [Finset.sum_insert hx] at hb
      change p x + mass p A ≤ ∑ y, p y at hb
      rw [h, hp.2] at hb
      exact le_antisymm (by linarith) (hp.1 x)
    funext x
    by_cases hx : x ∈ A
    · simp [restricted, hx, h]
    · simp [restricted, hx, hz x hx]

-- Proposition 6.1: fixed-coordinate refinement.
theorem fixed_coordinate_refinement {Ω X : Type*} (π : Ω → X) (H K : Set Ω)
    (h : K ⊆ H) : π '' K ⊆ π '' H := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y, h hy, rfl⟩

-- Proposition 9.1: right congruence and minimality for future reports.
def ReportEq {A O : Type*} (o : List A → O) (h k : List A) : Prop :=
  ∀ z, o (h ++ z) = o (k ++ z)

theorem report_right {A O : Type*} (o : List A → O) (h k : List A) (a : A)
    (he : ReportEq o h k) : ReportEq o (h ++ [a]) (k ++ [a]) := by
  intro z
  simpa [List.append_assoc] using he ([a] ++ z)

theorem report_minimal {A O Q : Type*} (o : List A → O) (s : List A → Q)
    (out : Q → List A → O) (hs : ∀ h z, o (h ++ z) = out (s h) z)
    (h k : List A) (he : s h = s k) : ReportEq o h k := by
  intro z
  rw [hs, hs, he]

end
end PossibilityExpansion

#print axioms PossibilityExpansion.support_displacement
#print axioms PossibilityExpansion.turnover_displacement
#print axioms PossibilityExpansion.expansion_minimax
#print axioms PossibilityExpansion.report_minimal

#print axioms PossibilityExpansion.conditioning_fixed
#print axioms PossibilityExpansion.objective_interpolation
#print axioms PossibilityExpansion.probability_free_resolution
#print axioms PossibilityExpansion.signed_insufficient
#print axioms PossibilityExpansion.rad_retained
#print axioms PossibilityExpansion.rad_tv
#print axioms PossibilityExpansion.expect_bounds
#print axioms PossibilityExpansion.expect_point
#print axioms PossibilityExpansion.objective_width
#print axioms PossibilityExpansion.fixed_coordinate_refinement
#print axioms PossibilityExpansion.report_right
