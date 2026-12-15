import LikelyAllowed.IntervalExpansion
namespace Drift
open PossibilityExpansion
noncomputable section
variable {S B : Type*} [Fintype S] [Fintype B] [Nonempty B] [DecidableEq B]

def cost (d l u k : ℝ) := max (d/2) (max ((d+(k-2)*u)/k) ((d-l+(k-1)*u)/(k+1)))
def overlap (q : S ⊕ B → ℝ) (a : S → ℝ) := ∑ i, min (q (.inl i)) (a i)
def test (q : S ⊕ B → ℝ) (a : S → ℝ) (e r : ℝ) :=
  ∀ j : B, 1-r ≤ overlap q a + min (q (.inr j)) e

theorem endpoint (q : S ⊕ B → ℝ) (hq : IsLaw q) (a : S → ℝ)
    (e r : ℝ) (ha : ∑ i, a i = 1-e) (he : 0 ≤ e) :
    test q a e r ↔ ∀ v : B → ℝ, IsLaw v →
      tv q (Sum.elim a (fun j => e*v j)) ≤ r := by
  have eq (v : B → ℝ) (hv : IsLaw v) :
      tv q (Sum.elim a (fun j => e*v j)) =
      1-(overlap q a + ∑ j, min (q (.inr j)) (e*v j)) := by
    rw [tv_overlap _ _ hq.2, Fintype.sum_sum_type]
    · rfl
    · rw [Fintype.sum_sum_type]
      simp [← Finset.mul_sum, ha, hv.2]
  constructor
  · intro h v hv
    rw [eq v hv]
    have z : ∑ j, (1-r-overlap q a)*v j ≤ ∑ j, min (q (.inr j)) (e*v j) := by
      apply Finset.sum_le_sum
      intro j _
      have t := mul_le_mul_of_nonneg_right (show 1-r-overlap q a ≤ min (q (.inr j)) e by
        linarith [h j]) (hv.1 j)
      exact t.trans (le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (hv.1 j)).trans
        (mul_le_of_le_one_right (hq.1 _) (law_le_one v hv j)))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (hv.1 j)))
    rw [← Finset.mul_sum, hv.2] at z
    linarith
  · intro h j
    have t := h _ (point_law j)
    rw [eq _ (point_law j), Finset.sum_eq_single j] at t
    · simp [pointLaw] at t
      linarith
    · intro i _ hi
      simp [pointLaw, hi, min_eq_right (hq.1 (.inr i))]
    · simp

theorem lower (a b : S → ℝ) (l u d k r : ℝ)
    (hb : ∑ i, b i = 1-u) (hd : ∑ i, min (a i) (b i) = 1-d)
    (hk : k = Fintype.card B) (hk2 : 2 ≤ k)
    (q : S ⊕ B → ℝ) (hq : IsLaw q) (f : test q a l r) (g : test q b u r) :
    cost d l u k ≤ r := by
  obtain ⟨j,hj⟩ := exists_le_average (fun i : B => q (.inr i))
  have kp : 0 < k := by linarith
  rw [← hk, le_div_iff₀ kp] at hj
  let m := q (.inr j)
  have cap : overlap q a + overlap q b ≤ 1-m*k+(1-d) := by
    have H := hq.2
    rw [Fintype.sum_sum_type] at H
    have t : overlap q a + overlap q b ≤ (∑ i : S, q (.inl i)) + ∑ i, min (a i) (b i) := by
      unfold overlap
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rcases le_total (a i) (b i) with e|e
      · rw [min_eq_left e]
        linarith [min_le_right (q (.inl i)) (a i), min_le_left (q (.inl i)) (b i)]
      · rw [min_eq_right e]
        linarith [min_le_left (q (.inl i)) (a i), min_le_right (q (.inl i)) (b i)]
    unfold m
    linarith
  have s : overlap q b ≤ 1-u := hb ▸ (show overlap q b ≤ ∑ i, b i from
    Finset.sum_le_sum fun i _ => min_le_right _ _)
  have F : 1-r ≤ overlap q a + m := (f j).trans (add_le_add_right (min_le_left _ _) _)
  have L : 1-r ≤ overlap q a + l := (f j).trans (add_le_add_right (min_le_right _ _) _)
  have G : 1-r ≤ overlap q b + m := (g j).trans (add_le_add_right (min_le_left _ _) _)
  have M : u-r ≤ m := by linarith
  unfold cost
  refine max_le ?_ (max_le ((div_le_iff₀ kp).mpr ?_) ((div_le_iff₀ (by linarith : 0 < k+1)).mpr ?_))
  · nlinarith [mul_nonneg (sub_nonneg.mpr hk2) (show 0 ≤ m from hq.1 _)]
  · nlinarith [mul_le_mul_of_nonneg_left M (sub_nonneg.mpr hk2)]
  · nlinarith [mul_le_mul_of_nonneg_left M (show 0 ≤ k-1 by linarith)]

theorem portion (a c : S → ℝ) (h : ∀ i, c i ≤ a i) (x : ℝ)
    (hx : 0 ≤ x) (ht : x ≤ (∑ i, a i) - ∑ i, c i) :
    ∃ w : S → ℝ, (∀ i, 0 ≤ w i ∧ c i + w i ≤ a i) ∧ ∑ i, w i = x := by
  let t := ∑ i, (a i-c i)
  rw [← Finset.sum_sub_distrib] at ht
  by_cases z : t = 0
  · refine ⟨fun _ => 0, fun i => ⟨le_rfl, by simpa using h i⟩, ?_⟩
    change x ≤ t at ht
    simp only [Finset.sum_const_zero]
    linarith
  have tp : 0 < t := lt_of_le_of_ne (hx.trans ht) (Ne.symm z)
  refine ⟨fun i => (x/t)*(a i-c i), fun i => ⟨mul_nonneg (by positivity)
    (sub_nonneg.mpr (h i)), ?_⟩, ?_⟩
  · linarith [mul_le_of_le_one_left (sub_nonneg.mpr (h i)) ((div_le_one tp).mpr ht)]
  · rw [← Finset.mul_sum]
    exact div_mul_cancel₀ x z

theorem scalar (l u d k : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ d) (hk : 2 ≤ k) :
    let r := cost d l u k
    let m := max 0 (u-r)
    0 ≤ m ∧ m ≤ u ∧ u-r ≤ m ∧ m ≤ d-r ∧
    (d-r-min m l)+(d-r-m)+k*m ≤ d := by
  have kp : 0 < k := by linarith
  have k1 : 0 < k+1 := by linarith
  let r := cost d l u k
  have A : d/2 ≤ r := le_max_left _ _
  have H : max ((d+(k-2)*u)/k) ((d-l+(k-1)*u)/(k+1)) ≤ r := le_max_right _ _
  have C := (div_le_iff₀ kp).mp ((le_max_left _ _).trans H)
  have E := (div_le_iff₀ k1).mp ((le_max_right _ _).trans H)
  have rd : r ≤ d := by
    refine max_le (by linarith) (max_le ((div_le_iff₀ kp).mpr ?_) ((div_le_iff₀ k1).mpr ?_))
    · nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hk)]
    · nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ k-1 by linarith)]
  change 0 ≤ max 0 (u-r) ∧ _
  refine ⟨le_max_left _ _, max_le (by linarith) (by change u-r ≤ u; linarith),
    le_max_right _ _, max_le (by change 0 ≤ d-r; linarith) (show u-r ≤ d-r by linarith), ?_⟩
  change (d-r-min (max 0 (u-r)) l)+(d-r-max 0 (u-r))+k*max 0 (u-r) ≤ d
  rcases le_total 0 (u-r) with h|h
  · rw [max_eq_right h]
    rcases le_total (u-r) l with e|e
    · rw [min_eq_left e]; nlinarith
    · rw [min_eq_right e]; nlinarith
  · rw [max_eq_left h, min_eq_left hl]; linarith

def safe (q : S ⊕ B → ℝ) (a : S → ℝ) (e r : ℝ) :=
  ∀ v : B → ℝ, IsLaw v → tv q (Sum.elim a (fun j => e*v j)) ≤ r

theorem minimax (a b : S → ℝ) (l u d k : ℝ)
    (ha : ∑ i, a i = 1-l) (hb : ∑ i, b i = 1-u)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i)
    (hl : 0 ≤ l) (hlu : l ≤ u)
    (hd : ∑ i, min (a i) (b i) = 1-d)
    (hk : k = Fintype.card B) (hk2 : 2 ≤ k) (R : ℝ) :
    (∃ q : S ⊕ B → ℝ, IsLaw q ∧ safe q a l R ∧ safe q b u R) ↔ cost d l u k ≤ R := by
  constructor
  · rintro ⟨q,hq,f,g⟩
    exact lower a b l u d k R hb hd hk hk2 q hq
      ((endpoint q hq a l R ha hl).mpr f) ((endpoint q hq b u R hb (hl.trans hlu)).mpr g)
  intro hR
  let c := fun i => min (a i) (b i)
  have ca : ∀ i, c i ≤ a i := fun i => min_le_left _ _
  have cb : ∀ i, c i ≤ b i := fun i => min_le_right _ _
  change ∑ i, c i = 1-d at hd
  have ud : u ≤ d := by
    have z : ∑ i, c i ≤ ∑ i, b i := Finset.sum_le_sum fun i _ => cb i
    linarith
  let r := cost d l u k
  let m := max 0 (u-r)
  let x := d-r-min m l
  let y := d-r-m
  obtain ⟨mn,mu,um,md,cap⟩ := scalar l u d k hl hlu ud hk2
  change 0 ≤ m at mn
  change m ≤ u at mu
  change u-r ≤ m at um
  change m ≤ d-r at md
  change x+y+k*m ≤ d at cap
  change r ≤ R at hR
  obtain ⟨f,hf,sf⟩ := portion a c ca x (by unfold x; linarith [min_le_left m l])
    (by rw [ha,hd]; unfold x; rcases le_total m l with t|t
        · rw [min_eq_left t]; linarith
        · rw [min_eq_right t]; linarith)
  obtain ⟨g,hg,sg⟩ := portion b c cb y (by unfold y; linarith)
    (by rw [hb,hd]; unfold y; linarith)
  let z := (d-x-y)/k
  have kp : 0 < k := by linarith
  have mz : m ≤ z := (le_div_iff₀ kp).mpr (by linarith)
  let q : S ⊕ B → ℝ := Sum.elim (fun i => c i + f i + g i) (fun _ => z)
  have hq : IsLaw q := by
    constructor
    · rintro (i|j)
      · exact add_nonneg (add_nonneg (le_min (an i) (bn i)) (hf i).1) (hg i).1
      · exact mn.trans mz
    · rw [Fintype.sum_sum_type]
      simp only [q, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, hd, sf, sg,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hk]
      unfold z
      field_simp
      <;> ring
  refine ⟨q,hq,(endpoint q hq a l R ha hl).mp ?_,(endpoint q hq b u R hb (hl.trans hlu)).mp ?_⟩
  · intro j
    have t : ∑ i, (c i+f i) ≤ overlap q a := Finset.sum_le_sum fun i _ =>
      le_min (le_add_of_nonneg_right (hg i).1) (hf i).2
    rw [Finset.sum_add_distrib,hd,sf] at t
    change 1-R ≤ overlap q a + min z l
    unfold x at t
    linarith [min_le_min mz (le_refl l)]
  · intro j
    have t : ∑ i, (c i+g i) ≤ overlap q b := by
      apply Finset.sum_le_sum
      intro i _
      exact le_min (show c i+g i ≤ c i+f i+g i by linarith [(hf i).1]) (hg i).2
    rw [Finset.sum_add_distrib,hd,sg] at t
    change 1-R ≤ overlap q b + min z u
    unfold y at t
    linarith [le_min mz mu]
