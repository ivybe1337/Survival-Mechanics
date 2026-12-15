import LikelyAllowed.FiniteExtensions
namespace IntervalExpansion
open PossibilityExpansion
noncomputable section
variable {S B : Type*} [Fintype S] [Fintype B] [Nonempty B]
def radius (l u k : ℝ) := max (u*(1-1/k)) ((k*u-l)/(k+1))
def centerMass (l u k : ℝ) := min u (k*(u+l)/(k+1))

theorem center_constraints (l u k : ℝ) (hl : 0 ≤ l) (hu : l ≤ u) (hk : 1 ≤ k) :
    0 ≤ centerMass l u k ∧ centerMass l u k ≤ u ∧
    centerMass l u k - l ≤ radius l u k ∧
    u - centerMass l u k/k ≤ radius l u k := by
  have kp : 0 < k := by linarith
  have up : 0 ≤ u := hl.trans hu
  unfold centerMass radius
  refine ⟨le_min up (by positivity), min_le_left _ _, ?_, ?_⟩
  · apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ k*(u+l)/(k+1)-l := sub_le_sub_right (min_le_right _ _) _
      _ = _ := by field_simp; ring
  · rcases le_total u (k*(u+l)/(k+1)) with h|h
    · rw [min_eq_left h]
      exact le_trans (by apply le_of_eq; ring) (le_max_left _ _)
    · rw [min_eq_right h]
      apply le_trans _ (le_max_right _ _)
      apply le_of_eq
      field_simp
      <;> ring

theorem upper (p : S → ℝ) (hp : IsLaw p) (l u e h : ℝ)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hh : 0 ≤ h) (hhu : h ≤ u) (hu : u ≤ 1)
    (hle : l ≤ e) (heu : e ≤ u) (v : B → ℝ) (hv : IsLaw v) :
    tv (expanded p h (uniform B)) (expanded p e v) ≤
      max (h-l) (u-h/(Fintype.card B : ℝ)) := by
  let k : ℝ := Fintype.card B
  have hk : 1 ≤ k := by unfold k; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B)
  have kp : 0 < k := by linarith
  have h1 := hhu.trans hu
  rw [tv_overlap _ _ (expanded_law p _ hp (uniform_law B) h hh h1).2
    (expanded_law p v hp hv e he he1).2, Fintype.sum_sum_type]
  simp only [expanded]
  have old : (∑ x, min ((1-h)*p x) ((1-e)*p x)) = 1-max h e := by
    conv_rhs => rw [← mul_one (1-max h e), ← hp.2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total h e with t|t
    · rw [hp.2, max_eq_right t, min_eq_right (mul_le_mul_of_nonneg_right (by linarith) (hp.1 i))]
    · rw [hp.2, max_eq_left t, min_eq_left (mul_le_mul_of_nonneg_right (by linarith) (hp.1 i))]
  have new : min (h/k) e ≤ ∑ x, min (h*uniform B x) (e*v x) := by
    calc
      _ = ∑ x, min (h/k) e * v x := by rw [← Finset.mul_sum, hv.2, mul_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x _
        apply le_min
        · calc
            _ ≤ h/k * v x := mul_le_mul_of_nonneg_right (min_le_left _ _) (hv.1 x)
            _ ≤ h/k := mul_le_of_le_one_right (by positivity) (law_le_one v hv x)
            _ = _ := by unfold uniform k; ring
        · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hv.1 x)
  rw [old]
  change _ ≤ max (h-l) (u-h/k)
  have hsmall : h/k ≤ h := div_le_self hh hk
  have hleft := le_max_left (h-l) (u-h/k)
  have hright := le_max_right (h-l) (u-h/k)
  rcases le_total h e with t|t
  · rw [max_eq_right t]
    rw [min_eq_left (hsmall.trans t)] at new
    linarith
  · rw [max_eq_left t]
    rcases le_total (h/k) e with a|a
    · rw [min_eq_left a] at new
      linarith
    · rw [min_eq_right a] at new
      linarith

theorem vertex_lower {S B : Type*} [Fintype S] [Fintype B] [Nonempty B]
    [DecidableEq B] (p : S → ℝ) (hp : IsLaw p) (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1)
    (q : S ⊕ B → ℝ) (hq : IsLaw q) :
    ∃ j : B, max ((∑ x : B, q (Sum.inr x))-e) (e-(∑ x : B, q (Sum.inr x))/(Fintype.card B : ℝ)) ≤ tv q (expanded p e (pointLaw j)) := by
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
  have h1 := hs.trans (min_le_left _ _)
  have h2 := hs.trans (min_le_right _ _)
  have h3 := hb'.trans (min_le_left _ _)
  have h4 := hb'.trans (min_le_right _ _)
  change max (h-e) (e-h/(Fintype.card B : ℝ)) ≤ _
  apply max_le <;> linarith

theorem interval_minimax [DecidableEq B] (p : S → ℝ) (hp : IsLaw p)
    (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    let k : ℝ := Fintype.card B
    let q := expanded p (centerMass l u k) (uniform B)
    (IsLaw q ∧ ∀ e ∈ Set.Icc l u, ∀ v : B → ℝ, IsLaw v →
      tv q (expanded p e v) ≤ radius l u k) ∧
    (∀ f : S ⊕ B → ℝ, IsLaw f → ∃ e ∈ Set.Icc l u, ∃ v : B → ℝ, IsLaw v ∧
      radius l u k ≤ tv f (expanded p e v)) := by
  let k : ℝ := Fintype.card B
  have hk : 1 ≤ k := by unfold k; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B)
  have kp : 0 < k := by linarith
  obtain ⟨h0,h1,h2,h3⟩ := center_constraints l u k hl hlu hk
  refine ⟨⟨expanded_law p _ hp (uniform_law B) _ h0 (h1.trans hu), ?_⟩, ?_⟩
  · intro e he v hv
    exact (upper p hp l u e _ (hl.trans he.1) (he.2.trans hu) h0 h1 hu he.1 he.2 v hv).trans
      (max_le h2 h3)
  · intro f hf
    have up := hl.trans hlu
    unfold radius
    rcases le_total ((k*u-l)/(k+1)) (u*(1-1/k)) with t|t
    · obtain ⟨j,hj⟩ := expansion_lower p hp u up hu f hf
      exact ⟨u, ⟨hlu,le_rfl⟩, pointLaw j, point_law j, (max_eq_left t).le.trans hj⟩
    · let h := ∑ x : B, f (Sum.inr x)
      rcases le_total ((k*u-l)/(k+1)) (h-l) with a|a
      · obtain ⟨j,hj⟩ := vertex_lower p hp l hl (hlu.trans hu) f hf
        exact ⟨l, ⟨le_rfl,hlu⟩, pointLaw j, point_law j,
          (max_eq_right t).le.trans (a.trans ((le_max_left _ _).trans hj))⟩
      · obtain ⟨j,hj⟩ := vertex_lower p hp u up hu f hf
        have b : (k*u-l)/(k+1) ≤ u-h/k := by
          have hk1 : 0 < k+1 := by linarith
          rw [le_div_iff₀ hk1] at a
          apply (div_le_iff₀ hk1).mpr
          field_simp
          nlinarith
        exact ⟨u, ⟨hlu,le_rfl⟩, pointLaw j, point_law j,
          (max_eq_right t).le.trans (b.trans ((le_max_right _ _).trans hj))⟩
end
end IntervalExpansion
