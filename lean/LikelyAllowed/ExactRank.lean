import LikelyAllowed.Certificates
import Mathlib.Tactic
open Finset
namespace LikelyAllowed.ExactRank
variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev mid (X : Type*) [Fintype X] := (Fintype.card X + 1)/2
def Sparse (D : Finset (Finset X)) : Prop :=
  ∀ s : Finset X, s ∉ D → mid X < s.card →
    ∃ a ∈ s, ∀ x ∈ s, x ≠ a → s.erase x ∉ D

def Degree (D : Finset (Finset X)) : Prop :=
  ∀ s : Finset X, s ∉ D → mid X < s.card →
    ∃ W ⊆ s, Fintype.card X + 1 - s.card ≤ W.card ∧ ∀ x ∈ W, s.erase x ∉ D

theorem sparse_degree (D : Finset (Finset X)) (sp : Sparse D) : Degree D := by
  intro s hs gt
  obtain ⟨a,ha,hh⟩ := sp s hs gt
  refine ⟨s.erase a, erase_subset _ _, ?_, ?_⟩
  · rw [card_erase_of_mem ha]
    unfold mid at gt
    omega
  intro x hx
  exact hh x (mem_erase.mp hx).2 (mem_erase.mp hx).1

theorem upperCore (D : Finset (Finset X)) (hd : DownClosed D) (sp : Degree D)
    (d : ℕ) (A : Finset (Finset X)) (anti : IsAntichain (· ⊆ ·) (A : Set (Finset X)))
    (out : ∀ s ∈ A, s ∉ D) (bd : ∀ s ∈ A, s.card ≤ d) :
    A.card + (D.filter (fun s => s.card = mid X)).card ≤
      (Fintype.card X).choose (mid X) := by
  induction d generalizing A
  all_goals
    by_cases low : ∀ s ∈ A, s.card ≤ mid X
    · let B := D.filter (fun s => s.card = mid X)
      have dis : Disjoint A B := disjoint_left.mpr fun s hs hb => out s hs (mem_filter.mp hb).1
      have au : IsAntichain (· ⊆ ·) ((A ∪ B : Finset _) : Set (Finset X)) := by
        intro s hs t ht ne sub
        have lt := card_lt_card (ssubset_of_subset_of_ne sub ne)
        rcases mem_union.mp hs with ha|hb <;> rcases mem_union.mp ht with hc|he
        · exact anti ha hc ne sub
        · exact out s ha (hd t (mem_filter.mp he).1 s sub)
        · have h := (mem_filter.mp hb).2
          exact (not_lt_of_ge (low t hc)) (h ▸ lt)
        · exact (ne_of_lt lt) ((mem_filter.mp hb).2.trans (mem_filter.mp he).2.symm)
      have h := au.sperner
      rw [card_union_of_disjoint dis] at h
      conv_rhs => rw [show mid X = Fintype.card X - Fintype.card X / 2 by unfold mid; omega,
        Nat.choose_symm (by omega)]
      exact h
    push Not at low
    obtain ⟨s,hs,gt⟩ := low
    have hm := bd s hs
    try omega
  · rename_i d ih
    by_cases cap : Fintype.card X < d+1
    · exact ih A anti out (fun t _ => t.card_le_univ.trans (by omega))
    have nd : 0 < Fintype.card X - d := by omega
    let T := A.filter fun t => t.card = d+1
    let L := A.filter fun t => t.card ≤ d
    let B := (univ : Finset (Finset X)).filter fun t =>
      t.card = d ∧ t ∉ D ∧ ∃ u ∈ T, t ⊆ u
    have bmem : ∀ t, t ∈ B ↔ t.card = d ∧ t ∉ D ∧ ∃ u ∈ T, t ⊆ u := by simp [B]
    have hcount : T.card * (Fintype.card X - d) ≤ B.card * (Fintype.card X - d) := by
      refine card_mul_le_card_mul' (· ⊆ ·) (fun t ht => ?_) (fun t ht => ?_)
      · obtain ⟨ha,he⟩ := mem_filter.mp ht
        obtain ⟨W,sub,hW,hh⟩ := sp t (out t ha) (by omega)
        have inj : Set.InjOn t.erase (↑W : Set X) :=
          t.erase_injOn.mono (show (↑W : Set X) ⊆ ↑t from sub)
        have heq : Fintype.card X - d ≤ (W.image t.erase).card := by
          rw [card_image_of_injOn inj]
          omega
        refine heq.trans (card_le_card ?_)
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        have hxt := sub hx
        exact (mem_bipartiteBelow _).mpr ⟨(bmem _).mpr
          ⟨by rw [card_erase_of_mem hxt,he]; omega,hh x hx, t,ht,erase_subset _ _⟩,
          erase_subset _ _⟩
      · have hc := ((bmem t).mp ht).1
        rw [← hc, ← card_compl, ← card_image_of_injOn (insert_inj_on' t)]
        apply card_le_card
        intro u hu
        obtain ⟨hut,hsub⟩ := (mem_bipartiteAbove _).mp hu
        obtain ⟨a,ha,rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub, by rw [hc,(mem_filter.mp hut).2]⟩
        exact mem_image_of_mem _ (mem_compl.mpr ha)
    have le : T.card ≤ B.card := by
      apply Nat.le_of_mul_le_mul_right _ nd
      exact hcount
    have avoid : ∀ t ∈ L, ∀ u ∈ B, ¬ t ⊆ u := by
      intro t ht u hu sub
      obtain ⟨v,hv,hsub⟩ := ((bmem _).mp hu).2.2
      obtain ⟨ha,hc⟩ := mem_filter.mp ht
      obtain ⟨hb,he⟩ := mem_filter.mp hv
      exact anti ha hb (by intro eq; subst v; omega) (sub.trans hsub)
    have ac : IsAntichain (· ⊆ ·) ((L ∪ B : Finset _) : Set (Finset X)) := by
      intro t ht u hu ne sub
      have lt := card_lt_card (ssubset_of_subset_of_ne sub ne)
      rcases mem_union.mp ht with a|a <;> rcases mem_union.mp hu with b|b
      · exact anti (mem_filter.mp a).1 (mem_filter.mp b).1 ne sub
      · exact avoid t a u b sub
      · have h := ((bmem _).mp a).1
        have g := (mem_filter.mp b).2
        omega
      · exact (ne_of_lt lt) (((bmem _).mp a).1.trans ((bmem _).mp b).1.symm)
    have h := ih (L ∪ B) ac (by
      intro t ht
      rcases mem_union.mp ht with a|a
      · exact out t (mem_filter.mp a).1
      · exact ((bmem _).mp a).2.1) (by
      intro t ht
      rcases mem_union.mp ht with a|a
      · exact (mem_filter.mp a).2
      · exact ((bmem _).mp a).1.le)
    have dis : Disjoint L B := disjoint_left.mpr fun t a b => avoid t a t b (Subset.refl _)
    rw [card_union_of_disjoint dis] at h
    have eq : A = L ∪ T := by
      ext t
      simp only [L,T,mem_union,mem_filter]
      by_cases a : t ∈ A
      · have hc := bd t a
        simp [a]; omega
      · simp [a]
    have dl : Disjoint L T := by
      apply disjoint_left.mpr
      intro t a b
      have x := (mem_filter.mp a).2
      have y := (mem_filter.mp b).2
      omega
    rw [eq,card_union_of_disjoint dl]
    omega

theorem attain (D : Finset (Finset X)) (j : ℕ) :
    (Fintype.card X).choose j ≤
      (minNonMembers (D ∪ threshold X j)).card + (D.filter (fun s => s.card = j)).card := by
  rw [← card_univ, ← card_powersetCard]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro s hs
  have h := mem_powersetCard_univ.mp hs
  by_cases a : s ∈ D
  · exact mem_union_right _ (mem_filter.mpr ⟨a,h⟩)
  apply mem_union_left
  apply mem_minNonMembers.mpr
  refine ⟨by simp [a,threshold,h],fun t ht => mem_union_right _ ?_⟩
  exact mem_filter.mpr ⟨mem_univ _, (card_lt_card ht).trans_eq h⟩

theorem coreBound (D K : Finset (Finset X)) (hd : DownClosed D) (sp : Sparse D)
    (sub : D ⊆ K) :
    (minNonMembers K).card + (D.filter (fun s => s.card = mid X)).card ≤
      (Fintype.card X).choose (mid X) :=
  upperCore D hd (sparse_degree D sp) (Fintype.card X) _ (minNonMembers_isAntichain K)
    (fun _ h a => (mem_minNonMembers.mp h).1 (sub a)) (fun s _ => s.card_le_univ)

theorem principal (R : Finset X) : DownClosed R.powerset ∧ Sparse R.powerset := by
  constructor
  · exact fun _ h _ a => mem_powerset.mpr (a.trans (mem_powerset.mp h))
  intro s hs _
  obtain ⟨a,ha,na⟩ := not_subset.mp (mt mem_powerset.mpr hs)
  exact ⟨a,ha,fun x _ ne h => na (mem_powerset.mp h (mem_erase.mpr ⟨ne.symm,ha⟩))⟩

omit [Fintype X] [DecidableEq X] in
theorem layer (R : Finset X) (j : ℕ) :
    (R.powerset.filter (fun s => s.card = j)).card = R.card.choose j := by
  rw [← card_powersetCard]
  congr 1
  ext
  simp

theorem exactUpper (K : Finset (Finset X)) (hk : DownClosed K) (hne : K.Nonempty)
    (r : ℕ) (hr : K.sup card = r) (j : ℕ) (hj : j = min (r+1) (mid X)) :
    (minNonMembers K).card + r.choose j ≤ (Fintype.card X).choose j := by
  by_cases low : r+1 < mid X
  · have h := card_minNonMembers_le hk hne
    unfold mid at low
    rw [hr,min_eq_left (by omega)] at h
    rw [show j = r+1 by unfold mid at hj; omega,Nat.choose_eq_zero_of_lt (by omega),add_zero]
    exact h
  obtain ⟨R,hR,e⟩ := exists_mem_eq_sup K hne card
  have h := coreBound R.powerset K (principal R).1 (principal R).2
    (fun s a => hk R hR s (mem_powerset.mp a))
  rw [layer,← e,hr] at h
  rwa [hj,min_eq_right (by omega)]

theorem exactAttained (R : Finset X) (j : ℕ) (hj : j = min (R.card+1) (mid X)) :
    ∃ K : Finset (Finset X), DownClosed K ∧ K.Nonempty ∧ K.sup card = R.card ∧
      (minNonMembers K).card + R.card.choose j = (Fintype.card X).choose j := by
  let K := R.powerset ∪ threshold X j
  have hR : R ∈ K := mem_union_left _ (mem_powerset.mpr (subset_refl _))
  have hk : DownClosed K := by
    intro s hs t ht
    rcases mem_union.mp hs with a|a
    · exact mem_union_left _ ((principal R).1 s a t ht)
    · exact mem_union_right _ (threshold_downClosed j s a t ht)
  have e : K.sup card = R.card := by
    apply le_antisymm _ (le_sup (f := card) hR)
    apply Finset.sup_le
    intro t ht
    rcases mem_union.mp ht with a|a
    · exact card_le_card (mem_powerset.mp a)
    · have ht' := (mem_filter.mp a).2
      omega
  have h := attain R.powerset j
  rw [layer] at h
  exact ⟨K,hk,⟨R,hR⟩,e,le_antisymm (exactUpper K hk ⟨R,hR⟩ _ e _ hj) h⟩

def core (F : Finset (Finset X)) := F.biUnion powerset

theorem separated (F : Finset (Finset X))
    (sep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card + 2 ≤ mid X) :
    DownClosed (core F) ∧ Sparse (core F) := by
  have mem : ∀ s, s ∈ core F ↔ ∃ a ∈ F, s ⊆ a := by simp [core]
  constructor
  · intro s hs t ht
    obtain ⟨a,ha,h⟩ := (mem s).mp hs
    exact (mem t).mpr ⟨a,ha,ht.trans h⟩
  intro s hs gt
  by_cases h : ∃ x ∈ s, s.erase x ∈ core F
  · obtain ⟨x,hx,h⟩ := h
    obtain ⟨a,ha,sa⟩ := (mem _).mp h
    refine ⟨x,hx,?_⟩
    intro y hy ne hy'
    obtain ⟨b,hb,sb⟩ := (mem _).mp hy'
    have ab : a ≠ b := by
      rintro rfl
      apply hs
      apply (mem _).mpr
      refine ⟨a,ha,?_⟩
      intro z hz
      by_cases e : z = x
      · subst z
        exact sb (mem_erase.mpr ⟨ne.symm,hx⟩)
      exact sa (mem_erase.mpr ⟨e,hz⟩)
    have sub : (s.erase x).erase y ⊆ a ∩ b := by
      intro z hz
      obtain ⟨zy,zx⟩ := mem_erase.mp hz
      exact mem_inter.mpr ⟨sa zx,sb (mem_erase.mpr ⟨zy,(mem_erase.mp zx).2⟩)⟩
    have le := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hy⟩),card_erase_of_mem hx] at le
    have := sep a ha b hb ab
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt gt)
  exact ⟨x,hx,fun y hy _ hy' => h ⟨y,hy,hy'⟩⟩
end LikelyAllowed.ExactRank
