import LikelyAllowed.ExactRank
open Finset
namespace LikelyAllowed.ExactRank
variable {X : Type*} [Fintype X] [DecidableEq X]
def freeLayer (D H : Finset (Finset X)) :=
  (powersetCard (mid X) (univ : Finset X)).filter fun s => s ∉ D ∧ ∀ t ∈ H, ¬ s ⊆ t

theorem reduction (D A : Finset (Finset X)) (hd : DownClosed D)
    (anti : IsAntichain (· ⊆ ·) (A : Set (Finset X))) (out : ∀ s ∈ A, s ∉ D) :
    ∃ H ⊆ A, (∀ s ∈ H, mid X < s.card) ∧ A.card ≤ H.card + (freeLayer D H).card := by
  let H := A.filter fun s => mid X < s.card
  let L := A.filter fun s => ¬ mid X < s.card
  let M := powersetCard (mid X) (univ : Finset X)
  let B := M \ freeLayer D H
  refine ⟨H,filter_subset _ _,fun _ h => (mem_filter.mp h).2,?_⟩
  have avoid : ∀ s ∈ L, ∀ t ∈ B, ¬ s ⊆ t := by
    intro s hs t ht sub
    obtain ⟨ha,hc⟩ := mem_filter.mp hs
    obtain ⟨hm,hb⟩ := mem_sdiff.mp ht
    apply hb
    refine mem_filter.mpr ⟨hm,fun h => out s ha (hd t h s sub),?_⟩
    intro u hu tu
    obtain ⟨ha',hc'⟩ := mem_filter.mp hu
    exact anti ha ha' (by rintro rfl; contradiction) (sub.trans tu)
  have ac : IsAntichain (· ⊆ ·) ((L ∪ B : Finset _) : Set (Finset X)) := by
    intro s hs t ht ne sub
    have lt := card_lt_card (ssubset_of_subset_of_ne sub ne)
    rcases mem_union.mp hs with a|a <;> rcases mem_union.mp ht with b|b
    · exact anti (mem_filter.mp a).1 (mem_filter.mp b).1 ne sub
    · exact avoid s a t b sub
    · have e := mem_powersetCard_univ.mp (mem_sdiff.mp a).1
      exact (mem_filter.mp b).2 (e ▸ lt)
    · exact (ne_of_lt lt) ((mem_powersetCard_univ.mp (mem_sdiff.mp a).1).trans
        (mem_powersetCard_univ.mp (mem_sdiff.mp b).1).symm)
  have h := ac.sperner
  have dis : Disjoint L B := disjoint_left.mpr fun t a b => avoid t a t b (subset_refl _)
  have e : M.card = (Fintype.card X).choose (Fintype.card X / 2) := by
    unfold M
    rw [card_powersetCard,card_univ,show mid X = Fintype.card X - Fintype.card X / 2 by unfold mid; omega,
        Nat.choose_symm (by omega)]
  rw [card_union_of_disjoint dis,← e] at h
  have eq : B.card + (freeLayer D H).card = M.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have eq' : H.card + L.card = A.card := card_filter_add_card_filter_not _
  omega

theorem realization (D H : Finset (Finset X)) (hd : DownClosed D)
    (anti : IsAntichain (· ⊆ ·) (H : Set (Finset X))) (out : ∀ s ∈ H, s ∉ D)
    (high : ∀ s ∈ H, mid X < s.card) :
    ∃ K : Finset (Finset X), DownClosed K ∧ D ⊆ K ∧
      (minNonMembers K).card = H.card + (freeLayer D H).card := by
  let B := freeLayer D H
  let A := H ∪ B
  have size : ∀ s ∈ B, s.card = mid X := fun _ h =>
    mem_powersetCard_univ.mp (mem_filter.mp h).1
  have ac : IsAntichain (· ⊆ ·) (A : Set (Finset X)) := by
    intro s hs t ht ne sub
    have lt := card_lt_card (ssubset_of_subset_of_ne sub ne)
    rcases mem_union.mp hs with a|a <;> rcases mem_union.mp ht with b|b
    · exact anti a b ne sub
    · have := high s a
      have := size t b
      omega
    · exact (mem_filter.mp a).2.2 t b sub
    · exact (ne_of_lt lt) ((size s a).trans (size t b).symm)
  let K := (univ : Finset (Finset X)).filter fun s => ∀ t ∈ A, ¬ t ⊆ s
  have mem : ∀ s, s ∈ K ↔ ∀ t ∈ A, ¬ t ⊆ s := by simp [K]
  refine ⟨K,fun s hs t sub => (mem _).mpr fun u hu us =>
    (mem _).mp hs u hu (us.trans sub),?_,?_⟩
  · intro s hs
    apply (mem _).mpr
    intro t ht sub
    have h := hd s hs t sub
    rcases mem_union.mp ht with a|a
    · exact out t a h
    · exact (mem_filter.mp a).2.1 h
  have eq : minNonMembers K = A := by
    ext s
    rw [mem_minNonMembers]
    constructor
    · rintro ⟨n,p⟩
      rw [mem] at n
      push Not at n
      obtain ⟨t,ht,sub⟩ := n
      by_cases e : t = s
      · exact e ▸ ht
      exact False.elim ((mem _).mp (p t (ssubset_of_subset_of_ne sub e)) t ht (subset_refl _))
    intro h
    refine ⟨fun k => (mem _).mp k s h (subset_refl _),?_⟩
    intro t sub
    apply (mem _).mpr
    intro u hu ut
    exact ac hu h (by rintro rfl; exact sub.2 ut) (ut.trans sub.subset)
  have dis : Disjoint H B := disjoint_left.mpr fun t a b => (high t a).ne (size t b).symm
  rw [eq]
  exact card_union_of_disjoint dis
end LikelyAllowed.ExactRank
