import LikelyAllowed.FiniteExtensions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace LinearReport
open Module LinearMap
noncomputable section
variable {X Y Z : Type} [Fintype X] [Nonempty X]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
def tangent (X : Type) [Fintype X] : Submodule ℝ (X → ℝ) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ∑ i, a i = 0 at ha
    change ∑ i, b i = 0 at hb
    simp [Finset.sum_add_distrib,ha,hb]
  smul_mem' := by
    intro a b hb
    change ∑ i, b i = 0 at hb
    simp [← Finset.mul_sum,hb]

def positive (p : X → ℝ) := (∀ i, 0 < p i) ∧ ∑ i, p i = 1

theorem difference (v : X → ℝ) (hv : v ∈ tangent X) :
    ∃ p q : X → ℝ, positive p ∧ positive q ∧ ∃ c : ℝ, c ≠ 0 ∧ p-q = c • v := by
  let w := fun i => |v i| + 1
  let m := ∑ i, w i
  have hw : ∀ i, 0 < w i := fun i => by unfold w; positivity
  have hm : 0 < m := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  change ∑ i, v i = 0 at hv
  refine ⟨fun i => (v i + w i)/m, fun i => w i/m, ⟨?_,?_⟩, ⟨?_,?_⟩, 1/m,
    (by positivity), ?_⟩
  · intro i
    apply div_pos _ hm
    unfold w
    linarith [neg_le_abs (v i)]
  · rw [← Finset.sum_div, Finset.sum_add_distrib, hv, zero_add]
    exact div_self hm.ne'
  · intro i
    exact div_pos (hw i) hm
  · rw [← Finset.sum_div]
    exact div_self hm.ne'
  · funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem recovery (T : (X → ℝ) →ₗ[ℝ] Y) (G : (X → ℝ) →ₗ[ℝ] Z) :
    (∀ p q, positive p → positive q → T p = T q → G p = G q) ↔
    ker (T.domRestrict (tangent X)) ≤ ker (G.domRestrict (tangent X)) := by
  constructor
  · intro h v hv
    change T v.val = 0 at hv
    change G v.val = 0
    obtain ⟨p,q,hp,hq,c,hc,e⟩ := difference v.val v.property
    have ht : T p = T q := by rw [← sub_eq_zero, ← map_sub, e, map_smul, hv, smul_zero]
    have hg := sub_eq_zero.mpr (h p q hp hq ht)
    rw [← map_sub, e, map_smul] at hg
    exact (smul_eq_zero.mp hg).resolve_left hc
  · intro h p q hp hq he
    have hv : p-q ∈ tangent X := by
      change ∑ i, (p-q) i = 0
      simp [Finset.sum_sub_distrib,hp.2,hq.2]
    have ht : (⟨p-q,hv⟩ : tangent X) ∈ ker (T.domRestrict (tangent X)) := by
      change T (p-q) = 0
      rw [map_sub,he,sub_self]
    have hg := h ht
    change G (p-q) = 0 at hg
    rwa [map_sub,sub_eq_zero] at hg

theorem lower [FiniteDimensional ℝ Y] (T : (X → ℝ) →ₗ[ℝ] Y) (G : (X → ℝ) →ₗ[ℝ] Z)
    (h : ∀ p q, positive p → positive q → T p = T q → G p = G q) :
    finrank ℝ (range (G.domRestrict (tangent X))) ≤ finrank ℝ Y := by
  have h1 := Submodule.finrank_mono ((recovery T G).mp h)
  have h2 := (G.domRestrict (tangent X)).finrank_range_add_finrank_ker
  have h3 := (T.domRestrict (tangent X)).finrank_range_add_finrank_ker
  have h4 := Submodule.finrank_le (range (T.domRestrict (tangent X)))
  omega

theorem attain (G : (X → ℝ) →ₗ[ℝ] Z) :
    ∃ T : (X → ℝ) →ₗ[ℝ] range (G.domRestrict (tangent X)),
      ∀ p q, (∑ i, p i) = 1 → (∑ i, q i) = 1 → T p = T q → G p = G q := by
  let R := G.domRestrict (tangent X)
  let T := R.rangeRestrict.comp (tangent X).subtype.leftInverse
  refine ⟨T, ?_⟩
  intro p q hp hq he
  have hv : p-q ∈ tangent X := by
    change ∑ i, (p-q) i = 0
    simp [Finset.sum_sub_distrib,hp,hq]
  have hh : T (p-q) = 0 := by rw [map_sub,he,sub_self]
  let v : tangent X := ⟨p-q,hv⟩
  change R.rangeRestrict ((tangent X).subtype.leftInverse ((tangent X).subtype v)) = 0 at hh
  rw [LinearMap.leftInverse_apply_of_inj (tangent X).ker_subtype] at hh
  have hg := congrArg Subtype.val hh
  change G (p-q) = 0 at hg
  rwa [map_sub,sub_eq_zero] at hg
end
end LinearReport
