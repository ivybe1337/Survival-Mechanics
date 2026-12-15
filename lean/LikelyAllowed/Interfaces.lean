import LikelyAllowed.Converse
import Mathlib.Tactic.NoncommRing
namespace LikelyAllowed.Interfaces

theorem projected_defect {R : Type*} [Ring R] (A B T U : R) :
    T*(A*B-B*A)*U = (T*A*U)*(T*B*U)-(T*B*U)*(T*A*U) +
      (T*A*(1-U*T)*B*U-T*B*(1-U*T)*A*U) := by noncomm_ring

theorem rectangular_defect {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (A B : Matrix X X ℝ) (T : Matrix Y X ℝ) (U : Matrix X Y ℝ) :
    T*(A*B-B*A)*U = (T*A*U)*(T*B*U)-(T*B*U)*(T*A*U) +
      (T*A*(1-U*T)*B*U-T*B*(1-U*T)*A*U) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  abel

theorem outer_approximation {X : Type*} (K C E F : Set X)
    (h : K ⊆ C) (hs : Disjoint K F) (hg : E ⊆ F) :
    K ⊆ C \ F ∧ C \ F ⊆ C \ E :=
  ⟨fun _ hx => ⟨h hx, Set.disjoint_left.mp hs hx⟩, fun _ hx => ⟨hx.1,fun he => hx.2 (hg he)⟩⟩

theorem retraction {X P : Type*} (cert : X → Set (Set P)) (p : P)
    (keep : Set X) (h : ∀ x ∈ keep, ∃ c ∈ cert x, p ∉ c) (x : X)
    (all : ∀ c ∈ cert x, p ∈ c) : x ∉ keep := by
  intro hx
  obtain ⟨c,hc,hn⟩ := h x hx
  exact hn (all c hc)

theorem intervention {X Y : Type*} (A : Set X) (B : Set Y) (R : X → Y → Prop) :
    (∀ x ∈ A, ∀ y, R x y → y ∈ B) ↔ {y | ∃ x ∈ A, R x y} ⊆ B := by
  constructor
  · rintro h y ⟨x,hx,hy⟩
    exact h x hx y hy
  · intro h x hx y hy
    exact h ⟨x,hx,hy⟩

theorem threshold (l u k : ℝ) (hk : 0 < k) :
    (k*u-l)/(k+1) ≤ u*(1-1/k) ↔ u ≤ k*l := by
  have hp : 0 < k+1 := by linarith
  rw [div_le_iff₀ hp]
  field_simp
  constructor <;> intro h <;> nlinarith

theorem odds {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℝ)
    (S T : Finset X) (x y : X) (xs : x ∈ S) (xt : x ∈ T) (ys : y ∈ S) (yt : y ∈ T)
    (hs : PossibilityExpansion.mass w S ≠ 0) (ht : PossibilityExpansion.mass w T ≠ 0) :
    PossibilityExpansion.restricted w S x / PossibilityExpansion.restricted w S y =
    PossibilityExpansion.restricted w T x / PossibilityExpansion.restricted w T y := by
  simp only [PossibilityExpansion.restricted,xs,xt,ys,yt,ite_true]
  rw [div_div_div_cancel_right₀ hs, div_div_div_cancel_right₀ ht]
end LikelyAllowed.Interfaces

namespace IntervalExpansion
/-- A singleton old domain, two new outcomes and e in [1/4,1].
The interval-width representative puts 4/11 on each new point.
The endpoint point mass forces risk 7/11, above the optimal 7/12. -/
theorem interval_width_gap :
    centerMass (1/4) 1 2 = 5/6 ∧ radius (1/4) 1 2 = 7/12 ∧
    (1:ℝ)/((1-1/4)+2) = 4/11 ∧
    1 - (4:ℝ)/11 = 7/11 ∧ radius (1/4) 1 2 < 1 - 4/11 := by
  norm_num [centerMass,radius,min_def,max_def]
end IntervalExpansion
