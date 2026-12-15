import LikelyAllowed.KilledSeries
import LikelyAllowed.Decisions
import Mathlib.Tactic

namespace LikelyAllowed
open Finset
variable {α : Type*}

/-! §2.5: exclusion is the complement of the residual. -/
def excluded (V : List α → Bool) (h : List α) : Set (List α) := (resSet V h)ᶜ

theorem excluded_equiv {V : List α → Bool} {h k : List α} :
    ResEquiv V h k ↔ excluded V h = excluded V k := by
  rw [resEquiv_iff_resSet_eq]
  constructor
  · intro e
    simp [excluded, e]
  · intro e
    have he := congrArg (fun s : Set (List α) => sᶜ) e
    simpa [excluded] using he

theorem excluded_append (V : List α → Bool) (h z : List α) :
    excluded V (h ++ z) = {y | z ++ y ∈ excluded V h} := by
  ext y
  simp [excluded, resSet, List.append_assoc]

theorem excluded_extension {V : List α → Bool} (mono : AdmMonotone V)
    {h z : List α} (hz : z ∈ excluded V h) (y : List α) :
    z ++ y ∈ excluded V h := by
  change V (h ++ z) ≠ true at hz
  change V (h ++ (z ++ y)) ≠ true
  intro hy
  apply hz
  exact mono (h ++ z) y (by simpa [List.append_assoc] using hy)

theorem excluded_dead {V : List α → Bool} (mono : AdmMonotone V) (h : List α) :
    excluded V h = Set.univ ↔ V h = false := by
  constructor
  · intro e
    have he : ([] : List α) ∈ excluded V h := by rw [e]; trivial
    change V (h ++ []) ≠ true at he
    simpa using he
  · intro hv
    ext z
    simp only [Set.mem_univ, iff_true]
    change V (h ++ z) ≠ true
    intro hz
    have ht := mono h z hz
    simp [hv] at ht

inductive Certificate where
  | admitted | excluded | unresolved
  deriving DecidableEq

def SoundCertificate (V : List α → Bool) (c : List α → List α → Certificate) : Prop :=
  (∀ h z, c h z = .admitted → z ∈ resSet V h) ∧
  (∀ h z, c h z = .excluded → z ∈ excluded V h)

theorem certified_exclusion_extension {V : List α → Bool}
    {c : List α → List α → Certificate} (sound : SoundCertificate V c)
    (mono : AdmMonotone V) {h z : List α} (hz : c h z = .excluded) (y : List α) :
    z ++ y ∈ excluded V h :=
  excluded_extension mono (sound.2 h z hz) y

/-! §5.12 killed update and §5.13(a) threshold. -/
namespace Process
variable [Fintype α] (P : Process α) (V : List α → Bool)

theorem killed_update (h : List α) (e : α) (z : List α)
    (hp : P.p h ≠ 0) (hk : P.killedSeries V h [e] > 0) :
    P.killedSeries V (h ++ [e]) z =
      P.killedSeries V h (e :: z) / P.killedSeries V h [e] := by
  have hv : V (h ++ [e]) = true := by
    cases hv : V (h ++ [e]) <;> simp_all [killedSeries, bit]
  have he : P.p (h ++ [e]) ≠ 0 := by
    intro he
    simp [killedSeries, pred, he] at hk
  simp only [killedSeries, hv, bit, if_true, mul_one, pred]
  rw [show h ++ e :: z = (h ++ [e]) ++ z by simp]
  field_simp
  <;> ring

theorem killed_dead_update (mono : AdmMonotone V) (h : List α) (e : α)
    (hd : V (h ++ [e]) = false) (z : List α) :
    P.killedSeries V (h ++ [e]) z = 0 := by
  have hv : V ((h ++ [e]) ++ z) = false := by
    cases hh : V ((h ++ [e]) ++ z)
    · rfl
    · have := mono (h ++ [e]) z hh
      simp [hd] at this
  simp only [killedSeries, hv, bit]; simp

theorem killed_margin_word (h k z : List α) (b δ : ℝ)
    (hp : b ≤ P.pred h z) (hq : b ≤ P.pred k z)
    (hd : |P.killedSeries V h z - P.killedSeries V k z| ≤ δ) (hb : δ < b) :
    V (h ++ z) = V (k ++ z) := by
  cases hV : V (h ++ z) <;> cases kV : V (k ++ z)
  · rfl
  · simp [killedSeries, bit, hV, kV, abs_of_nonneg (P.pred_nonneg k z)] at hd
    linarith
  · simp [killedSeries, bit, hV, kV, abs_of_nonneg (P.pred_nonneg h z)] at hd
    linarith
  · rfl

theorem killed_margin_horizon (h k : List α) (L : ℕ) (b δ : ℝ)
    (hb : δ < b)
    (hp : ∀ z : List α, z.length ≤ L → b ≤ P.pred h z ∧ b ≤ P.pred k z)
    (hd : ∀ n ≤ L, ∑ z ∈ words α n,
      |P.killedSeries V h z - P.killedSeries V k z| ≤ δ) :
    ∀ z : List α, z.length ≤ L → V (h ++ z) = V (k ++ z) := by
  intro z hz
  refine P.killed_margin_word V h k z b δ (hp z hz).1 (hp z hz).2 ?_ hb
  exact (Finset.single_le_sum (f := fun y => |P.killedSeries V h y - P.killedSeries V k y|)
    (fun y _ => abs_nonneg _) (mem_words.mpr rfl)).trans (hd z.length hz)
end Process

/-! §6.1a guarded policy exact trace. -/
def policyEnd (π : List α → α) : ℕ → List α → List α
  | 0, h => h
  | n+1, h => policyEnd π n (h ++ [π h])

noncomputable def policyReward (π : List α → α) (r : List α → α → ℝ) : ℕ → List α → ℝ
  | 0, _ => 0
  | n+1, h => r h (π h) + policyReward π r n (h ++ [π h])

theorem policyEnd_extension (π : List α → α) (n : ℕ) (h : List α) :
    ∃ z, policyEnd π n h = h ++ z := by
  induction n generalizing h with
  | zero => exact ⟨[], by simp [policyEnd]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih (h ++ [π h])
    exact ⟨π h :: z, by simpa [policyEnd, List.append_assoc] using hz⟩

theorem earlier_extendible (V : List α → Bool) (h z : List α)
    (he : (resSet V (h ++ z)).Nonempty) : (resSet V h).Nonempty := by
  obtain ⟨w, hw⟩ := he
  exact ⟨z ++ w, by simpa [resSet, List.append_assoc] using hw⟩

open scoped Classical
theorem policyValue_exact_trace (V : List α → Bool) (π : List α → α)
    (r : List α → α → ℝ) (n : ℕ) (h : List α) :
    policyValue V π r (n+1) h =
      if (resSet V (policyEnd π (n+1) h)).Nonempty
      then some (policyReward π r (n+1) h) else none := by
  classical
  induction n generalizing h with
  | zero =>
    simp [policyValue, feasible_eq_resSet_nonempty, policyEnd, policyReward]
  | succ n ih =>
    have imp : (resSet V (policyEnd π (n+1+1) h)).Nonempty →
         (resSet V (h ++ [π h])).Nonempty := by
      intro he
      obtain ⟨z,hz⟩ := policyEnd_extension π (n+1) (h ++ [π h])
      change (resSet V (policyEnd π (n+1) (h ++ [π h]))).Nonempty at he
      rw [hz] at he
      exact earlier_extendible V _ _ he
    rw [policyValue, ih]
    simp only [policyEnd, policyReward, feasible_eq_resSet_nonempty, Set.mem_setOf_eq] at *
    split_ifs <;> simp_all

/-! §9.2 support path formulation. -/
def livePath (E : α → α → Prop) : α → List α → Prop
  | _, [] => True
  | x, z :: zs => E x z ∧ livePath E z zs

def endState (x : α) : List α → α
  | [] => x
  | a :: h => endState a h

theorem livePath_append (E : α → α → Prop) (x : α) (h z : List α) :
    livePath E x (h ++ z) ↔ livePath E x h ∧ livePath E (endState x h) z := by
  induction h generalizing x with
  | nil => simp [livePath, endState]
  | cons a h ih => simp [livePath, endState, ih, and_assoc]

theorem livePath_same_successors (E : α → α → Prop) (x y : α) :
    (∀ z, livePath E x z ↔ livePath E y z) ↔ (∀ a, E x a ↔ E y a) := by
  constructor
  · intro h a
    simpa [livePath] using h [a]
  · intro h z
    cases z with
    | nil => simp [livePath]
    | cons a z => simp only [livePath, h a]

theorem positivity_residual (E : α → α → Prop) (x : α) (h k : List α)
    (hh : livePath E x h) (hk : livePath E x k) :
    (∀ z, livePath E x (h ++ z) ↔ livePath E x (k ++ z)) ↔
      (∀ a, E (endState x h) a ↔ E (endState x k) a) := by
  simp only [livePath_append, hh, hk, true_and]
  exact livePath_same_successors E _ _

theorem reciprocal_sensitivity_algebra (c d sp sn dp dn : ℝ)
    (hden : 1 - c*d*sp*sn ≠ 0)
    (hp : dp = c*sp*dn) (hn : dn = sn*(1+d*dp)) :
    dp+dn = sn*(1+c*sp)/(1-c*d*sp*sn) := by
  apply (eq_div_iff hden).2
  have he : dn*(1-c*d*sp*sn) = sn := by rw [hp] at hn; nlinarith
  rw [hp]
  calc (c * sp * dn + dn) * (1 - c * d * sp * sn)
    = (1+c*sp)*(dn*(1-c*d*sp*sn)) := by ring
  _ = sn*(1+c*sp) := by rw [he]; ring

theorem reciprocal_amplification (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    (1+ρ)/(1-ρ*ρ) = 1/(1-ρ) := by
  have hn : 1-ρ ≠ 0 := by linarith
  have hp : 1+ρ ≠ 0 := by linarith
  have hnn : 1-ρ*ρ ≠ 0 := by
    rw [show 1-ρ*ρ = (1-ρ)*(1+ρ) by ring]
    exact mul_ne_zero hn hp
  exact (div_eq_div_iff hnn hn).mpr (by ring)

end LikelyAllowed
