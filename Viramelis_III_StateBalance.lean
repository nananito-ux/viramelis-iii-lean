module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators
namespace ViramelisIII
noncomputable section
variable {Z : Type*} [Fintype Z]

def rowMul (x : Z → ℝ) (G : Z → Z → ℝ) (j : Z) := ∑ i, x i * G i j

def Simplex (x : Z → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1

def StateFeasible (G : Z → Z → ℝ) (x : Z → ℝ) : Prop :=
  Simplex x ∧ ∀ j, x j ≤ rowMul x G j

def surplus (x : Z → ℝ) (G : Z → Z → ℝ) (j : Z) := rowMul x G j - x j

def activity (x : Z → ℝ) (G : Z → Z → ℝ) (j : Z) := x j / surplus x G j

/-- The strict-target inverse activities in the proof of Theorem 3.1 have the claimed normalization. -/
theorem activity_identity (x : Z → ℝ) (G : Z → Z → ℝ)
    (hb : ∀ i, 0 < surplus x G i) :
    ∀ i, surplus x G i * activity x G i = x i := by
  intro i
  unfold activity
  field_simp [ne_of_gt (hb i)]

theorem activity_normalized (x : Z → ℝ) (G : Z → Z → ℝ)
    (hx : Simplex x) (hb : ∀ i, 0 < surplus x G i) :
    (∑ i, surplus x G i * activity x G i) = 1 := by
  simp only [activity_identity x G hb, hx.2]

/-- Row-form generator `diag(a)(G-I)` in the published inverse-activity construction. -/
def generator (x : Z → ℝ) (G : Z → Z → ℝ) (i j : Z) : ℝ :=
  activity x G i * G i j

/-- The exact identity bH=b for the net generator, expressed without a decidable equality assumption. -/
theorem net_generator_identity (x : Z → ℝ) (G : Z → Z → ℝ)
    (hb : ∀ i, 0 < surplus x G i) (j : Z) :
    rowMul (surplus x G) (generator x G) j - surplus x G j * activity x G j = surplus x G j := by
  rw [activity_identity x G hb j]
  have hrow : rowMul (surplus x G) (generator x G) j = rowMul x G j := by
    unfold rowMul generator
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, activity_identity x G hb i]
  rw [hrow]
  rfl

/-- Mixing a weak target with a strictly feasible target produces positive surplus. -/
theorem strict_mixture (G : Z → Z → ℝ) (x u : Z → ℝ) (t : ℝ)
    (hx : StateFeasible G x) (hu : Simplex u) (hb : ∀ i, 0 < surplus u G i)
    (ht : 0 < t ∧ t ≤ 1) :
    Simplex (fun i => (1-t)*x i+t*u i) ∧
    (∀ i, 0 < surplus (fun j => (1-t)*x j+t*u j) G i) := by
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    exact add_nonneg (mul_nonneg ht' (hx.1.1 i)) (mul_nonneg ht.1.le (hu.1 i))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.1.2, hu.2]
    ring
  · intro i
    have he : surplus (fun j => (1-t)*x j+t*u j) G i =
        (1-t)*surplus x G i+t*surplus u G i := by
      unfold surplus rowMul
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    rw [he]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht' (sub_nonneg.mpr (hx.2 i))) (mul_pos ht.1 (hb i))

end
end ViramelisIII
