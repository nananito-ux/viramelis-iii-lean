module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

/-- Finite product of normalized weights is itself normalized. -/
theorem finite_product_normalized {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] (w : ∀ i, A i → ℝ)
    (hw : ∀ i, (∑ a, w i a) = 1) :
    (∑ x : ∀ i, A i, ∏ i, w i (x i)) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [hw]

/-- Joint probability of a finite signal record under independent hidden states:
each likelihood restricts only the corresponding coordinate. -/
theorem finite_signal_record_mass {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] (w l : ∀ i, A i → ℝ) :
    (∑ x : ∀ i, A i, ∏ i, (w i (x i) * l i (x i))) =
      ∏ i, ∑ a, w i a * l i a := by
  classical
  exact (Fintype.prod_sum (fun i a => w i a * l i a)).symm

/-- Given a positive marginal likelihood at each coordinate, conditioning on the
record preserves independence and gives the product of its coordinate posterior laws. -/
theorem finite_signal_posterior_factorization {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] (w l : ∀ i, A i → ℝ)
    (_hp : ∀ i, 0 < ∑ a, w i a * l i a) (x : ∀ i, A i) :
    (∏ i, w i (x i) * l i (x i)) /
      (∑ y : ∀ i, A i, ∏ i, w i (y i) * l i (y i)) =
      ∏ i, (w i (x i) * l i (x i)) / (∑ a, w i a * l i a) := by
  classical
  rw [finite_signal_record_mass]
  rw [Finset.prod_div_distrib]

/-- Revealing one selected list (whose index is fixed by the observed history)
does not change the conditional laws of the remaining independent lists;
fresh child records can likewise be conditioned coordinate by coordinate. -/
theorem finite_reveal_retains_product {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (hs : (∑ b, q b) = 1)
    (a : A) (ha : p a ≠ 0) (b : B) :
    p a * q b / (∑ z, p a * q z) = q b := by
  rw [← Finset.mul_sum, hs, mul_one]
  field_simp

end
end ViramelisIII
