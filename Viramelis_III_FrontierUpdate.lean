module
public import Viramelis_III_HistoryStrongLaw

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

/-- A selected outcome and the observed signals of its fresh children
are appended to the history. Given the previous history, the unobserved
old frontier is independent of the selected outcome and the fresh lists.
The mass formula identifies both the updated history mass and the
conditional law of the updated frontier. -/
theorem conditional_frontier_update {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)]
    (historyMass selectedMass : ℝ)
    (q : R → ℝ) (w l : ∀ i, A i → ℝ)
    (hq : ∑ r, q r = 1) (r : R) (x : ∀ i, A i)
    (hH : historyMass ≠ 0) (hS : selectedMass ≠ 0)
    (hL : ∀ i, 0 < ∑ a, w i a * l i a) :
    (∑ r' : R, ∑ y : ∀ i, A i,
        historyMass * selectedMass * q r' * (∏ i, w i (y i) * l i (y i))) =
        historyMass * selectedMass * (∏ i, ∑ a, w i a * l i a) ∧
    (historyMass * selectedMass * q r * (∏ i, w i (x i) * l i (x i))) /
      (∑ r' : R, ∑ y : ∀ i, A i,
        historyMass * selectedMass * q r' * (∏ i, w i (y i) * l i (y i))) =
        q r * ∏ i, (w i (x i) * l i (x i)) / (∑ a, w i a * l i a) := by
  classical
  have hm : (∑ r' : R, ∑ y : ∀ i, A i,
        historyMass * selectedMass * q r' * (∏ i, w i (y i) * l i (y i))) =
        historyMass * selectedMass * (∏ i, ∑ a, w i a * l i a) := by
    simp_rw [← Finset.mul_sum, finite_signal_record_mass w l]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hq, mul_one]
  refine ⟨hm, ?_⟩
  rw [hm, Finset.prod_div_distrib]
  have hprod : (∏ i, ∑ a, w i a * l i a) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun i _ => hL i))
  field_simp [hH, hS, hprod]

/-- A normalized posterior remains normalized after revealing its selected
coordinate and conditioning fresh independent signals. -/
theorem updated_frontier_mass_one {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)]
    (q : R → ℝ) (w l : ∀ i, A i → ℝ)
    (hq : ∑ r, q r = 1) (hL : ∀ i, 0 < ∑ a, w i a * l i a) :
    (∑ r : R, ∑ x : ∀ i, A i,
      q r * ∏ i, (w i (x i) * l i (x i)) / (∑ a, w i a * l i a)) = 1 := by
  have hn := finite_product_normalized (fun i a => w i a * l i a / (∑ b, w i b * l i b))
      (fun i => by rw [← Finset.sum_div, div_self (ne_of_gt (hL i))])
  simp_rw [← Finset.mul_sum, hn, mul_one]
  exact hq

end
end ViramelisIII
