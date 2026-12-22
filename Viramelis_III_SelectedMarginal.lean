module
public import Viramelis_III_FrontierUpdate

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

/-- Selection determined by an observed history does not change the
conditional law of the selected hidden offspring coordinate.
This exact marginal lemma uses a product law for the full frontier. -/
theorem finite_selected_marginal {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (w : I → A → ℝ)
    (hw : ∀ i, ∑ a, w i a = 1) (k : I) (a : A) :
    (∑ x : I → A, if x k = a then ∏ i, w i (x i) else 0) = w k a := by
  let v : I → A → ℝ := fun i b => if i = k ∧ b ≠ a then 0 else w i b
  have he (x : I → A) :
      (if x k = a then ∏ i, w i (x i) else 0) = ∏ i, v i (x i) := by
    by_cases h : x k = a
    · simp only [h, ite_true]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = k
      · subst i; simp [v, h]
      · simp [v, hi]
    · simp only [h, ite_false]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [v, h])
  simp_rw [he]
  rw [← Fintype.prod_sum]
  have hv (i : I) : (∑ b, v i b) = if i = k then w k a else 1 := by
    by_cases hi : i = k
    · subst i
      simp only [v, true_and, ite_true]
      have hsum : (∑ b : A, if b ≠ a then 0 else w k b) = w k a := by
        simp [ite_not]
      exact hsum
    · simp [v, hi, hw]
  simp_rw [hv]
  simp

end
end ViramelisIII
