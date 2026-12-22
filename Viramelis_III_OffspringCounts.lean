module
public import Viramelis_III_StateLimits
public import Viramelis_III_FrontierProduct
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

/-- State-indexed expected offspring counts. -/
def meanOffspring {Z A : Type*} [Fintype A] (p : Z → A → ℝ)
    (offspring : A → Z → ℝ) (i j : Z) : ℝ :=
  ∑ a, p i a * offspring a j

theorem centered_offspring_mean_zero {Z A : Type*} [Fintype A]
    (p : Z → A → ℝ) (offspring : A → Z → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1) (i j : Z) :
    (∑ a, p i a * (offspring a j - meanOffspring p offspring i j)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, meanOffspring]
  rw [← Finset.sum_mul, hp i, one_mul, sub_self]

/-- Number of processed vertices of a state, expressed as a sum of indicator weights. -/
def processedRow {Z : Type*} [DecidableEq Z] (pick : ℕ → Z) (n : ℕ) (z : Z) : ℝ :=
  ∑ t ∈ Finset.range n, if pick t = z then 1 else 0

/-- Adding the conditional expected offspring vectors in exploration order
is exactly the row-vector product of state counts with the mean matrix. -/
theorem sum_selected_means_eq_rowMul {Z : Type*} [Fintype Z] [DecidableEq Z]
    (pick : ℕ → Z) (G : Z → Z → ℝ) (n : ℕ) (j : Z) :
    (∑ t ∈ Finset.range n, G (pick t) j) = rowMul (processedRow pick n) G j := by
  unfold rowMul processedRow
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  simp [ite_mul]

/-- Exact error decomposition for discovered offspring counts. -/
theorem offspring_count_decomposition {Z : Type*} [Fintype Z] [DecidableEq Z]
    (pick : ℕ → Z) (G : Z → Z → ℝ) (actual : ℕ → Z → ℝ) (n : ℕ) (j : Z) :
    (∑ t ∈ Finset.range n, actual t j) =
      rowMul (processedRow pick n) G j +
        (∑ t ∈ Finset.range n, (actual t j - G (pick t) j)) := by
  rw [← sum_selected_means_eq_rowMul, Finset.sum_sub_distrib]
  ring

end
end ViramelisIII
