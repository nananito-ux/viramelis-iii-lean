module
public import Viramelis_III_UrnGenerator
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

variable {Z : Type*} [Fintype Z]

/-- The weighted l1 inequality also controls complex eigenvalues. -/
theorem nonnegative_matrix_complex_spectral_bound
    (M : Z → Z → ℝ) (b : Z → ℝ) (v : Z → ℂ) (r : ℝ) (lam : ℂ)
    (hM : ∀ i j, 0 ≤ M i j) (hb : ∀ i, 0 < b i)
    (hleft : ∀ j, rowMul b M j = r * b j)
    (hright : ∀ i, (∑ j, (M i j : ℂ) * v j) = lam * v i)
    (hv : ∃ i, v i ≠ 0) : ‖lam‖ ≤ r := by
  let W := ∑ i, b i * ‖v i‖
  have hW : 0 < W := by
    obtain ⟨i, hi⟩ := hv
    have hpos : 0 < b i * ‖v i‖ := mul_pos (hb i) (norm_pos_iff.mpr hi)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (fun j _ => mul_nonneg (hb j).le (norm_nonneg _)) (Finset.mem_univ i))
  have hi (i : Z) : ‖lam‖ * ‖v i‖ ≤ ∑ j, M i j * ‖v j‖ := by
    rw [← norm_mul, ← hright i]
    calc
      _ ≤ ∑ j, ‖(M i j : ℂ) * v j‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hM i j)]
  have hineq : (∑ i, b i * (‖lam‖ * ‖v i‖)) ≤
      ∑ i, b i * (∑ j, M i j * ‖v j‖) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i) (hb i).le)
  have hlhs : (∑ i, b i * (‖lam‖ * ‖v i‖)) = ‖lam‖ * W := by
    unfold W
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hrhs : (∑ i, b i * (∑ j, M i j * ‖v j‖)) = r * W := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold W
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have he : (∑ i, b i * (M i j * ‖v j‖)) = rowMul b M j * ‖v j‖ := by
      unfold rowMul
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he, hleft j]
    ring
  rw [hlhs, hrhs] at hineq
  exact le_of_mul_le_mul_right hineq hW

end
end ViramelisIII
