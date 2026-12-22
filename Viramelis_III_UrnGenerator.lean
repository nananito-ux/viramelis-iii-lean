module
public import Viramelis_III_StateLimits
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- Add a sufficiently large diagonal shift to the net urn generator. -/
def shiftedGenerator (x : Z → ℝ) (G : Z → Z → ℝ) (c : ℝ) (i j : Z) :=
  generator x G i j + if i = j then c - activity x G i else 0

theorem shifted_generator_nonneg (x : Z → ℝ) (G : Z → Z → ℝ) (c : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, 0 < surplus x G i)
    (hG : ∀ i j, 0 ≤ G i j) (hc : ∀ i, activity x G i ≤ c) :
    ∀ i j, 0 ≤ shiftedGenerator x G c i j := by
  intro i j
  unfold shiftedGenerator generator
  apply add_nonneg
  · exact mul_nonneg (div_nonneg (hx i) (hb i).le) (hG i j)
  · split_ifs
    · exact sub_nonneg.mpr (hc i)
    · exact le_rfl

theorem shifted_generator_eigenrow (x : Z → ℝ) (G : Z → Z → ℝ) (c : ℝ)
    (hb : ∀ i, 0 < surplus x G i) (j : Z) :
    rowMul (surplus x G) (shiftedGenerator x G c) j = (1+c) * surplus x G j := by
  have he : rowMul (surplus x G) (shiftedGenerator x G c) j =
      rowMul (surplus x G) (generator x G) j +
        surplus x G j * (c - activity x G j) := by
    unfold shiftedGenerator rowMul
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [he]
  linarith [net_generator_identity x G hb j]

omit [DecidableEq Z] in
/-- A nonnegative matrix with a strictly positive left eigenrow has
no real right eigenvalue whose modulus exceeds that positive eigenvalue.
The proof is the weighted l1 inequality, independent of any urn theorem. -/
theorem nonnegative_matrix_real_spectral_bound
    (M : Z → Z → ℝ) (b v : Z → ℝ) (r lam : ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hb : ∀ i, 0 < b i)
    (hleft : ∀ j, rowMul b M j = r * b j) (_hr : 0 ≤ r)
    (hright : ∀ i, (∑ j, M i j * v j) = lam * v i)
    (hv : ∃ i, v i ≠ 0) : |lam| ≤ r := by
  let W := ∑ i, b i * |v i|
  have hW : 0 < W := by
    obtain ⟨i, hi⟩ := hv
    have hpos : 0 < b i * |v i| := mul_pos (hb i) (abs_pos.mpr hi)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (fun j _ => mul_nonneg (hb j).le (abs_nonneg _)) (Finset.mem_univ i))
  have hi (i : Z) : |lam| * |v i| ≤ ∑ j, M i j * |v j| := by
    rw [← abs_mul, ← hright i]
    calc
      _ ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (hM i j)]
  have hineq : (∑ i, b i * (|lam| * |v i|)) ≤
      ∑ i, b i * (∑ j, M i j * |v j|) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i) (hb i).le)
  have hlhs : (∑ i, b i * (|lam| * |v i|)) = |lam| * W := by
    unfold W
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hrhs : (∑ i, b i * (∑ j, M i j * |v j|)) = r * W := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold W
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have he : (∑ i, b i * (M i j * |v j|)) = rowMul b M j * |v j| := by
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
