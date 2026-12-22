module
public import Viramelis_III_UrnComplex
public import Mathlib.Logic.Relation

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

variable {Z : Type*} [Fintype Z] [Nonempty Z]

/-- Irreducible nonnegative matrices have a unique left eigenrow at the
eigenvalue of a positive left eigenrow, up to scale. Reachability is
expressed as the reflexive-transitive closure of positive entries. -/
theorem positive_eigenrow_unique_up_to_scale
    (M : Z → Z → ℝ) (b v : Z → ℝ) (r : ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hb : ∀ i, 0 < b i)
    (hleft : ∀ j, rowMul b M j = r * b j)
    (hv : ∀ j, rowMul v M j = r * v j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < M i j) i j) :
    ∃ c : ℝ, ∀ i, v i = c * b i := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => v i / b i) Finset.univ_nonempty
  let c := v k / b k
  let d : Z → ℝ := fun i => c*b i - v i
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    exact sub_nonneg.mpr ((div_le_iff₀ (hb i)).mp (hk i (Finset.mem_univ _)))
  have hdk : d k = 0 := by
    dsimp [d, c]
    field_simp [ne_of_gt (hb k)]; ring
  have hde : ∀ j, rowMul d M j = r*d j := by
    intro j
    have hh : rowMul d M j = c*rowMul b M j - rowMul v M j := by
      unfold rowMul d
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hh, hleft, hv]
    unfold d
    ring
  have hstep : ∀ i j, 0 < M i j → d j = 0 → d i = 0 := by
    intro i j hij hj
    have hsum : (∑ l, d l * M l j) = 0 := by
      change rowMul d M j = 0
      rw [hde, hj, mul_zero]
    have hle : d i * M i j ≤ ∑ l, d l * M l j :=
      Finset.single_le_sum (fun l _ => mul_nonneg (hd l) (hM l j)) (Finset.mem_univ _)
    rw [hsum] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_left hle hij) (hd i)
  have hall (i : Z) : d i = 0 := by
    exact (hconn i k).head_induction_on (motive := fun a _ => d a = 0) hdk
      (fun h _ hzero => hstep _ _ h hzero)
  exact ⟨c, fun i => by have hi := hall i; dsimp [d] at hi; linarith⟩

end
end ViramelisIII
