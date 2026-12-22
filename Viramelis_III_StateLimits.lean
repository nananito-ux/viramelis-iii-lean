module
public import Viramelis_III_StateBalance
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section
variable {Z I T : Type*} [Fintype Z]

def project (x : Z → ℝ) (L : Z → I → ℝ) (j : I) := ∑ i, x i * L i j

def total (x : Z → ℝ) := ∑ i, x i

/-- Finite row-vector multiplication preserves coordinatewise convergence. -/
theorem rowMul_limit (G : Z → Z → ℝ) (f : Filter T) (xs : T → Z → ℝ) (x : Z → ℝ)
    (hx : ∀ i, Tendsto (fun n => xs n i) f (𝓝 (x i))) (j : Z) :
    Tendsto (fun n => rowMul (xs n) G j) f (𝓝 (rowMul x G j)) := by
  unfold rowMul
  exact tendsto_finsetSum _ (fun i _ => (hx i).mul_const (G i j))

theorem project_limit (L : Z → I → ℝ) (f : Filter T) (xs : T → Z → ℝ) (x : Z → ℝ)
    (hx : ∀ i, Tendsto (fun n => xs n i) f (𝓝 (x i))) (j : I) :
    Tendsto (fun n => project (xs n) L j) f (𝓝 (project x L j)) := by
  unfold project
  exact tendsto_finsetSum _ (fun i _ => (hx i).mul_const (L i j))

theorem total_limit (f : Filter T) (xs : T → Z → ℝ) (x : Z → ℝ)
    (hx : ∀ i, Tendsto (fun n => xs n i) f (𝓝 (x i))) :
    Tendsto (fun n => total (xs n)) f (𝓝 (total x)) := by
  unfold total
  exact tendsto_finsetSum _ (fun i _ => hx i)

/-- A pathwise limit of normalized processed rows is feasible whenever the normalized
    nonnegative frontier is row surplus plus an error tending to zero. -/
theorem feasible_of_frontier_limit (G : Z → Z → ℝ) (f : Filter T) [NeBot f]
    (xs e : T → Z → ℝ) (x : Z → ℝ)
    (hs : ∀ᶠ n in f, Simplex (xs n))
    (hx : ∀ i, Tendsto (fun n => xs n i) f (𝓝 (x i)))
    (he : ∀ i, Tendsto (fun n => e n i) f (𝓝 0))
    (hb : ∀ᶠ n in f, ∀ j, 0 ≤ surplus (xs n) G j + e n j) :
    StateFeasible G x := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    exact ge_of_tendsto (hx j) (hs.mono fun n hn => hn.1 j)
  · have ht := total_limit f xs x hx
    have ht' : Tendsto (fun n => total (xs n)) f (𝓝 1) :=
      tendsto_const_nhds.congr' (hs.mono fun n hn => hn.2.symm)
    exact tendsto_nhds_unique ht ht'
  · intro j
    have ht : Tendsto (fun n => surplus (xs n) G j + e n j) f (𝓝 (surplus x G j)) := by
      simpa only [surplus, add_zero] using ((rowMul_limit G f xs x hx j).sub (hx j)).add (he j)
    exact sub_nonneg.mp (ge_of_tendsto ht (hb.mono fun n hn => hn j))

/-- Feasibility guarantees positive total mean expansion. -/
theorem expansion_mass_ge_one (G : Z → Z → ℝ) (x : Z → ℝ)
    (hx : StateFeasible G x) : 1 ≤ total (rowMul x G) := by
  unfold total
  rw [← hx.1.2]
  exact Finset.sum_le_sum (fun j _ => hx.2 j)

/-- If the expansion counts satisfy (1), their normalized physical projection has
    exactly the limit claimed in Theorem 3.1. -/
theorem expansion_project_limit (G : Z → Z → ℝ) (L : Z → I → ℝ)
    (f : Filter T) (xs es : T → Z → ℝ) (x : Z → ℝ)
    (hx : ∀ i, Tendsto (fun n => xs n i) f (𝓝 (x i)))
    (he : ∀ i, Tendsto (fun n => es n i) f (𝓝 0)) (hf : StateFeasible G x) (j : I) :
    Tendsto (fun n => project (fun i => rowMul (xs n) G i + es n i) L j /
        total (fun i => rowMul (xs n) G i + es n i)) f
        (𝓝 (project (rowMul x G) L j / total (rowMul x G))) := by
  have hy : ∀ i, Tendsto (fun n => rowMul (xs n) G i + es n i) f (𝓝 (rowMul x G i)) := by
    intro i
    simpa only [add_zero] using (rowMul_limit G f xs x hx i).add (he i)
  have hpos : 0 < total (rowMul x G) := lt_of_lt_of_le zero_lt_one (expansion_mass_ge_one G x hf)
  exact (project_limit L f _ _ hy j).div (total_limit f _ _ hy) (ne_of_gt hpos)

/-- With the path and expansion limits of (1), vanishing physical stability residual
    is equivalent to the paper's exact nonlinear projection equation. -/
theorem stable_projection_iff (G : Z → Z → ℝ) (L : Z → I → ℝ)
    (f : Filter T) [NeBot f] (xs es : T → Z → ℝ) (x : Z → ℝ)
    (hx : ∀ i, Tendsto (fun n => xs n i) f (𝓝 (x i)))
    (he : ∀ i, Tendsto (fun n => es n i) f (𝓝 0)) (hf : StateFeasible G x) :
    (∀ j, Tendsto (fun n => project (fun i => rowMul (xs n) G i + es n i) L j /
        total (fun i => rowMul (xs n) G i + es n i) - project (xs n) L j) f (𝓝 0)) ↔
    (∀ j, project (rowMul x G) L j = total (rowMul x G) * project x L j) := by
  have hpos : 0 < total (rowMul x G) := lt_of_lt_of_le zero_lt_one (expansion_mass_ge_one G x hf)
  have hlim (j : I) := (expansion_project_limit G L f xs es x hx he hf j).sub (project_limit L f xs x hx j)
  constructor
  · intro hs j
    have hz := tendsto_nhds_unique (hlim j) (hs j)
    have heq : project (rowMul x G) L j / total (rowMul x G) = project x L j := sub_eq_zero.mp hz
    rw [div_eq_iff (ne_of_gt hpos)] at heq
    simpa only [mul_comm] using heq
  · intro hs j
    have heq : project (rowMul x G) L j / total (rowMul x G) = project x L j := by
      rw [div_eq_iff (ne_of_gt hpos), mul_comm]
      exact hs j
    simpa only [heq, sub_self] using hlim j

end
end ViramelisIII
