module
public import Viramelis_III_StochasticNecessity

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {Z P : Type*} [Fintype Z] [DecidableEq Z]

def expandedCounts (actual : ℕ → Z → ℝ) (initial : Z → ℝ) (n : ℕ) (j : Z) :=
  initial j + ∑ t ∈ Finset.range n, actual t j

theorem normalized_expansion_identity (pick : ℕ → Z) (G : Z → Z → ℝ)
    (actual : ℕ → Z → ℝ) (initial : Z → ℝ) (n : ℕ) (j : Z) :
    expandedCounts actual initial n j / (n : ℝ) =
      rowMul (normalizedProcessed pick n) G j +
        (initial j + ∑ t ∈ Finset.range n, (actual t j - G (pick t) j)) / (n : ℝ) := by
  unfold expandedCounts
  rw [offspring_count_decomposition]
  have hrow : rowMul (normalizedProcessed pick n) G j =
      rowMul (processedRow pick n) G j / (n : ℝ) := by
    unfold rowMul normalizedProcessed
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hrow]
  ring

omit [DecidableEq Z] in
/-- Normalizing every coordinate by the same nonzero scalar does not
change the normalized physical projection. -/
theorem physical_projection_scale (x : Z → ℝ) (L : Z → P → ℝ)
    (c : ℝ) (hc : c ≠ 0) (j : P) :
    project (fun i => x i / c) L j / total (fun i => x i / c) =
      project x L j / total x := by
  have hp : project (fun i => x i / c) L j = project x L j / c := by
    unfold project
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ht : total (fun i => x i / c) = total x / c := by
    unfold total
    rw [Finset.sum_div]
  rw [hp, ht]
  by_cases hz : total x = 0
  · simp [hz]
  · field_simp [hc, hz]

/-- On every path satisfying the offspring error law, any diverging
subsequence with a state limit has its discovered physical projection
converging to the paper's normalized matrix expression. -/
theorem exploration_physical_limit (pick : ℕ → Z) (G : Z → Z → ℝ)
    (actual : ℕ → Z → ℝ) (initial : Z → ℝ) (L : Z → P → ℝ)
    (τ : ℕ → ℕ) (hτ : Tendsto τ atTop atTop) (x : Z → ℝ)
    (hx : ∀ j, Tendsto (fun k => normalizedProcessed pick (τ k) j) atTop (𝓝 (x j)))
    (he : ∀ j, Tendsto (fun n => (initial j + ∑ t ∈ Finset.range n,
        (actual t j - G (pick t) j)) / (n : ℝ)) atTop (𝓝 0))
    (hfront : ∀ n j, 0 ≤ expandedCounts actual initial n j - processedRow pick n j) (j : P) :
    Tendsto (fun k => project (expandedCounts actual initial (τ k)) L j /
      total (expandedCounts actual initial (τ k))) atTop
      (𝓝 (project (rowMul x G) L j / total (rowMul x G))) := by
  have hf := exploration_feasible_subsequence pick G actual initial τ hτ x hx he hfront
  have hlim := expansion_project_limit G L atTop
    (fun k => normalizedProcessed pick (τ k))
    (fun k j => (initial j + ∑ t ∈ Finset.range (τ k),
      (actual t j - G (pick t) j)) / (τ k : ℝ)) x hx (fun i => (he i).comp hτ) hf j
  apply hlim.congr'
  filter_upwards [hτ.eventually (eventually_gt_atTop 0)] with k hk
  have heq : (fun i => rowMul (normalizedProcessed pick (τ k)) G i +
      (initial i + ∑ t ∈ Finset.range (τ k), (actual t i - G (pick t) i)) / (τ k : ℝ)) =
      (fun i => expandedCounts actual initial (τ k) i / (τ k : ℝ)) := by
    funext i
    exact (normalized_expansion_identity pick G actual initial (τ k) i).symm
  rw [heq]
  exact physical_projection_scale (expandedCounts actual initial (τ k)) L (τ k)
    (by exact_mod_cast (Nat.ne_of_gt hk)) j

/-- The state limit is physically stable if and only if its projection
satisfies xGL=(xG1)xL (coordinate form), on every path with the
offspring error law and a nonnegative frontier. -/
theorem exploration_physical_stability (pick : ℕ → Z) (G : Z → Z → ℝ)
    (actual : ℕ → Z → ℝ) (initial : Z → ℝ) (L : Z → P → ℝ)
    (τ : ℕ → ℕ) (hτ : Tendsto τ atTop atTop) (x : Z → ℝ)
    (hx : ∀ j, Tendsto (fun k => normalizedProcessed pick (τ k) j) atTop (𝓝 (x j)))
    (he : ∀ j, Tendsto (fun n => (initial j + ∑ t ∈ Finset.range n,
        (actual t j - G (pick t) j)) / (n : ℝ)) atTop (𝓝 0))
    (hfront : ∀ n j, 0 ≤ expandedCounts actual initial n j - processedRow pick n j) :
    (∀ j, Tendsto (fun k => project (expandedCounts actual initial (τ k)) L j /
      total (expandedCounts actual initial (τ k)) -
        project (normalizedProcessed pick (τ k)) L j) atTop (𝓝 0)) ↔
      (∀ j, project (rowMul x G) L j = total (rowMul x G) * project x L j) := by
  have hf := exploration_feasible_subsequence pick G actual initial τ hτ x hx he hfront
  have hpos : 0 < total (rowMul x G) :=
    lt_of_lt_of_le zero_lt_one (expansion_mass_ge_one G x hf)
  have hlim (j : P) := (exploration_physical_limit pick G actual initial L τ hτ x hx he hfront j).sub
    (project_limit L atTop _ x hx j)
  constructor
  · intro hs j
    have hz := tendsto_nhds_unique (hlim j) (hs j)
    have hh := sub_eq_zero.mp hz
    rw [div_eq_iff (ne_of_gt hpos)] at hh
    simpa only [mul_comm] using hh
  · intro hs j
    have heq : project (rowMul x G) L j / total (rowMul x G) = project x L j := by
      rw [div_eq_iff (ne_of_gt hpos), mul_comm]
      exact hs j
    simpa only [heq, sub_self] using hlim j

end
end ViramelisIII
