module
public import Viramelis_III_BoundedMeasurable
public import Viramelis_III_OffspringCounts
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

theorem processedRow_total (pick : ℕ → Z) (n : ℕ) :
    total (processedRow pick n) = n := by
  unfold total processedRow
  rw [Finset.sum_comm]
  simp

omit [Fintype Z] in
theorem processedRow_nonneg (pick : ℕ → Z) (n : ℕ) (j : Z) :
    0 ≤ processedRow pick n j := by
  unfold processedRow
  apply Finset.sum_nonneg
  intro t ht
  split <;> norm_num

def normalizedProcessed (pick : ℕ → Z) (n : ℕ) (j : Z) : ℝ :=
  processedRow pick n j / (n : ℝ)

theorem normalizedProcessed_simplex (pick : ℕ → Z) {n : ℕ} (hn : 0 < n) :
    Simplex (normalizedProcessed pick n) := by
  refine ⟨fun j => div_nonneg (processedRow_nonneg pick n j) (Nat.cast_nonneg n), ?_⟩
  unfold normalizedProcessed
  rw [← Finset.sum_div]
  change total (processedRow pick n) / (n : ℝ) = 1
  rw [processedRow_total, div_self (by exact_mod_cast (Nat.ne_of_gt hn))]

/-- The nonnegative frontier inventory is the initial stock plus arrivals
minus the count of selected states. Its normalized error is the sum
of centered offspring increments and the initial stock divided by time. -/
theorem frontier_normalized_conservation (pick : ℕ → Z) (G : Z → Z → ℝ)
    (actual : ℕ → Z → ℝ) (initial : Z → ℝ) (n : ℕ) (j : Z) :
    (initial j + (∑ t ∈ Finset.range n, actual t j) - processedRow pick n j) / (n : ℝ) =
      surplus (normalizedProcessed pick n) G j +
        (initial j + ∑ t ∈ Finset.range n, (actual t j - G (pick t) j)) / (n : ℝ) := by
  rw [offspring_count_decomposition]
  have hrow : rowMul (normalizedProcessed pick n) G j =
      rowMul (processedRow pick n) G j / (n : ℝ) := by
    unfold rowMul normalizedProcessed
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold surplus normalizedProcessed
  change _ = rowMul (normalizedProcessed pick n) G j - processedRow pick n j / (n : ℝ) + _
  rw [hrow]
  ring

omit [DecidableEq Z] in
/-- Almost-sure error control in every coordinate, using the same sample path. -/
theorem finite_offspring_strong_law {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω)
    (hF : ∀ n, F n ≤ m0) (s d : Z → ℕ → Ω → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hzero : ∀ j, ∀ᵐ ω ∂μ, s j 0 ω = 0)
    (hsucc : ∀ j n, ∀ᵐ ω ∂μ, s j (n+1) ω = s j n ω + d j n ω)
    (hsmeas : ∀ j n, StronglyMeasurable[F n] (s j n))
    (hdmeas : ∀ j n, StronglyMeasurable (d j n))
    (hc : ∀ j n, μ[d j n | F n] =ᵐ[μ] 0)
    (hb : ∀ j, ∀ᵐ ω ∂μ, ∀ n : ℕ, |d j n ω| ≤ B) :
    ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n : ℕ => s j n ω / (n : ℝ)) atTop (𝓝 0) := by
  exact ae_all_iff.2 (fun j => bounded_measurable_centered_strong_law μ F hF
    (s j) (d j) B hB (hzero j) (hsucc j) (hsmeas j) (hdmeas j) (hc j) (hb j))

/-- The stopping-time subsequence need only diverge pathwise. The limit
of the processed empirical row is then in the paper's feasible polytope. -/
theorem exploration_feasible_subsequence (pick : ℕ → Z) (G : Z → Z → ℝ)
    (actual : ℕ → Z → ℝ) (initial : Z → ℝ)
    (τ : ℕ → ℕ) (hτ : Tendsto τ atTop atTop) (x : Z → ℝ)
    (hx : ∀ j, Tendsto (fun k => normalizedProcessed pick (τ k) j) atTop (𝓝 (x j)))
    (he : ∀ j, Tendsto (fun n => (initial j + ∑ t ∈ Finset.range n,
        (actual t j - G (pick t) j)) / (n : ℝ)) atTop (𝓝 0))
    (hfront : ∀ n j, 0 ≤ initial j + (∑ t ∈ Finset.range n, actual t j) -
       processedRow pick n j) :
    StateFeasible G x := by
  apply feasible_of_frontier_limit G atTop (fun k => normalizedProcessed pick (τ k))
    (fun k j => (initial j + ∑ t ∈ Finset.range (τ k),
        (actual t j - G (pick t) j)) / (τ k : ℝ)) x
  · have hpos : ∀ᶠ k in atTop, 0 < τ k :=
      hτ.eventually (eventually_gt_atTop 0)
    exact hpos.mono (fun k hk => normalizedProcessed_simplex pick hk)
  · exact hx
  · exact fun j => (he j).comp hτ
  · exact Filter.Eventually.of_forall (fun k j => by
      rw [← frontier_normalized_conservation]
      exact div_nonneg (hfront (τ k) j) (Nat.cast_nonneg _))

end
end ViramelisIII
