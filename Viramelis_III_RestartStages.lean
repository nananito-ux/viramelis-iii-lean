module
public import Viramelis_III_RestartStopping
public import Viramelis_III_RecursiveErrorLaw

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace ViramelisIII

/-- Countably many finite-history conditional probability-one assertions
give a single probability-one event for every restart stage. The
condition on each history cell is the form supplied by a restarted urn
strong law after conditioning on its finite history. -/
theorem countable_restart_stages_ae {Ω H : Type*} [MeasurableSpace Ω] [Countable H]
    (μ : Measure Ω) (hist : ℕ → Ω → H) (P : ℕ → Ω → Prop)
    (hcell : ∀ n h, ∀ᵐ ω ∂μ, hist n ω = h → P n ω) :
    ∀ᵐ ω ∂μ, ∀ n, P n ω := by
  apply ae_all_iff.2
  intro n
  have hh : ∀ᵐ ω ∂μ, ∀ h, hist n ω = h → P n ω := ae_all_iff.2 (hcell n)
  exact hh.mono (fun ω hω => hω (hist n ω) rfl)

/-- If each stage is eventually within its strict target on a single
probability-one event, every prescribed finite cutoff is followed by a
finite qualifying hit. This proves a simultaneous stopping-stage
existence statement; constructing the full concatenated policy is
separate. -/
theorem countable_urn_stage_hits {Ω H Z : Type*} [MeasurableSpace Ω]
    [Countable H] [Fintype Z] (μ : Measure Ω) (hist : ℕ → Ω → H)
    (xs : ℕ → Ω → ℕ → Z → ℝ) (ys : ℕ → Z → ℝ) (cutoff : ℕ → Ω → ℕ)
    (hcell : ∀ n h, ∀ᵐ ω ∂μ, hist n ω = h →
      ∀ i, Tendsto (fun t => xs n ω t i) atTop (𝓝 (ys n i))) :
    ∀ᵐ ω ∂μ, ∀ n, ∃ t, cutoff n ω ≤ t ∧
      ∀ i, |xs n ω t i - ys n i| ≤ 1 / ((n : ℝ)+1) := by
  filter_upwards [countable_restart_stages_ae μ hist
    (fun n ω => ∀ i, Tendsto (fun t => xs n ω t i) atTop (𝓝 (ys n i))) hcell] with ω hω
  intro n
  exact finite_target_eventual_hit (xs n ω) (ys n) (1/((n:ℝ)+1)) (by positivity)
    (hω n) (cutoff n ω)

end ViramelisIII
