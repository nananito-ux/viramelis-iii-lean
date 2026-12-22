module
public import Viramelis_III_HistoryStrongLaw

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

/-- On one probability-one event, every diverging subsequence of an
exploration having the conditional offspring laws has feasible state limits.
No stopping-time property is needed for this necessity direction. -/
theorem stochastic_exploration_necessity {Ω H Z A : Type*} [m0 : MeasurableSpace Ω]
    [Countable H] [Fintype Z] [DecidableEq Z] [Fintype A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hist : ℕ → Ω → H) (out : ℕ → Ω → A)
    (hm : ∀ n, MeasurableSpace.comap (hist n) ⊤ ≤ m0)
    (hout : ∀ n a, MeasurableSet {ω | out n ω = a})
    (pick : H → Z) (p : Z → A → ℝ) (offspring : A → Z → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1)
    (hlaw : ∀ n h a, μ.real {ω | hist n ω = h ∧ out n ω = a} =
      μ.real {ω | hist n ω = h} * p (pick h) a)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n ω j, |offspring (out n ω) j -
      meanOffspring p offspring (pick (hist n ω)) j| ≤ B)
    (hdmeas : ∀ n j, StronglyMeasurable (fun ω => offspring (out n ω) j -
      meanOffspring p offspring (pick (hist n ω)) j))
    (hsmeas : ∀ n j, StronglyMeasurable[MeasurableSpace.comap (hist n) ⊤]
      (fun ω => ∑ t ∈ Finset.range n, (offspring (out t ω) j -
        meanOffspring p offspring (pick (hist t ω)) j)))
    (initial : Z → ℝ)
    (hfront : ∀ᵐ ω ∂μ, ∀ n j, 0 ≤ initial j +
      (∑ t ∈ Finset.range n, offspring (out t ω) j) -
        processedRow (fun t => pick (hist t ω)) n j) :
    ∀ᵐ ω ∂μ, ∀ (τ : ℕ → ℕ) (x : Z → ℝ),
      Tendsto τ atTop atTop →
      (∀ j, Tendsto (fun k => normalizedProcessed (fun t => pick (hist t ω)) (τ k) j)
        atTop (𝓝 (x j))) →
      StateFeasible (meanOffspring p offspring) x := by
  filter_upwards [history_offspring_error_limit μ hist out hm hout pick p offspring hp
      hlaw B hB hb hdmeas hsmeas initial, hfront] with ω he hf
  intro τ x hτ hx
  exact exploration_feasible_subsequence (fun t => pick (hist t ω))
    (meanOffspring p offspring) (fun t => offspring (out t ω)) initial τ hτ x hx he hf

end
end ViramelisIII
