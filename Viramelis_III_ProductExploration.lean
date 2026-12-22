module
public import Viramelis_III_SelectedHistoryLaw
public import Viramelis_III_StochasticNecessity

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

/-- State limits in an adaptive exploration with a product law for the
hidden frontier on every history cell. The selected list is evaluated at
a history-dependent slot and is not assumed to be independent of the past
unconditionally. Finite slots may be padded by unused dummy vertices. -/
theorem product_frontier_exploration_necessity {Ω H Z A : Type*} {I : ℕ → Type*}
    [m0 : MeasurableSpace Ω] [Countable H] [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : ℕ → Ω → H)
    (hidden : ∀ n, Ω → I n → A) (slot : ∀ n, H → I n) (state : ∀ n, H → I n → Z)
    (pick : H → Z) (hstate : ∀ n h, state n h (slot n h) = pick h)
    (p : Z → A → ℝ) (offspring : A → Z → ℝ)
    (hm : ∀ n, MeasurableSpace.comap (hist n) ⊤ ≤ m0)
    (hhiddenmeas : ∀ n h x, MeasurableSet {ω | hist n ω = h ∧ hidden n ω = x})
    (hp : ∀ i, ∑ a, p i a = 1)
    (hprod : ∀ n h x, μ.real {ω | hist n ω = h ∧ hidden n ω = x} =
      μ.real {ω | hist n ω = h} * ∏ i, p (state n h i) (x i))
    (out : ℕ → Ω → A)
    (hout : ∀ n ω, out n ω = hidden n ω (slot n (hist n ω)))
    (houtmeas : ∀ n a, MeasurableSet {ω | out n ω = a})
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
      (∀ j, Tendsto (fun k => normalizedProcessed (fun t =>
        pick (hist t ω)) (τ k) j) atTop (𝓝 (x j))) →
      StateFeasible (meanOffspring p offspring) x := by
  apply stochastic_exploration_necessity μ hist out hm houtmeas
    pick p offspring hp _ B hB hb hdmeas hsmeas initial hfront
  intro n h a
  have he : {ω | hist n ω = h ∧ out n ω = a} =
      {ω | hist n ω = h ∧ hidden n ω (slot n h) = a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hout n ω]
    exact ⟨fun hω => ⟨hω.1, by simpa only [hω.1] using hω.2⟩,
      fun hω => ⟨hω.1, by simpa only [hω.1] using hω.2⟩⟩
  rw [he]
  rw [← hstate n h]
  exact history_selected_law μ (hist n) (hidden n) (slot n) (fun h i => p (state n h i))
    (hhiddenmeas n) (fun h i => hp (state n h i)) (hprod n) h a

end
end ViramelisIII
