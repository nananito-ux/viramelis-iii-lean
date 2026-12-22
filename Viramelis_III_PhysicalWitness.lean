module
public import Viramelis_III_PhysicalExploration
public import Mathlib.Topology.Sequences

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {Z P : Type*} [Fintype Z] [DecidableEq Z]

/-- Every subsequence of normalized processed rows with diverging times
has a further convergent state subsequence in the finite cube. -/
theorem processed_state_subsequence (pick : ℕ → Z) (τ : ℕ → ℕ)
    (hτ : Tendsto τ atTop atTop) :
    ∃ (x : Z → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ j, Tendsto (fun n => normalizedProcessed pick (τ (φ n)) j) atTop (𝓝 (x j)) := by
  let C : Set (Z → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
  have hc : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hev : ∀ᶠ k in atTop, normalizedProcessed pick (τ k) ∈ C := by
    filter_upwards [hτ.eventually (eventually_gt_atTop 0)] with k hk
    have hs := normalizedProcessed_simplex pick hk
    intro j _
    refine ⟨hs.1 j, ?_⟩
    rw [← hs.2]
    exact Finset.single_le_sum (fun i _ => hs.1 i) (Finset.mem_univ j)
  obtain ⟨x, _, φ, hφ, hlim⟩ := hc.tendsto_subseq' hev.frequently
  refine ⟨x,φ,hφ,?_⟩
  intro j
  exact ((continuous_apply j).continuousAt.tendsto).comp hlim

/-- A physical stable limit need not have an existing state limit on the
given snapshots. The finite compactness argument extracts a state witness
that satisfies the feasible row and exact stability constraints. -/
theorem physical_limit_has_state_witness (pick : ℕ → Z) (G : Z → Z → ℝ)
    (actual : ℕ → Z → ℝ) (initial : Z → ℝ) (L : Z → P → ℝ)
    (τ : ℕ → ℕ) (hτ : Tendsto τ atTop atTop) (y : P → ℝ)
    (he : ∀ j, Tendsto (fun n => (initial j + ∑ t ∈ Finset.range n,
        (actual t j - G (pick t) j)) / (n : ℝ)) atTop (𝓝 0))
    (hfront : ∀ n j, 0 ≤ expandedCounts actual initial n j - processedRow pick n j)
    (hy : ∀ j, Tendsto (fun k => project (normalizedProcessed pick (τ k)) L j) atTop (𝓝 (y j)))
    (hs : ∀ j, Tendsto (fun k => project (expandedCounts actual initial (τ k)) L j /
      total (expandedCounts actual initial (τ k)) -
        project (normalizedProcessed pick (τ k)) L j) atTop (𝓝 0)) :
    ∃ x : Z → ℝ, StateFeasible G x ∧ (∀ j, project x L j = y j) ∧
      ∀ j, project (rowMul x G) L j = total (rowMul x G) * project x L j := by
  obtain ⟨x,φ,hφ,hx⟩ := processed_state_subsequence pick τ hτ
  have hφt := hφ.tendsto_atTop
  have hτφ := hτ.comp hφt
  have hfeas := exploration_feasible_subsequence pick G actual initial (τ ∘ φ) hτφ x hx he hfront
  have hstable := (exploration_physical_stability pick G actual initial L (τ ∘ φ)
    hτφ x hx he hfront).mp (fun j => (hs j).comp hφt)
  refine ⟨x,hfeas,?_,hstable⟩
  intro j
  exact tendsto_nhds_unique (project_limit L atTop _ x hx j) ((hy j).comp hφt)

end
end ViramelisIII
