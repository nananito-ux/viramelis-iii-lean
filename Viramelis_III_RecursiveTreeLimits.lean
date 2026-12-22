module
public import Viramelis_III_RecursiveErrorLaw

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

/-- Exact conservation in a legal exploration of a tree: one selected
vertex is removed and the new child list is added at each step. -/
theorem frontier_count_from_step {Z : Type*} [DecidableEq Z]
    (front : ℕ → Z → ℝ) (pick : ℕ → Z) (actual : ℕ → Z → ℝ)
    (initial : Z → ℝ) (hzero : ∀ j, front 0 j = initial j)
    (hstep : ∀ n j, front (n+1) j = front n j + actual n j -
      (if pick n = j then 1 else 0)) :
    ∀ n j, front n j = expandedCounts actual initial n j - processedRow pick n j := by
  intro n
  induction n with
  | zero =>
    intro j
    simp [expandedCounts, processedRow, hzero]
  | succ n ih =>
    intro j
    rw [hstep, ih]
    unfold expandedCounts processedRow
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    ring

variable {A S Z P : Type} {I R J : ℕ → Type}
variable [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
variable [∀ n, Fintype (R n)] [∀ n, Fintype (J n)]
variable [∀ n, DecidableEq (J n)] [Fintype A] [DecidableEq A] [Fintype S] [Fintype Z] [DecidableEq Z]

/-- Main necessity and stability result on a probability-space realization
of the recursive finite tree experiment. On one probability-one event,
all diverging subsequence limits obey the feasible-state inequality and
the physical stability equation exactly. -/
theorem realized_recursive_tree_limits {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : FrontierKernel A S I R J)
    (hi : ∀ i, ∑ a, K.initial i a = 1) (hd : ∑ a, K.default a = 1)
    (hk : ∀ n h a j s b, 0 ≤ K.fresh n h a j s b)
    (hist : ∀ n, Ω → FrontierTrace A S J n) (hidden : ∀ n, Ω → I n → A)
    (out : ℕ → Ω → A)
    (hm : ∀ n, MeasurableSpace.comap (hist n) ⊤ ≤ m0)
    (hmeas : ∀ n h x, MeasurableSet {ω | hist n ω = h ∧ hidden n ω = x})
    (hlaw : ∀ n h x, μ.real {ω | hist n ω = h ∧ hidden n ω = x} =
      recursiveJointMass K n h x)
    (hprev : ∀ n ω, (hist (n+1) ω).1 = hist n ω)
    (hreveal : ∀ n ω, (hist (n+1) ω).2.1 = out n ω)
    (hout : ∀ n ω, out n ω = hidden n ω ((K.split n (hist n ω)).symm none))
    (pick : ∀ n, FrontierTrace A S J n → Z)
    (p : Z → A → ℝ) (offspring : A → Z → ℝ) (initial : Z → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1)
    (hstate : ∀ n h a, recursiveWeights K n h ((K.split n h).symm none) a = p (pick n h) a)
    (front : Ω → ℕ → Z → ℝ)
    (hzero : ∀ ω j, front ω 0 j = initial j)
    (hstep : ∀ ω n j, front ω (n+1) j = front ω n j + offspring (out n ω) j -
      (if pick n (hist n ω) = j then 1 else 0))
    (hnonneg : ∀ᵐ ω ∂μ, ∀ n j, 0 ≤ front ω n j)
    (L : Z → P → ℝ) :
    ∀ᵐ ω ∂μ, ∀ (τ : ℕ → ℕ) (x : Z → ℝ),
      Tendsto τ atTop atTop →
      (∀ j, Tendsto (fun k => normalizedProcessed (fun t => pick t (hist t ω)) (τ k) j)
        atTop (𝓝 (x j))) →
      StateFeasible (meanOffspring p offspring) x ∧
      ((∀ j, Tendsto (fun k =>
          project (expandedCounts (fun t => offspring (out t ω)) initial (τ k)) L j /
            total (expandedCounts (fun t => offspring (out t ω)) initial (τ k)) -
          project (normalizedProcessed (fun t => pick t (hist t ω)) (τ k)) L j)
          atTop (𝓝 0)) ↔
        (∀ j, project (rowMul x (meanOffspring p offspring)) L j =
          total (rowMul x (meanOffspring p offspring)) * project x L j)) := by
  filter_upwards [realized_recursive_error_law μ K hi hd hk hist hidden out hm hmeas hlaw
    hprev hreveal hout pick p offspring initial hp hstate, hnonneg] with ω he hn
  intro τ x hτ hx
  let pk := fun t => pick t (hist t ω)
  let act := fun t => offspring (out t ω)
  have hc : ∀ n j, 0 ≤ expandedCounts act initial n j - processedRow pk n j := by
    intro n j
    rw [← frontier_count_from_step (front ω) pk act initial (hzero ω) (hstep ω)]
    exact hn n j
  exact ⟨exploration_feasible_subsequence pk (meanOffspring p offspring) act initial τ hτ x hx he hc,
    exploration_physical_stability pk (meanOffspring p offspring) act initial L τ hτ x hx he hc⟩

end
end ViramelisIII
