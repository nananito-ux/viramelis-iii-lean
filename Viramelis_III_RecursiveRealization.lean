module
public import Viramelis_III_RecursiveHistoryMass
public import Viramelis_III_SelectedHistoryLaw

@[expose] public section
open MeasureTheory
open scoped BigOperators
namespace ViramelisIII
noncomputable section

variable {A S : Type} {I R J : ℕ → Type}
variable [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
variable [∀ n, Fintype (R n)] [∀ n, Fintype (J n)] [Fintype A]

/-- Every realization of the recursive finite joint masses has precisely
the corresponding history marginal. No positive-probability restriction
on histories is needed. -/
theorem realized_history_marginal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : FrontierKernel A S I R J)
    (hi : ∀ i, ∑ a, K.initial i a = 1) (hd : ∑ a, K.default a = 1)
    (hk : ∀ n h a j s b, 0 ≤ K.fresh n h a j s b)
    (n : ℕ) (hist : Ω → FrontierTrace A S J n) (hidden : Ω → I n → A)
    (hmeas : ∀ h x, MeasurableSet {ω | hist ω = h ∧ hidden ω = x})
    (hlaw : ∀ h x, μ.real {ω | hist ω = h ∧ hidden ω = x} =
      recursiveJointMass K n h x) (h : FrontierTrace A S J n) :
    μ.real {ω | hist ω = h} = recursiveHistoryMass K n h := by
  classical
  let T : (I n → A) → Set Ω := fun x => {ω | hist ω = h ∧ hidden ω = x}
  have he : {ω | hist ω = h} = ⋃ x, T x := by
    ext ω
    simp [T]
  have hdis : Pairwise (fun a b => Disjoint (T a) (T b)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro ω ha hb
    exact hab (ha.2.symm.trans hb.2)
  rw [he, measureReal_iUnion_fintype hdis (hmeas h)]
  simp_rw [T, hlaw]
  exact recursive_history_marginal K hi hd hk n h

/-- On a realization of the recursive joint experiment, the selected
outcome has the precise history-cell distribution of its current
posterior weight. -/
theorem realized_recursive_selected_law {Ω : Type*} [MeasurableSpace Ω]
    [DecidableEq A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : FrontierKernel A S I R J)
    (hi : ∀ i, ∑ a, K.initial i a = 1) (hd : ∑ a, K.default a = 1)
    (hk : ∀ n h a j s b, 0 ≤ K.fresh n h a j s b)
    (n : ℕ) (hist : Ω → FrontierTrace A S J n) (hidden : Ω → I n → A)
    (hmeas : ∀ h x, MeasurableSet {ω | hist ω = h ∧ hidden ω = x})
    (hlaw : ∀ h x, μ.real {ω | hist ω = h ∧ hidden ω = x} =
      recursiveJointMass K n h x) (h : FrontierTrace A S J n) (a : A) :
    μ.real {ω | hist ω = h ∧ hidden ω ((K.split n h).symm none) = a} =
      μ.real {ω | hist ω = h} *
        recursiveWeights K n h ((K.split n h).symm none) a := by
  apply history_selected_law μ hist hidden (fun h => (K.split n h).symm none)
    (recursiveWeights K n) hmeas (recursive_weights_normalized K hi hd n) _ h a
  intro h' x
  rw [hlaw, realized_history_marginal μ K hi hd hk n hist hidden hmeas hlaw,
    recursive_frontier_product K hk]

end
end ViramelisIII
