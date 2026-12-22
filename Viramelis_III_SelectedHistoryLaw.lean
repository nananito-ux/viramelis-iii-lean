module
public import Viramelis_III_SelectedMarginal
public import Viramelis_III_HistoryStrongLaw
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
open MeasureTheory
open scoped BigOperators
namespace ViramelisIII
noncomputable section

/-- A product law on each full hidden-frontier history cell implies the
selected-list law on that cell, even when the selection depends on the
history and zero-mass cells occur. -/
theorem history_selected_law {Ω H I A : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : Ω → H)
    (hidden : Ω → I → A) (pick : H → I) (w : H → I → A → ℝ)
    (hm : ∀ h x, MeasurableSet {ω | hist ω = h ∧ hidden ω = x})
    (hw : ∀ h i, ∑ a, w h i a = 1)
    (hlaw : ∀ h x, μ.real {ω | hist ω = h ∧ hidden ω = x} =
      μ.real {ω | hist ω = h} * ∏ i, w h i (x i)) :
    ∀ h a, μ.real {ω | hist ω = h ∧ hidden ω (pick h) = a} =
      μ.real {ω | hist ω = h} * w h (pick h) a := by
  classical
  intro h a
  let k := pick h
  let S : (I → A) → Set Ω := fun x => if x k = a then
    {ω | hist ω = h ∧ hidden ω = x} else ∅
  have he : {ω | hist ω = h ∧ hidden ω (pick h) = a} = ⋃ x, S x := by
    ext ω
    constructor
    · intro hω
      apply Set.mem_iUnion.mpr
      refine ⟨hidden ω, ?_⟩
      simp [S, k, hω.1, hω.2]
    · intro hω
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hω
      by_cases hxa : x k = a
      · simp only [S, hxa, ite_true, Set.mem_ofPred_eq] at hx
        exact ⟨hx.1, by rw [hx.2]; exact hxa⟩
      · simp [S, hxa] at hx
  have hms : ∀ x, MeasurableSet (S x) := by
    intro x
    unfold S
    split_ifs
    · exact hm h x
    · exact MeasurableSet.empty
  have hd : Pairwise (fun x y => Disjoint (S x) (S y)) := by
    intro x y hxy
    rw [Set.disjoint_left]
    intro ω hx hy
    by_cases hxa : x k = a <;> by_cases hya : y k = a
    · simp only [S, hxa, hya, ite_true, Set.mem_ofPred_eq] at hx hy
      exact hxy (hx.2.symm.trans hy.2)
    · simp [S, hya] at hy
    · simp [S, hxa] at hx
    · simp [S, hxa] at hx
  rw [he, measureReal_iUnion_fintype hd hms]
  have hsum : (∑ x : I → A, μ.real (S x)) = μ.real {ω | hist ω = h} *
      (∑ x : I → A, if x k = a then ∏ i, w h i (x i) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x k = a
    · simp [S, hx, hlaw]
    · simp [S, hx]
  rw [hsum, finite_selected_marginal (w h) (hw h) k a]

end
end ViramelisIII
