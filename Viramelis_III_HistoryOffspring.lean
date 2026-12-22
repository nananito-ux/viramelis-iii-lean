module
public import Viramelis_III_HistoryConditional

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

/-- A finite outcome law inside each countable history cell entails the
conditional-mean identity, including cells of measure zero. -/
theorem history_offspring_centered {Ω H Z A : Type*} [m0 : MeasurableSpace Ω]
    [Countable H] [Fintype A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : Ω → H)
    (hm : MeasurableSpace.comap hist ⊤ ≤ m0)
    (out : Ω → A) (hout : ∀ a : A, MeasurableSet {ω | out ω = a})
    (pick : H → Z) (p : Z → A → ℝ) (offspring : A → Z → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1) (j : Z)
    (hlaw : ∀ h a, μ.real {ω | hist ω = h ∧ out ω = a} =
      μ.real {ω | hist ω = h} * p (pick h) a)
    (hint : Integrable (fun ω => offspring (out ω) j -
      meanOffspring p offspring (pick (hist ω)) j) μ) :
    μ[(fun ω => offspring (out ω) j - meanOffspring p offspring (pick (hist ω)) j) |
      MeasurableSpace.comap hist ⊤] =ᵐ[μ] 0 := by
  apply history_condExp_zero μ hist hm _ hint
  intro h
  let S : A → Set Ω := fun a => {ω | hist ω = h ∧ out ω = a}
  have hset : {ω | hist ω = h} = ⋃ a, S a := by
    ext ω
    simp [S]
  have hmh : MeasurableSet {ω | hist ω = h} := by
    apply hm
    exact MeasurableSpace.measurableSet_comap.mpr ⟨{h}, trivial, rfl⟩
  have hms : ∀ a, MeasurableSet (S a) := fun a => hmh.inter (hout a)
  have hdis : Pairwise (fun a b => Disjoint (S a) (S b)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro ω ha hb
    exact hab (ha.2.symm.trans hb.2)
  rw [hset, integral_iUnion_fintype hms hdis (fun _ => hint.integrableOn)]
  calc
    _ = ∑ a : A, μ.real {ω | hist ω = h} *
        (p (pick h) a * (offspring a j - meanOffspring p offspring (pick h) j)) := by
      apply Finset.sum_congr rfl
      intro a _
      have hc : Set.EqOn (fun ω => offspring (out ω) j -
          meanOffspring p offspring (pick (hist ω)) j)
          (fun _ => offspring a j - meanOffspring p offspring (pick h) j) (S a) := by
        intro ω hω
        simp only [hω.1, hω.2]
      rw [setIntegral_congr_fun (hms a) hc, setIntegral_const, smul_eq_mul]
      change μ.real {ω | hist ω = h ∧ out ω = a} * _ = _
      rw [hlaw]
      ring
    _ = 0 := by
      rw [← Finset.mul_sum, centered_offspring_mean_zero p offspring hp (pick h) j, mul_zero]

end
end ViramelisIII
