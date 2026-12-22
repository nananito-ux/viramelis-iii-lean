module
public import Viramelis_III_RecursiveRealization
public import Viramelis_III_PhysicalExploration

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

/-- SLLN for empirical offspring counts with countable histories and finite
conditional offspring laws. The cell-law hypothesis, not a built-in axiom,
encodes the stochastic exploration's posterior transition rule. -/
theorem dependent_history_offspring_error_limit {Ω Z A : Type*} {H : ℕ → Type*} [m0 : MeasurableSpace Ω]
    [∀ n, Countable (H n)] [Fintype Z] [Fintype A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hist : ∀ n, Ω → H n) (out : ℕ → Ω → A)
    (hm : ∀ n, MeasurableSpace.comap (hist n) ⊤ ≤ m0)
    (hout : ∀ n a, MeasurableSet {ω | out n ω = a})
    (pick : ∀ n, H n → Z) (p : Z → A → ℝ) (offspring : A → Z → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1)
    (hlaw : ∀ n h a, μ.real {ω | hist n ω = h ∧ out n ω = a} =
      μ.real {ω | hist n ω = h} * p (pick n h) a)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n ω j, |offspring (out n ω) j -
      meanOffspring p offspring (pick n (hist n ω)) j| ≤ B)
    (hdmeas : ∀ n j, StronglyMeasurable (fun ω => offspring (out n ω) j -
      meanOffspring p offspring (pick n (hist n ω)) j))
    (hsmeas : ∀ n j, StronglyMeasurable[MeasurableSpace.comap (hist n) ⊤]
      (fun ω => ∑ t ∈ Finset.range n, (offspring (out t ω) j -
        meanOffspring p offspring (pick t (hist t ω)) j)))
    (initial : Z → ℝ) :
    ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n : ℕ => (initial j + ∑ t ∈ Finset.range n,
      (offspring (out t ω) j - meanOffspring p offspring (pick t (hist t ω)) j)) /
      (n : ℝ)) atTop (𝓝 0) := by
  let d : Z → ℕ → Ω → ℝ := fun j n ω => offspring (out n ω) j -
    meanOffspring p offspring (pick n (hist n ω)) j
  let s : Z → ℕ → Ω → ℝ := fun j n ω => ∑ t ∈ Finset.range n, d j t ω
  have hdint : ∀ j n, Integrable (d j n) μ := by
    intro j n
    apply Integrable.of_bound (hdmeas n j).aestronglyMeasurable B
    exact Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs, d] using hb n ω j)
  have hc : ∀ j n, μ[d j n | MeasurableSpace.comap (hist n) ⊤] =ᵐ[μ] 0 := by
    intro j n
    exact history_offspring_centered μ (hist n) (hm n) (out n) (hout n)
      (pick n) p offspring hp j (hlaw n) (hdint j n)
  have hlim := finite_offspring_strong_law μ (fun n => MeasurableSpace.comap (hist n) ⊤)
    hm s d B hB (fun j => Filter.Eventually.of_forall (fun ω => by simp [s]))
    (fun j n => Filter.Eventually.of_forall (fun ω => by simp [s, Finset.sum_range_succ]))
    (fun j n => hsmeas n j) (fun j n => hdmeas n j) hc
    (fun j => Filter.Eventually.of_forall (fun ω n => hb n ω j))
  filter_upwards [hlim] with ω hω
  intro j
  have hconst : Tendsto (fun n : ℕ => initial j / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [s, d, ← add_div, zero_add] using hconst.add (hω j)

end
end ViramelisIII
