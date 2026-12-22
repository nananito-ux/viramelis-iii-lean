module
public import Viramelis_III_SquareLimits
public import Mathlib.Probability.BorelCantelli

@[expose] public section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace ViramelisIII

/-- Borel-Cantelli on the square subsequence, followed by deterministic interpolation.
The supplied summability hypothesis will follow from the martingale second-moment bound. -/
theorem ae_square_limit_of_summable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : ℕ → Ω → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hstep : ∀ᵐ ω ∂μ, ∀ n : ℕ, |s (n+1) ω - s n ω| ≤ B)
    (hsum : ∀ m : ℕ, (∑' k : ℕ, μ {ω | (1 : ℝ) / ((m : ℝ)+1) ≤
          |s (k*k) ω / ((k*k : ℕ) : ℝ)|}) ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => s n ω / (n : ℝ)) atTop (𝓝 0) := by
  have hall : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ k : ℕ in atTop,
      ω ∉ {ω | (1 : ℝ) / ((m : ℝ)+1) ≤ |s (k*k) ω / ((k*k : ℕ) : ℝ)|} :=
    ae_all_iff.2 (fun m => ae_eventually_notMem (hsum m))
  filter_upwards [hstep, hall] with ω hω hω'
  apply square_subsequence_limit (fun n => s n ω) B hB hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1/ε)
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsmall : (1 : ℝ) / ((m : ℝ)+1) < ε := by
    apply (div_lt_iff₀ hmpos).mpr
    have hh := (div_lt_iff₀ hε).mp hm
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω' m)
  refine ⟨N, fun n hn => ?_⟩
  have hh := hN n hn
  change ¬ (1 : ℝ) / ((m : ℝ)+1) ≤ |s (n*n) ω / ((n*n : ℕ) : ℝ)| at hh
  rw [Real.dist_eq, sub_zero]
  exact lt_trans (lt_of_not_ge hh) hsmall

end ViramelisIII
