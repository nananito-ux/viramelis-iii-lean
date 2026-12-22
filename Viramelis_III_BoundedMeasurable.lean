module
public import Viramelis_III_BoundedMartingale
public import Viramelis_III_SquareLimits

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace ViramelisIII

/-- Bounded measurable increments make the auxiliary square and product
integrability hypotheses automatic. -/
theorem bounded_measurable_centered_strong_law {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω)
    (hF : ∀ n, F n ≤ m0) (s d : ℕ → Ω → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hzero : ∀ᵐ ω ∂μ, s 0 ω = 0)
    (hsucc : ∀ n : ℕ, ∀ᵐ ω ∂μ, s (n+1) ω = s n ω + d n ω)
    (hsmeas : ∀ n, StronglyMeasurable[F n] (s n))
    (hdmeas : ∀ n, StronglyMeasurable (d n))
    (hc : ∀ n, μ[d n | F n] =ᵐ[μ] 0)
    (hb : ∀ᵐ ω ∂μ, ∀ n : ℕ, |d n ω| ≤ B) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => s n ω / (n : ℝ)) atTop (𝓝 0) := by
  have hsmeas' : ∀ n, StronglyMeasurable (s n) := fun n => (hsmeas n).mono (hF n)
  have hsb : ∀ᵐ ω ∂μ, ∀ n : ℕ, |s n ω| ≤ B * n := by
    filter_upwards [hzero, ae_all_iff.2 hsucc, hb] with ω hz hr hbd
    intro n
    have hh := bounded_increments_interval (fun k => s k ω) B
      (fun k => by simpa [hr k] using hbd k) 0 n (Nat.zero_le n)
    simpa [hz] using hh
  apply bounded_centered_strong_law μ F hF s d B hB hzero hsucc hsmeas
  · intro n
    apply Integrable.of_bound (hdmeas n).aestronglyMeasurable B
    filter_upwards [hb] with ω hω
    simpa [Real.norm_eq_abs] using hω n
  · intro n
    apply Integrable.of_bound ((hsmeas' n).pow 2).aestronglyMeasurable ((B*n)^2)
    filter_upwards [hsb] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (s n ω)) (hω n) 2
  · intro n
    apply Integrable.of_bound ((hdmeas n).pow 2).aestronglyMeasurable (B^2)
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (d n ω)) (hω n) 2
  · intro n
    apply Integrable.of_bound ((hsmeas' n).mul (hdmeas n)).aestronglyMeasurable ((B*n)*B)
    filter_upwards [hsb, hb] with ω hω hdω
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul (hω n) (hdω n) (abs_nonneg _) (by positivity)
  · exact hc
  · exact hb

end ViramelisIII
