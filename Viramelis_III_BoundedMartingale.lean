module
public import Viramelis_III_LinearMoment
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Martingale.Basic

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace ViramelisIII

/-- An adapted integrable product with a conditionally centered next increment
has zero integral by the pull-out and tower properties. -/
theorem conditional_centered_cross {Ω : Type*} {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ m0)
    (u v : Ω → ℝ)
    (hu : StronglyMeasurable[m] u) (hv : Integrable v μ)
    (huv : Integrable (u * v) μ) (hc : μ[v | m] =ᵐ[μ] 0) :
    (∫ ω, u ω * v ω ∂μ) = 0 := by
  calc
    _ = ∫ ω, (μ[u * v | m]) ω ∂μ := (integral_condExp (f := u * v) hm).symm
    _ = ∫ ω, u ω * (μ[v | m]) ω ∂μ :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hu huv hv)
    _ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae (by filter_upwards [hc] with ω hω; simp [hω])
    _ = 0 := integral_zero Ω ℝ

/-- Strong law for bounded conditionally centered increments in a probability space.
Square and product integrability are explicit hypotheses of this reusable version. -/
theorem bounded_centered_strong_law {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω)
    (hF : ∀ n, F n ≤ m0) (s d : ℕ → Ω → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hzero : ∀ᵐ ω ∂μ, s 0 ω = 0)
    (hsucc : ∀ n : ℕ, ∀ᵐ ω ∂μ, s (n+1) ω = s n ω + d n ω)
    (hsmeas : ∀ n, StronglyMeasurable[F n] (s n))
    (hdint : ∀ n, Integrable (d n) μ)
    (hs : ∀ n, Integrable (fun ω => (s n ω)^2) μ)
    (hd : ∀ n, Integrable (fun ω => (d n ω)^2) μ)
    (hcross : ∀ n, Integrable (fun ω => s n ω * d n ω) μ)
    (hc : ∀ n, μ[d n | F n] =ᵐ[μ] 0)
    (hb : ∀ᵐ ω ∂μ, ∀ n : ℕ, |d n ω| ≤ B) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => s n ω / (n : ℝ)) atTop (𝓝 0) := by
  have horth : ∀ n, (∫ ω, s n ω * d n ω ∂μ) = 0 := fun n =>
    conditional_centered_cross μ (F n) (hF n) (s n) (d n) (hsmeas n) (hdint n) (hcross n) (hc n)
  have hvar : ∀ n, (∫ ω, (d n ω)^2 ∂μ) ≤ B^2 := by
    intro n
    calc
      _ ≤ ∫ _ : Ω, B^2 ∂μ := by
        apply integral_mono_ae (hd n) (integrable_const _)
        filter_upwards [hb] with ω hω
        have hsq := pow_le_pow_left₀ (abs_nonneg (d n ω)) (hω n) 2
        simpa [sq_abs] using hsq
      _ = B^2 := by simp
  have hstep : ∀ᵐ ω ∂μ, ∀ n, |s (n+1) ω - s n ω| ≤ B := by
    filter_upwards [ae_all_iff.2 hsucc, hb] with ω hω hb'
    intro n
    simpa [hω n] using hb' n
  exact ae_sublinear_of_second_moment μ s B (B^2) hB (sq_nonneg _) hstep hs
    (linear_second_moment μ s d (B^2) hzero hsucc hs hd hcross horth hvar)

end ViramelisIII
