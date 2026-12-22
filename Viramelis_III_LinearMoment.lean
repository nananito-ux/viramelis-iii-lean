module
public import Viramelis_III_SquareSecondMoment
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
open Filter MeasureTheory
open scoped Topology
namespace ViramelisIII

/-- Linear growth of the second moment follows by expanding the squared sum.
Cross-term cancellation is the standard martingale-difference property, here explicit. -/
theorem linear_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s d : ℕ → Ω → ℝ) (C : ℝ)
    (hzero : ∀ᵐ ω ∂μ, s 0 ω = 0)
    (hsucc : ∀ n : ℕ, ∀ᵐ ω ∂μ, s (n+1) ω = s n ω + d n ω)
    (hs : ∀ n : ℕ, Integrable (fun ω => (s n ω)^2) μ)
    (hd : ∀ n : ℕ, Integrable (fun ω => (d n ω)^2) μ)
    (hcross : ∀ n : ℕ, Integrable (fun ω => s n ω * d n ω) μ)
    (horth : ∀ n : ℕ, (∫ ω, s n ω * d n ω ∂μ) = 0)
    (hvar : ∀ n : ℕ, (∫ ω, (d n ω)^2 ∂μ) ≤ C) :
    ∀ n : ℕ, (∫ ω, (s n ω)^2 ∂μ) ≤ C * n := by
  intro n
  induction n with
  | zero =>
    have h : (∫ ω, (s 0 ω)^2 ∂μ) = 0 := by
      calc
        _ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae (by filter_upwards [hzero] with ω hω; simp [hω])
        _ = 0 := integral_zero Ω ℝ
    simp [h]
  | succ n ih =>
    have heq : (∫ ω, (s (n+1) ω)^2 ∂μ) =
        ∫ ω, ((s n ω)^2 + 2 * (s n ω * d n ω)) + (d n ω)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hsucc n] with ω hω
      rw [hω]
      ring
    have hsplit := integral_add ((hs n).add ((hcross n).const_mul 2)) (hd n)
    have hsplit' := integral_add (hs n) ((hcross n).const_mul 2)
    simp only [Pi.add_apply] at hsplit hsplit'
    rw [heq, hsplit, hsplit', integral_const_mul, horth n]
    push_cast
    linarith [hvar n]

end ViramelisIII
