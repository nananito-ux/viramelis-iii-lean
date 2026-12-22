module
public import Viramelis_III_SquareBorelCantelli
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace ViramelisIII

/-- Chebyshev plus the quadratic-time subsequence turns a linear second moment
bound into summable failure probabilities. -/
theorem square_deviations_summable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : ℕ → Ω → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (hint : ∀ n : ℕ, Integrable (fun ω => (s n ω)^2) μ)
    (hmoment : ∀ n : ℕ, (∫ ω, (s n ω)^2 ∂μ) ≤ C * n)
    (δ : ℝ) (hδ : 0 < δ) :
    (∑' k : ℕ, μ {ω | δ ≤ |s (k*k) ω / ((k*k : ℕ) : ℝ)|}) ≠ ⊤ := by
  let f : ℕ → ℝ := fun k => C / δ^2 * (1 / (k : ℝ)^2)
  have hf : Summable f := by
    exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left _
  apply ne_top_of_le_ne_top hf.tsum_ofReal_ne_top
  apply tsum_le_tsum
  intro k
  by_cases hk : k = 0
  · subst k
    simp [f, not_le_of_gt hδ]
  · have hkpos : 0 < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
    have hden : 0 < δ^2 * ((k : ℝ)^2)^2 := by positivity
    let g : Ω → ℝ := fun ω => (s (k*k) ω)^2 / (δ^2 * ((k : ℝ)^2)^2)
    have hg : Integrable g μ := (hint (k*k)).div_const _
    have hbound : ∀ ω ∈ {ω | δ ≤ |s (k*k) ω / ((k*k : ℕ) : ℝ)|}, 1 ≤ g ω := by
      intro ω hω
      change δ ≤ |s (k*k) ω / ((k*k : ℕ) : ℝ)| at hω
      push_cast at hω
      rw [abs_div, abs_of_pos (mul_pos hkpos hkpos)] at hω
      have hh := (le_div_iff₀ (mul_pos hkpos hkpos)).mp hω
      have hh' : δ^2 * ((k : ℝ)^2)^2 ≤ (s (k*k) ω)^2 := by
        calc
          _ = (δ * ((k : ℝ)*(k : ℝ)))^2 := by ring
          _ ≤ |s (k*k) ω|^2 := by
            exact pow_le_pow_left₀ (by positivity) hh 2
          _ = _ := sq_abs _
      exact (le_div_iff₀ hden).mpr (by simpa using hh')
    apply le_trans (hg.measure_le_integral (ae_of_all μ fun _ => by dsimp [g]; positivity) hbound)
    apply ENNReal.ofReal_le_ofReal
    change (∫ ω, (s (k*k) ω)^2 / (δ^2 * ((k : ℝ)^2)^2) ∂μ) ≤ f k
    rw [integral_div]
    have hm := div_le_div_of_nonneg_right (hmoment (k*k)) hden.le
    push_cast at hm
    apply hm.trans
    unfold f
    field_simp [ne_of_gt hδ, ne_of_gt hkpos]; exact le_rfl


/-- Bounded increments with a linear second-moment bound imply a.s. sublinear growth. -/
theorem ae_sublinear_of_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : ℕ → Ω → ℝ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hstep : ∀ᵐ ω ∂μ, ∀ n : ℕ, |s (n+1) ω - s n ω| ≤ B)
    (hint : ∀ n : ℕ, Integrable (fun ω => (s n ω)^2) μ)
    (hmoment : ∀ n : ℕ, (∫ ω, (s n ω)^2 ∂μ) ≤ C * n) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => s n ω / (n : ℝ)) atTop (𝓝 0) := by
  exact ae_square_limit_of_summable μ s B hB hstep
    (fun m => square_deviations_summable μ s C hC hint hmoment _ (by positivity))

end ViramelisIII
