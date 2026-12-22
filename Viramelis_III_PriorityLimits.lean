module
public import Viramelis_III_PriorityModel
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Filter
open scoped Topology
namespace ViramelisIII

/-- The pathwise finite prefix bound gives the claimed limiting service frequency
    when the centered-arrival error and the exception count are sublinear. -/
theorem prefix_service_limit (serve ex : ℕ → Bool) (arrive : ℕ → ℕ) (b : ℕ)
    (t : ℝ) (err : ℕ → ℝ)
    (he : ∀ n, 0 ≤ err n)
    (hempty : ∀ i, ex i = false → serve i = false →
        countService serve i = b + countArrivals arrive i)
    (havailable : ∀ n, countService serve n ≤ b + countArrivals arrive n)
    (harrival : ∀ n j, j ≤ n → |(countArrivals arrive j : ℝ) - t * j| ≤ err n)
    (herr : Tendsto (fun n => err n / (n : ℝ)) atTop (𝓝 0))
    (hex : Tendsto (fun n => (countService ex n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (countService serve n : ℝ) / (n : ℝ)) atTop (𝓝 (min t 1)) := by
  have hconst : Tendsto (fun n : ℕ => (b : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hone : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrhs : Tendsto (fun n => ((b : ℝ) + err n + 1 + (countService ex n : ℝ)) / n)
      atTop (𝓝 0) := by
    simpa only [add_div, add_zero, zero_add] using ((hconst.add herr).add hone).add hex
  have hlarge : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact_mod_cast (Nat.zero_lt_of_lt hn : 0 < n)
  have hbound : ∀ᶠ n : ℕ in atTop,
      |(countService serve n : ℝ) / (n : ℝ) - min t 1| ≤
        ((b : ℝ) + err n + 1 + (countService ex n : ℝ)) / (n : ℝ) := by
    filter_upwards [hlarge] with n hn
    have hb := prefix_service_bound serve ex arrive b n t (err n) (he n) hempty
      (havailable n) (harrival n)
    have heq : (countService serve n : ℝ) / (n : ℝ) - min t 1 =
        ((countService serve n : ℝ) - min t 1 * (n : ℝ)) / n := by
      field_simp [ne_of_gt hn]
    rw [heq, abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right hb hn.le
  have habs : Tendsto (fun n => |(countService serve n : ℝ) / (n : ℝ) - min t 1|)
      atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound hrhs
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq] using habs

end ViramelisIII
