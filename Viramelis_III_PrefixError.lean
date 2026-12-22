module
public import Viramelis_III_PriorityLimits
public import Mathlib.Tactic

@[expose] public section
open Filter
open scoped Topology BigOperators
namespace ViramelisIII

/-- Running maximum of the absolute errors up to and including step n. -/
noncomputable def prefixError (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => |e 0|
  | n+1 => max (prefixError e n) |e (n+1)|

theorem prefixError_nonneg (e : ℕ → ℝ) (n : ℕ) : 0 ≤ prefixError e n := by
  induction n with
  | zero => exact abs_nonneg _
  | succ n ih => exact le_trans ih (le_max_left _ _)

theorem prefixError_bounds (e : ℕ → ℝ) (n j : ℕ) (hj : j ≤ n) :
    |e j| ≤ prefixError e n := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j ≤ n
    · exact le_trans (ih h) (le_max_left _ _)
    · have : j = n+1 := by omega
      subst j
      exact le_max_right _ _

theorem prefixError_le_linear (e : ℕ → ℝ) (C δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ j, |e j| ≤ C + δ * (j : ℝ)) (n : ℕ) :
    prefixError e n ≤ C + δ * (n : ℝ) := by
  induction n with
  | zero => simpa [prefixError] using h 0
  | succ n ih =>
    change max (prefixError e n) |e (n+1)| ≤ C + δ * ((n+1 : ℕ) : ℝ)
    apply max_le
    · apply le_trans ih
      gcongr
      exact Nat.le_succ n
    · exact h (n+1)

/-- Pointwise sublinear normalized error implies sublinear maximal prefix error. -/
theorem prefixError_sublinear (e : ℕ → ℝ)
    (he : Tendsto (fun n => e n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => prefixError e n / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at he ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := he (ε/2) (by linarith)
  let C := prefixError e N
  have hC : 0 ≤ C := prefixError_nonneg e N
  have hlin : ∀ j : ℕ, |e j| ≤ C + (ε/2) * (j : ℝ) := by
    intro j
    by_cases hj : j ≤ N
    · have hb := prefixError_bounds e N j hj
      have hnon : 0 ≤ (ε/2) * (j : ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg _)
      linarith
    · have hp : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
      have hh := hN j (by omega)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp] at hh
      have hh' := (div_lt_iff₀ hp).mp hh
      linarith
  have hlim : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) (ε/2) (by linarith)
  refine ⟨max M 1, ?_⟩
  intro n hn
  have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc := hM n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC hp.le)] at hc
  have hbound := prefixError_le_linear e C (ε/2) (by positivity) hlin n
  have hd := div_le_div_of_nonneg_right hbound hp.le
  rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hp)] at hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (prefixError_nonneg e n) hp.le)]
  linarith

end ViramelisIII
