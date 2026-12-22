module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter
open scoped Topology
namespace ViramelisIII

/-- FIFO prefix composition for a signal class that is served infinitely often.
    `typePrefix k` is its number of vertices of the chosen physical type in the
    first k discovered vertices; FIFO makes `typePrefix (served n)` the processed count. -/
theorem fifo_positive_class (typePrefix served : ℕ → ℕ) (a q : ℝ)
    (hprefix : Tendsto (fun k : ℕ => (typePrefix k : ℝ) / (k : ℝ)) atTop (𝓝 a))
    (hserved : Tendsto served atTop atTop)
    (hq : Tendsto (fun n : ℕ => (served n : ℝ) / (n : ℝ)) atTop (𝓝 q)) :
    Tendsto (fun n : ℕ => (typePrefix (served n) : ℝ) / (n : ℝ)) atTop (𝓝 (a*q)) := by
  have hcomp := hprefix.comp hserved
  have hmul := hcomp.mul hq
  apply hmul.congr'
  filter_upwards [hserved.eventually (eventually_ge_atTop (1 : ℕ))] with n hn
  have hs : (served n : ℝ) ≠ 0 := by exact_mod_cast (show served n ≠ 0 by omega)
  change (typePrefix (served n) : ℝ) / (served n : ℝ) * ((served n : ℝ) / (n : ℝ)) = _
  by_cases hn0 : (n : ℝ) = 0
  · simp [hn0]
  · field_simp

/-- A class of zero limiting service frequency contributes zero physical count,
    irrespective of the composition along its finite or infinite prefixes. -/
theorem fifo_zero_class (typePrefix served : ℕ → ℕ)
    (hcount : ∀ k, typePrefix k ≤ k)
    (hq : Tendsto (fun n : ℕ => (served n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (typePrefix (served n) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ hq
  · exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · apply Eventually.of_forall
    intro n
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount (served n)) (Nat.cast_nonneg _)

/-- A positive asymptotic service frequency forces its service count to diverge. -/
theorem positive_service_tendsto_atTop (served : ℕ → ℕ) (q : ℝ)
    (hpos : 0 < q)
    (hq : Tendsto (fun n : ℕ => (served n : ℝ) / (n : ℝ)) atTop (𝓝 q)) :
    Tendsto served atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have hq2 : ∀ᶠ n : ℕ in atTop, q/2 < (served n : ℝ) / (n : ℝ) :=
    hq.eventually (lt_mem_nhds (show q/2 < q by linarith))
  have hn : ∀ᶠ n : ℕ in atTop, (k : ℝ)/(q/2) < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop _)
  have hnpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  filter_upwards [hq2, hn, hnpos] with n hs hlarge hn'
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn'
  have hhalf : 0 < q/2 := by linarith
  have hlarge' := (div_lt_iff₀ hhalf).mp hlarge
  have hs' := (lt_div_iff₀ hnreal).mp hs
  have hcast : (k : ℝ) ≤ (served n : ℝ) := by nlinarith
  exact_mod_cast hcast

end ViramelisIII
