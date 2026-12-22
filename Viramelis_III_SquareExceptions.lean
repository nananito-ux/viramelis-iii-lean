module
public import Viramelis_III_PriorityLimits
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic

@[expose] public section
open Filter
open scoped Topology
namespace ViramelisIII

theorem countService_eq_card (ex : ℕ → Bool) (n : ℕ) :
    countService ex n = ((Finset.range n).filter (fun i => ex i = true)).card := by
  induction n with
  | zero => simp [countService]
  | succ n ih =>
    rw [countService, ih, Finset.range_add_one]
    by_cases h : ex n = true
    · simp [h, Finset.filter_insert, Finset.mem_range]
    · simp [h, Finset.filter_insert]

/-- Every exceptional step is a square, not necessarily every square exceptional. -/
theorem square_exception_bound (ex : ℕ → Bool)
    (hs : ∀ i, ex i = true → ∃ k : ℕ, i = k*k) (n : ℕ) :
    countService ex n ≤ Nat.sqrt n + 1 := by
  classical
  rw [countService_eq_card]
  let S := (Finset.range (Nat.sqrt n + 1)).image (fun k : ℕ => k*k)
  have hsub : ((Finset.range n).filter (fun i => ex i = true)) ⊆ S := by
    intro i hi
    obtain ⟨hiN, hie⟩ := Finset.mem_filter.mp hi
    obtain ⟨k, hk⟩ := hs i hie
    have hkn : k*k ≤ n := by
      have hh := Finset.mem_range.mp hiN
      omega
    have hks : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr hkn
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hk.symm⟩
  apply le_trans (Finset.card_le_card hsub)
  exact Finset.card_image_le.trans (by simp)

theorem square_exception_sublinear (ex : ℕ → Bool)
    (hs : ∀ i, ex i = true → ∃ k : ℕ, i = k*k) :
    Tendsto (fun n => (countService ex n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hKsmall : 1 / (K : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hKpos).mpr
    have hh := (div_lt_iff₀ hε).mp hK
    nlinarith
  refine ⟨max (K*K) K, ?_⟩
  intro n hn
  have hkn : K ≤ n := le_trans (le_max_right _ _) hn
  have hnn : K*K ≤ n := le_trans (le_max_left _ _) hn
  have hnreal : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hKpos (by exact_mod_cast hkn)
  have hsK : K ≤ Nat.sqrt n := Nat.le_sqrt.mpr hnn
  have hsq := Nat.sqrt_le n
  have hsN : (K : ℝ) * (Nat.sqrt n : ℝ) ≤ n := by
    have h := Nat.mul_le_mul_right (Nat.sqrt n) hsK
    exact_mod_cast h.trans hsq
  have hsd : (Nat.sqrt n : ℝ) / (n : ℝ) ≤ 1 / (K : ℝ) := by
    apply (div_le_div_iff₀ hnreal hKpos).mpr
    simpa [mul_comm] using hsN
  have hnd : (1 : ℝ) / (n : ℝ) ≤ 1 / (K : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hKpos (by exact_mod_cast hkn)
  have hc : (countService ex n : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by
    exact_mod_cast square_exception_bound ex hs n
  have hd := div_le_div_of_nonneg_right hc hnreal.le
  rw [add_div] at hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hnreal.le)]
  linarith

end ViramelisIII
