module
public import Viramelis_III_PrefixError
public import Viramelis_III_SquareExceptions
public import Mathlib.Tactic

@[expose] public section
open Filter
open scoped Topology
namespace ViramelisIII

/-- Only pointwise normalized arrival convergence is needed with square exceptions. -/
theorem square_priority_limit (serve ex : ℕ → Bool) (arrive : ℕ → ℕ) (b : ℕ) (t : ℝ)
    (hs : ∀ i, ex i = true → ∃ k : ℕ, i = k*k)
    (hempty : ∀ i, ex i = false → serve i = false →
        countService serve i = b + countArrivals arrive i)
    (havailable : ∀ n, countService serve n ≤ b + countArrivals arrive n)
    (harrival : Tendsto (fun n => ((countArrivals arrive n : ℝ) - t * n) / (n : ℝ))
        atTop (𝓝 0)) :
    Tendsto (fun n => (countService serve n : ℝ) / (n : ℝ)) atTop (𝓝 (min t 1)) := by
  let e : ℕ → ℝ := fun n => (countArrivals arrive n : ℝ) - t * n
  exact prefix_service_limit serve ex arrive b t (prefixError e)
    (prefixError_nonneg e) hempty havailable
    (fun n j hj => prefixError_bounds e n j hj)
    (prefixError_sublinear e harrival) (square_exception_sublinear ex hs)

theorem bounded_increments_interval (s : ℕ → ℝ) (B : ℝ)
    (hstep : ∀ n, |s (n+1) - s n| ≤ B) :
    ∀ m n : ℕ, m ≤ n → |s n - s m| ≤ B * ((n : ℝ) - m) := by
  intro m n h
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have he : s (n+1) - s m = (s (n+1) - s n) + (s n - s m) := by ring
    rw [he]
    have hb := abs_add_le (s (n+1) - s n) (s n - s m)
    push_cast
    linarith [hstep n]

/-- A zero normalized limit along square times extends to all steps for bounded increments. -/
theorem square_subsequence_limit (s : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hstep : ∀ n, |s (n+1) - s n| ≤ B)
    (hs : Tendsto (fun k : ℕ => s (k*k) / ((k*k : ℕ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => s n / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hs ⊢
  intro ε hε
  obtain ⟨K0, hK0⟩ := hs (ε/2) (by linarith)
  obtain ⟨K1, hK1⟩ := exists_nat_gt (6*B/ε)
  let K := max (max K0 K1) 1
  refine ⟨K*K, ?_⟩
  intro n hn
  let k := Nat.sqrt n
  have hk : K ≤ k := Nat.le_sqrt.mpr hn
  have hk0 : K0 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk1 : K1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hk)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hkr1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hksq : k*k ≤ n := Nat.sqrt_le n
  have hnext : n < (k+1)*(k+1) := Nat.lt_succ_sqrt n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by nlinarith)
  have hksqreal : (k : ℝ)*(k : ℝ) ≤ n := by exact_mod_cast hksq
  have hnextreal : (n : ℝ) < ((k : ℝ)+1)*((k : ℝ)+1) := by exact_mod_cast hnext
  have hgap : (n : ℝ) - (k : ℝ)*(k : ℝ) ≤ 3*k := by nlinarith
  have hsmall : 6*B < ε * (k : ℝ) := by
    have hh := (div_lt_iff₀ hε).mp hK1
    have hh' : (K1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  have hsq := hK0 k hk0
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (Nat.cast_nonneg (k*k) : (0 : ℝ) ≤ ((k*k : ℕ) : ℝ))] at hsq
  push_cast at hsq
  have hsq' := (div_lt_iff₀ (mul_pos hkr hkr)).mp hsq
  have hdev := bounded_increments_interval s B hstep (k*k) n hksq
  push_cast at hdev
  have hBdev : B * ((n : ℝ) - (k : ℝ)*(k : ℝ)) ≤ 3*B*k := by
    have hm := mul_le_mul_of_nonneg_left hgap hB
    nlinarith
  have hsmall' : 3*B*k < (ε/2)*((k : ℝ)*(k : ℝ)) := by
    have hm := mul_lt_mul_of_pos_right hsmall hkr
    nlinarith
  have hbound : |s n| ≤ |s (k*k)| + |s n - s (k*k)| := by
    calc
      |s n| = |s (k*k) + (s n - s (k*k))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnpos]
  apply (div_lt_iff₀ hnpos).mpr
  have hsqeps := mul_le_mul_of_nonneg_left hksqreal (show 0 ≤ ε/2 by positivity)
  nlinarith

end ViramelisIII
