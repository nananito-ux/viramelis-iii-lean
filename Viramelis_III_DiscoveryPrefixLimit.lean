module
public import Viramelis_III_BinaryPriorityFIFO
public import Mathlib.Tactic

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

/-- Uniformly bounded gaps in the number of discoveries let us transfer
a type-composition limit along arrival epochs to the whole discovery list.
The bound uses the fact a type count is 1-Lipschitz in the prefix length. -/
theorem prefix_ratio_gap_bound (count : ℕ → ℕ)
    (hcount : ∀ k, count k ≤ k)
    (hmono : Monotone count)
    (hgap : ∀ n m, n ≤ m → count m-count n ≤ m-n)
    (n m B : ℕ) (hn : 0 < n) (hnm : n ≤ m) (hmn : m ≤ n+B) :
    |(count n : ℝ)/(n : ℝ) - (count m : ℝ)/(m : ℝ)| ≤ (B : ℝ)/(n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hn hnm)
  have hc : (count n : ℝ) ≤ count m := by exact_mod_cast hmono hnm
  have hcN : (count n : ℝ) ≤ n := by exact_mod_cast hcount n
  have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hmnR : (m : ℝ) - n ≤ B := by
    have hh : (m : ℝ) ≤ (n : ℝ)+B := by exact_mod_cast hmn
    linarith
  have hg : (count m : ℝ) - count n ≤ (m : ℝ)-n := by
    have hh : ((count m-count n : ℕ) : ℝ) ≤ ((m-n : ℕ) : ℝ) := by exact_mod_cast hgap n m hnm
    rwa [Nat.cast_sub (hmono hnm), Nat.cast_sub hnm] at hh
  have hdiff : (count n : ℝ)/(n : ℝ) - (count m : ℝ)/(m : ℝ) =
      ((count n : ℝ)*(m - n) - (n : ℝ)*((count m : ℝ)-count n))/((n : ℝ)*m) := by
    field_simp [ne_of_gt hnR, ne_of_gt hmR]
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hnR hmR), div_le_iff₀ (mul_pos hnR hmR), abs_le]
  have hA := mul_le_mul_of_nonneg_right hcN (sub_nonneg.mpr hnmR)
  have hB := mul_le_mul_of_nonneg_left hg hnR.le
  have hC := mul_nonneg (Nat.cast_nonneg (count n) : (0 : ℝ) ≤ count n) (sub_nonneg.mpr hnmR)
  have hD := mul_nonneg hnR.le (sub_nonneg.mpr hc)
  have hE := mul_le_mul_of_nonneg_left hmnR hnR.le
  have hF := mul_le_mul_of_nonneg_left hnmR (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
  have hh : (B : ℝ) / n * ((n : ℝ)*m) = (B : ℝ)*m := by field_simp
  rw [hh]
  constructor <;> nlinarith

/-- A monotone arrival sequence with bounded increments has a qualifying
arrival time whose count lies within B of each sufficiently late index. -/
theorem arrival_cover (arrived : ℕ → ℕ) (B : ℕ)
    (hmono : Monotone arrived)
    (hinf : Tendsto arrived atTop atTop)
    (hstep : ∀ n, arrived (n+1) ≤ arrived n+B) :
    ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧
      (∀ k, arrived 0 < k → k ≤ arrived (t k) ∧ arrived (t k) ≤ k+B) := by
  classical
  have hex (k : ℕ) : ∃ n, k ≤ arrived n :=
    (hinf.eventually (eventually_ge_atTop k)).exists
  let t (k : ℕ) := Nat.find (hex k)
  refine ⟨t, ?_, ?_⟩
  · rw [tendsto_atTop]
    intro N
    filter_upwards [eventually_gt_atTop (arrived N)] with k hk
    by_contra h
    have hh : t k ≤ N := by omega
    exact (not_le_of_gt hk) (le_trans (Nat.find_spec (hex k)) (hmono hh))
  · intro k hk
    have hs : k ≤ arrived (t k) := Nat.find_spec (hex k)
    refine ⟨hs, ?_⟩
    have ht : t k ≠ 0 := by
      intro hz
      rw [hz] at hs
      omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ht
    have hn' : Nat.find (hex k) = n+1 := hn
    have hprev : ¬ k ≤ arrived n := Nat.find_min (hex k) (by rw [hn']; omega)
    rw [hn]
    exact le_trans (hstep n) (by omega)

/-- Full discovery-prefix convergence from its values at bounded-gap arrival
epochs, without assuming independent increments of its physical types. -/
theorem discovery_prefix_limit (count arrived : ℕ → ℕ) (B : ℕ) (a : ℝ)
    (hcount : ∀ k, count k ≤ k) (hmono : Monotone count)
    (hgap : ∀ n m, n ≤ m → count m-count n ≤ m-n)
    (harrmono : Monotone arrived) (hinf : Tendsto arrived atTop atTop)
    (hstep : ∀ n, arrived (n+1) ≤ arrived n+B)
    (hlim : Tendsto (fun n => (count (arrived n) : ℝ)/(arrived n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun k : ℕ => (count k : ℝ)/(k : ℝ)) atTop (𝓝 a) := by
  obtain ⟨t,ht,hcover⟩ := arrival_cover arrived B harrmono hinf hstep
  have hc := hlim.comp ht
  have hbound : ∀ᶠ k : ℕ in atTop,
      |(count k : ℝ)/(k : ℝ) - (count (arrived (t k)) : ℝ)/(arrived (t k) : ℝ)| ≤
        (B : ℝ)/(k : ℝ) := by
    filter_upwards [eventually_gt_atTop (arrived 0)] with k hk
    exact prefix_ratio_gap_bound count hcount hmono hgap k (arrived (t k)) B
      (by omega) (hcover k hk).1 (hcover k hk).2
  have hB : Tendsto (fun k : ℕ => (B : ℝ)/(k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have habs : Tendsto (fun k : ℕ => |(count k : ℝ)/(k : ℝ) -
      (count (arrived (t k)) : ℝ)/(arrived (t k) : ℝ)|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) hbound hB
  have hdiff : Tendsto (fun k : ℕ => (count k : ℝ)/(k : ℝ) -
      (count (arrived (t k)) : ℝ)/(arrived (t k) : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Real.dist_eq, sub_zero] using habs
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hdiff.add hc

end
end ViramelisIII
