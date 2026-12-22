module
public import Viramelis_III_BinaryPathStability

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] in
theorem class_service_processed_row (pick : ℕ → S) (n : ℕ) (s : S) :
    (classService pick s n : ℝ) = processedRow pick n s := by
  induction n with
  | zero => simp [classService, countService, processedRow]
  | succ n ih =>
    unfold classService at *
    rw [countService, Nat.cast_add, ih]
    unfold processedRow
    rw [Finset.sum_range_succ]
    by_cases h : pick n = s <;> simp [h]

/-- The state-frequency limit implies that the average selected posterior
converges to its weighted score. -/
theorem selected_posterior_limit (pick : ℕ → S) (r q : S → ℝ)
    (hq : ∀ s, Tendsto (fun n : ℕ => (classService pick s n : ℝ)/(n : ℝ)) atTop (𝓝 (q s))) :
    Tendsto (fun n : ℕ => (∑ t ∈ Finset.range n, r (pick t))/(n : ℝ))
      atTop (𝓝 (score q r)) := by
  have he (n : ℕ) : (∑ t ∈ Finset.range n, r (pick t)) =
      ∑ i, processedRow pick n i * r i := by
    unfold processedRow
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp [ite_mul]
  have h := tendsto_finsetSum Finset.univ (fun i _ => (hq i).mul_const (r i))
  apply h.congr
  intro n
  rw [he, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [class_service_processed_row]
  ring

/-- Bounded-centered arrival error plus binary conditional means yield
2ν(s) total arrivals and 2ν(s)*a arrivals of physical type A for every
signal, where a is the limiting average selected posterior. -/
theorem binary_arrival_limits (ν r q : S → ℝ) (pick : ℕ → S)
    (actual : ℕ → Bool × S × S) (initial initialA : S → ℝ)
    (hν : ∑ s, ν s = 1)
    (hq : ∀ s, Tendsto (fun n : ℕ => (classService pick s n : ℝ)/(n : ℝ)) atTop (𝓝 (q s)))
    (he : ∀ s, Tendsto (fun n : ℕ => (initial s + ∑ t ∈ Finset.range n,
      (signalOffspring (actual t) s - meanOffspring (binaryChildLaw ν r) signalOffspring (pick t) s)) /
      (n : ℝ)) atTop (𝓝 0))
    (heA : ∀ s, Tendsto (fun n : ℕ => (initialA s + ∑ t ∈ Finset.range n,
      (signalAOffspring (actual t) s - meanOffspring (binaryChildLaw ν r) signalAOffspring (pick t) s)) /
      (n : ℝ)) atTop (𝓝 0)) :
    (∀ s, Tendsto (fun n : ℕ => (initial s + ∑ t ∈ Finset.range n, signalOffspring (actual t) s) /
        (n : ℝ)) atTop (𝓝 (2*ν s))) ∧
    (∀ s, Tendsto (fun n : ℕ => (initialA s + ∑ t ∈ Finset.range n, signalAOffspring (actual t) s) /
        (n : ℝ)) atTop (𝓝 (2*ν s*score q r))) := by
  constructor
  · intro s
    have hmean : Tendsto (fun n : ℕ => (∑ t ∈ Finset.range n,
      meanOffspring (binaryChildLaw ν r) signalOffspring (pick t) s) / (n : ℝ))
      atTop (𝓝 (2*ν s)) := by
      simp only [binary_signal_mean ν r _ s hν, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      field_simp [hnz]
    have h := hmean.add (he s)
    rw [add_zero] at h
    apply h.congr
    intro n
    rw [← add_div, Finset.sum_sub_distrib]
    congr 1
    ring
  · intro s
    have hmean : Tendsto (fun n : ℕ => (∑ t ∈ Finset.range n,
      meanOffspring (binaryChildLaw ν r) signalAOffspring (pick t) s) / (n : ℝ))
      atTop (𝓝 (2*ν s*score q r)) := by
      simp only [binary_A_signal_mean ν r _ s hν, ← Finset.mul_sum]
      simpa only [mul_div_assoc] using (selected_posterior_limit pick r q hq).const_mul (2*ν s)
    have h := hmean.add (heA s)
    rw [add_zero] at h
    apply h.congr
    intro n
    rw [← add_div, Finset.sum_sub_distrib]
    congr 1
    ring

end
end ViramelisIII
