module
public import Viramelis_III_PriorityGroupLimits
public import Viramelis_III_BinaryArrivalLimits

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Class arrival frequency needs no assumption about the convergence of
the processed classes, because the two children have the same marginal
signal law regardless of the selected type or signal. -/
theorem binary_signal_arrival_limit (ν r : S → ℝ) (pick : ℕ → S)
    (actual : ℕ → Bool × S × S) (initial : S → ℝ)
    (hν : ∑ s, ν s = 1)
    (he : ∀ s, Tendsto (fun n : ℕ => (initial s + ∑ t ∈ Finset.range n,
      (signalOffspring (actual t) s - meanOffspring (binaryChildLaw ν r) signalOffspring (pick t) s)) /
      (n : ℝ)) atTop (𝓝 0)) :
    ∀ s, Tendsto (fun n : ℕ => (initial s + ∑ t ∈ Finset.range n, signalOffspring (actual t) s) /
        (n : ℝ)) atTop (𝓝 (2*ν s)) := by
  intro s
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

omit [DecidableEq S] in
/-- On any path where class discovery frequencies converge, a group that
is exhausted whenever ordinary service goes outside the group obtains
the capped mass of that group. The exceptions occur only at square times. -/
theorem square_group_service_limit (ν : S → ℝ) (pick : ℕ → S)
    (P : S → Prop) [DecidablePred P]
    (arrived : S → ℕ → ℕ) (b : ℕ) (arrive : ℕ → ℕ) (ex : ℕ → Bool)
    (ha : ∀ s, Tendsto (fun n : ℕ => (arrived s n : ℝ)/(n : ℝ)) atTop (𝓝 (2*ν s)))
    (hs : ∀ i, ex i = true → ∃ k : ℕ, i = k*k)
    (hcount : ∀ n, b + countArrivals arrive n = ∑ s, if P s then arrived s n else 0)
    (havailable : ∀ n, groupService pick P n ≤ b + countArrivals arrive n)
    (hempty : ∀ i, ex i = false → ¬ P (pick i) →
      groupService pick P i = b + countArrivals arrive i) :
    Tendsto (fun n : ℕ => (groupService pick P n : ℝ)/(n : ℝ)) atTop
      (𝓝 (min (2*(∑ s, if P s then ν s else 0)) 1)) := by
  have hh (s : S) : Tendsto (fun n : ℕ => if P s then (arrived s n : ℝ)/(n : ℝ) else 0)
      atTop (𝓝 (if P s then 2*ν s else 0)) := by
    by_cases h : P s
    · simpa only [h,ite_true] using ha s
    · simpa only [h,ite_false] using (tendsto_const_nhds (x := (0 : ℝ)))
  have ht := tendsto_finsetSum Finset.univ (fun s _ => hh s)
  have heq : (∑ s, if P s then 2*ν s else 0) = 2*(∑ s, if P s then ν s else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> ring
  rw [heq] at ht
  have htotal : Tendsto (fun n : ℕ => ((b : ℝ)+(countArrivals arrive n : ℝ))/(n : ℝ)) atTop
      (𝓝 (2*(∑ s, if P s then ν s else 0))) := by
    apply ht.congr
    intro n
    have hh' : (∑ s, (if P s then (arrived s n : ℝ) else 0)) =
      (b : ℝ)+(countArrivals arrive n : ℝ) := by
      exact_mod_cast (hcount n).symm
    rw [← hh', Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  have hb : Tendsto (fun n : ℕ => (b : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have harr' := htotal.sub hb
  rw [sub_zero] at harr'
  have hnorm : Tendsto (fun n : ℕ => (countArrivals arrive n : ℝ)/(n : ℝ)) atTop
      (𝓝 (2*(∑ s, if P s then ν s else 0))) := by
    convert harr' using 1
    funext n
    simp [add_div]
  have hscale : Tendsto (fun n : ℕ => (2*(∑ s, if P s then ν s else 0))*(n : ℝ)/(n : ℝ))
      atTop (𝓝 (2*(∑ s, if P s then ν s else 0))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (mul_div_cancel_right₀ _ (by exact_mod_cast (Nat.ne_of_gt hn))).symm
  have herr := hnorm.sub hscale
  rw [sub_self] at herr
  apply square_priority_limit (fun i => decide (P (pick i))) ex arrive b _ hs
    (fun i he hp => hempty i he (by simpa using hp)) havailable
  convert herr using 1
  funext n
  simp [sub_div]

end
end ViramelisIII
