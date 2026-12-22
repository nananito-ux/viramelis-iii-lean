module
public import Viramelis_III_BinaryPathStability

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

def groupService (pick : ℕ → S) (P : S → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
  countService (fun t => decide (P (pick t))) n

theorem group_service_sum (pick : ℕ → S) (P : S → Prop) [DecidablePred P] (n : ℕ) :
    groupService pick P n = ∑ s, if P s then classService pick s n else 0 := by
  induction n with
  | zero => simp [groupService,classService,countService]
  | succ n ih =>
    unfold groupService classService at *
    simp only [countService, decide_eq_true_eq, ih]
    have he (s : S) : (if P s then countService (fun t => decide (pick t = s)) n +
        (if pick n = s then 1 else 0) else 0) =
      (if P s then countService (fun t => decide (pick t = s)) n else 0) +
      (if pick n = s then if P s then 1 else 0 else 0) := by
      by_cases hp : P s <;> by_cases he : pick n = s <;> simp [hp,he]
    simp_rw [he,Finset.sum_add_distrib]
    simp

theorem group_service_limit (pick : ℕ → S) (P : S → Prop) [DecidablePred P]
    (q : S → ℝ)
    (hq : ∀ s, Tendsto (fun n : ℕ => (classService pick s n : ℝ)/(n : ℝ)) atTop (𝓝 (q s))) :
    Tendsto (fun n : ℕ => (groupService pick P n : ℝ)/(n : ℝ)) atTop
      (𝓝 (∑ s, if P s then q s else 0)) := by
  have hh (s : S) : Tendsto (fun n : ℕ => if P s then (classService pick s n : ℝ)/(n : ℝ) else 0)
      atTop (𝓝 (if P s then q s else 0)) := by
    by_cases h : P s
    · simpa only [h,ite_true] using hq s
    · simpa only [h,ite_false] using (tendsto_const_nhds (x := (0 : ℝ)))
  have ht := tendsto_finsetSum Finset.univ (fun s _ => hh s)
  apply ht.congr
  intro n
  rw [group_service_sum, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp

omit [Fintype S] in
/-- Prefix counts differ by the exact count of the class at that rank. -/
theorem rank_prefix_step (pick : ℕ → S) (rank : S → ℕ) (hinj : Function.Injective rank)
    (s : S) (n : ℕ) :
    groupService pick (fun i => rank i < rank s+1) n =
      groupService pick (fun i => rank i < rank s) n + classService pick s n := by
  induction n with
  | zero => simp [groupService,classService,countService]
  | succ n ih =>
    unfold groupService classService at *
    simp only [countService, decide_eq_true_eq, ih]
    by_cases h : pick n = s
    · simp [h, Nat.add_assoc]
    · have hne : rank (pick n) ≠ rank s := fun hh => h (hinj hh)
      by_cases hl : rank (pick n) < rank s
      · have h' : rank (pick n) < rank s+1 := by omega
        simp [h, hl, h']; omega
      · have h' : ¬ rank (pick n) < rank s+1 := by omega
        simp [h, hl, h']

/-- If each priority prefix obeys the proved queue limit, every class
frequency exists and is the difference of adjacent capped prefix masses. -/
theorem all_priority_class_limits (pick : ℕ → S) (rank : S → ℕ) (hinj : Function.Injective rank)
    (ν : S → ℝ)
    (hlim : ∀ k, Tendsto (fun n : ℕ => (groupService pick (fun i => rank i < k) n : ℝ)/(n : ℝ))
      atTop (𝓝 (min (2*(∑ i, if rank i < k then ν i else 0)) 1))) :
    ∃ q : S → ℝ, ∀ s,
      Tendsto (fun n : ℕ => (classService pick s n : ℝ)/(n : ℝ)) atTop (𝓝 (q s)) := by
  refine ⟨fun s => min (2*(∑ i, if rank i < rank s+1 then ν i else 0)) 1 -
    min (2*(∑ i, if rank i < rank s then ν i else 0)) 1, ?_⟩
  intro s
  have h := (hlim (rank s+1)).sub (hlim (rank s))
  apply h.congr
  intro n
  rw [← sub_div, rank_prefix_step pick rank hinj s n, Nat.cast_add, add_sub_cancel_left]

/-- At the upper endpoint, priority of the above-median group and of the
non-below-median group guarantees saturation above and zero below. -/
theorem priority_group_endpoint (ν r q : S → ℝ) (m : ℝ) (hp : Posterior ν r)
    (_hm : IsMedian ν r m) (hqf : Feasible ν q) (pick : ℕ → S)
    (hq : ∀ s, Tendsto (fun n : ℕ => (classService pick s n : ℝ)/(n : ℝ)) atTop (𝓝 (q s)))
    (hhigh : Tendsto (fun n : ℕ => (groupService pick (fun i => m < r i) n : ℝ)/(n : ℝ))
      atTop (𝓝 (2*upperMass ν r m)))
    (hnonlow : Tendsto (fun n : ℕ => (groupService pick (fun i => m ≤ r i) n : ℝ)/(n : ℝ))
      atTop (𝓝 1)) :
    score q r = 1/2+radius ν r m := by
  classical
  have hh := tendsto_nhds_unique (group_service_limit pick (fun i => m < r i) q hq) hhigh
  have hn := tendsto_nhds_unique (group_service_limit pick (fun i => m ≤ r i) q hq) hnonlow
  have he : (∑ i, if r i < m then q i else 0) + (∑ i, if m ≤ r i then q i else 0) = ∑ i, q i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : r i < m <;> simp [h, le_of_not_gt]
  rw [hn,hqf.2,add_eq_right] at he
  exact priority_prefix_endpoint ν r q m hp hqf hh he

end
end ViramelisIII
