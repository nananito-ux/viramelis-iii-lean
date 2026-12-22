module
public import Viramelis_III_PriorityChoice

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {V S : Type*} [DecidableEq V] [Fintype S] [DecidableEq S]

def frontierGroupCount (F : Finset V) (sig : V → S) (P : S → Prop) [DecidablePred P] : ℕ :=
  (F.filter (fun v => P (sig v))).card

omit [Fintype S] [DecidableEq S] in
/-- Removing the served vertex and inserting new disjoint children gives
the exact group-count recurrence. -/
theorem frontier_group_step (F new : Finset V) (v : V) (sig : V → S)
    (P : S → Prop) [DecidablePred P] (hv : v ∈ F) (hnew : Disjoint F new) :
    frontierGroupCount (F.erase v ∪ new) sig P + (if P (sig v) then 1 else 0) =
      frontierGroupCount F sig P + frontierGroupCount new sig P := by
  unfold frontierGroupCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  · have he : (F.erase v).filter (fun u => P (sig u)) =
        (F.filter (fun u => P (sig u))).erase v := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_erase]
      tauto
    rw [he]
    by_cases h : P (sig v)
    · have hmem : v ∈ F.filter (fun u => P (sig u)) := Finset.mem_filter.mpr ⟨hv,h⟩
      have hh := Finset.card_erase_add_one hmem
      simp only [h,ite_true]
      omega
    · simp [h]
  · exact hnew.mono (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset _ _))
      (Finset.filter_subset _ _)

omit [Fintype S] [DecidableEq S] in
/-- Prefix conservation gives the exact cumulative service bound and
the equality whenever the frontier group is empty. -/
theorem frontier_service_balance (F new : ℕ → Finset V) (pick : ℕ → V)
    (sig : V → S) (P : S → Prop) [DecidablePred P]
    (hp : ∀ n, pick n ∈ F n) (hd : ∀ n, Disjoint (F n) (new n))
    (hf : ∀ n, F (n+1) = (F n).erase (pick n) ∪ new n) :
    ∀ n, frontierGroupCount (F n) sig P +
      groupService (fun t => sig (pick t)) P n =
      frontierGroupCount (F 0) sig P + countArrivals (fun t => frontierGroupCount (new t) sig P) n := by
  intro n
  induction n with
  | zero => simp [groupService,countService,countArrivals]
  | succ n ih =>
    rw [hf]
    simp only [groupService,countService,countArrivals,decide_eq_true_eq]
    change frontierGroupCount (F n) sig P + countService (fun t => decide (P (sig (pick t)))) n = _ at ih
    have hh := frontier_group_step (F n) (new n) (pick n) sig P (hp n) (hd n)
    have hh' : frontierGroupCount ((F n).erase (pick n) ∪ new n) sig P +
      (if P (sig (pick n)) then 1 else 0) = frontierGroupCount (F n) sig P + frontierGroupCount (new n) sig P := hh
    omega

/-- A group count equals the sum of the singleton class counts in the group. -/
theorem frontier_group_sum_classes (F : Finset V) (sig : V → S)
    (P : S → Prop) [DecidablePred P] :
    frontierGroupCount F sig P =
      ∑ s, if P s then frontierGroupCount F sig (fun t => t=s) else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [frontierGroupCount]
  | @insert v F hv ih =>
    have hcard (Q : S → Prop) [DecidablePred Q] :
        frontierGroupCount (insert v F) sig Q =
          frontierGroupCount F sig Q + (if Q (sig v) then 1 else 0) := by
      unfold frontierGroupCount
      by_cases h : Q (sig v)
      · rw [Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem]
        simp [h]
        exact fun hu => hv (Finset.mem_filter.mp hu).1
      · rw [Finset.filter_insert, ite_eq_right h]
        simp [h]
    rw [hcard P,ih]
    simp_rw [hcard (fun t => t = _)]
    have he (s : S) :
        (if P s then frontierGroupCount F sig (fun t => t=s) + (if sig v=s then 1 else 0) else 0) =
        (if P s then frontierGroupCount F sig (fun t => t=s) else 0) +
          (if sig v=s then if P s then 1 else 0 else 0) := by
      by_cases hp : P s <;> by_cases he : sig v=s <;> simp [hp,he]
    simp_rw [he,Finset.sum_add_distrib]
    simp

/-- Exact group discovery accounting in terms of all class counts. -/
theorem arrivals_group_sum_classes (F₀ : Finset V) (new : ℕ → Finset V)
    (sig : V → S) (P : S → Prop) [DecidablePred P] :
    ∀ n, frontierGroupCount F₀ sig P + countArrivals (fun t => frontierGroupCount (new t) sig P) n =
      ∑ s, if P s then frontierGroupCount F₀ sig (fun t => t=s) +
        countArrivals (fun t => frontierGroupCount (new t) sig (fun i => i=s)) n else 0 := by
  intro n
  induction n with
  | zero =>
    simp only [countArrivals,add_zero]
    exact frontier_group_sum_classes F₀ sig P
  | succ n ih =>
    simp only [countArrivals]
    rw [← add_assoc,ih,frontier_group_sum_classes (new n) sig P]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> omega

/-- Queue conditions used by the assembled binary theorem follow from the
actual finite frontier recurrence and the ordinary priority emptiness
property. No class convergence is assumed. -/
theorem actual_frontier_queue_condition (F new : ℕ → Finset V) (pick : ℕ → V)
    (sig : V → S) (P : S → Prop) [DecidablePred P] (ex : ℕ → Bool)
    (hp : ∀ n, pick n ∈ F n) (hd : ∀ n, Disjoint (F n) (new n))
    (hf : ∀ n, F (n+1) = (F n).erase (pick n) ∪ new n)
    (hempty : ∀ n, ex n = false → ¬P (sig (pick n)) → ∀ u ∈ F n, ¬P (sig u)) :
    priorityQueueCondition (fun t => sig (pick t))
      (fun s n => frontierGroupCount (F 0) sig (fun t => t=s) +
        countArrivals (fun t => frontierGroupCount (new t) sig (fun i => i=s)) n) ex P := by
  refine ⟨frontierGroupCount (F 0) sig P,fun t => frontierGroupCount (new t) sig P,
    arrivals_group_sum_classes (F 0) new sig P, ?_, ?_⟩
  · intro n
    have hh := frontier_service_balance F new pick sig P hp hd hf n
    omega
  · intro n he hout
    have hz : frontierGroupCount (F n) sig P = 0 := by
      unfold frontierGroupCount
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hempty n he hout u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
    have hh := frontier_service_balance F new pick sig P hp hd hf n
    omega

end
end ViramelisIII
