module
public import Viramelis_III_BinaryConcretePolicy
public import Viramelis_III_ActualFrontierQueue

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

def concreteArrived (sig : ℕ → S) (s : S) (n : ℕ) : ℕ :=
  frontierGroupCount ({0} : Finset ℕ) sig (fun t => t=s) +
    countArrivals (fun t => frontierGroupCount (binaryNew t) sig (fun i => i=s)) n

/-- The actual recursively constructed rule satisfies all the queue
conditions for every rank prefix, and for both median threshold groups. -/
theorem concrete_binary_priority_queues (sig : ℕ → S) (rank : S → ℕ) (r : S → ℝ)
    (hrank : ∀ i j, rank i ≤ rank j → r j ≤ r i) (m : ℝ) :
    (∀ k, priorityQueueCondition (fun t => sig (binaryPick sig rank t))
      (concreteArrived sig) squareException (fun i => rank i < k)) ∧
    priorityQueueCondition (fun t => sig (binaryPick sig rank t))
      (concreteArrived sig) squareException (fun i => m < r i) ∧
    priorityQueueCondition (fun t => sig (binaryPick sig rank t))
      (concreteArrived sig) squareException (fun i => m ≤ r i) := by
  have hh (P : S → Prop) [DecidablePred P]
      (hempty : ∀ n, squareException n = false → ¬P (sig (binaryPick sig rank n)) →
        ∀ u ∈ binaryFrontier sig rank n, ¬P (sig u)) :
      priorityQueueCondition (fun t => sig (binaryPick sig rank t))
      (concreteArrived sig) squareException P := by
    exact actual_frontier_queue_condition (binaryFrontier sig rank) binaryNew
      (binaryPick sig rank) sig P squareException (binary_pick_mem sig rank)
      (binary_frontier_fresh sig rank) (binary_frontier_update sig rank) hempty
  refine ⟨?_,?_,?_⟩
  · intro k
    apply hh
    intro n he hout
    exact rank_prefix_empty_of_priority (binaryFrontier sig rank n) sig rank (binaryPick sig rank n) k
      ((binary_select_spec sig rank n (binaryStage sig rank n)).2.2.1 he) hout
  · apply hh
    intro n he hout
    exact (median_groups_empty_of_priority (binaryFrontier sig rank n) sig rank r hrank
      (binaryPick sig rank n) m ((binary_select_spec sig rank n (binaryStage sig rank n)).2.2.1 he)).1 hout
  · apply hh
    intro n he hout
    exact (median_groups_empty_of_priority (binaryFrontier sig rank n) sig rank r hrank
      (binaryPick sig rank n) m ((binary_select_spec sig rank n (binaryStage sig rank n)).2.2.1 he)).2 hout

omit [Fintype S] in
theorem concrete_binary_class_available (sig : ℕ → S) (rank : S → ℕ) (n : ℕ) (s : S) :
    classService (fun t => sig (binaryPick sig rank t)) s n ≤ concreteArrived sig s n := by
  have hh := frontier_service_balance (binaryFrontier sig rank) binaryNew (binaryPick sig rank) sig
    (fun t => t=s) (binary_pick_mem sig rank) (binary_frontier_fresh sig rank)
    (binary_frontier_update sig rank) n
  change _ + classService (fun t => sig (binaryPick sig rank t)) s n = concreteArrived sig s n at hh
  omega

omit [Fintype S] in
theorem concrete_binary_arrived_monotone (sig : ℕ → S) (s : S) :
    Monotone (concreteArrived sig s) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [concreteArrived,countArrivals]

omit [Fintype S] in
theorem concrete_binary_arrived_step (sig : ℕ → S) (s : S) (n : ℕ) :
    concreteArrived sig s (n+1) ≤ concreteArrived sig s n + 2 := by
  have hcard : (binaryNew n).card ≤ 2 := by
    unfold binaryNew
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hh : frontierGroupCount (binaryNew n) sig (fun t => t=s) ≤ 2 :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hcard
  simp only [concreteArrived,countArrivals]
  omega

omit [Fintype S] in
/-- Arrival accounting for the concrete rule matches the two-child outcome
model exactly; root contributes the initial singleton. -/
theorem concrete_binary_arrival_accounting (sig : ℕ → S) (a : ℕ → Bool) (n : ℕ) (s : S) :
    (concreteArrived sig s n : ℝ) =
      (frontierGroupCount ({0} : Finset ℕ) sig (fun t => t=s) : ℝ) +
      ∑ t ∈ Finset.range n, signalOffspring (a t,sig (2*t+1),sig (2*t+2)) s := by
  have hstep (t : ℕ) : (frontierGroupCount (binaryNew t) sig (fun i => i=s) : ℝ) =
      signalOffspring (a t,sig (2*t+1),sig (2*t+2)) s := by
    have hsing : ({2*t+2} : Finset ℕ).filter (fun x => sig x=s) =
        if sig (2*t+2)=s then {2*t+2} else ∅ := by
      ext x
      by_cases h : sig (2*t+2)=s <;> simp [h] <;> intro hx <;> simpa [hx] using h
    unfold frontierGroupCount binaryNew signalOffspring
    by_cases h1 : sig (2*t+1)=s <;> by_cases h2 : sig (2*t+2)=s <;>
      norm_num [Finset.filter_insert,h1,h2,hsing]
  induction n with
  | zero => simp [concreteArrived,countArrivals]
  | succ n ih =>
    rw [Finset.sum_range_succ,← hstep n,← add_assoc,← ih]
    simp [concreteArrived,countArrivals,Nat.cast_add,add_assoc]

end
end ViramelisIII
