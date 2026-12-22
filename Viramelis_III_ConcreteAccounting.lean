module
public import Viramelis_III_ConcreteTypePrefix

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

variable {S : Type*} [DecidableEq S]

def discoveredSignal (sig : ℕ → S) (s : S) (n : ℕ) : Finset ℕ :=
  (Finset.range (2*n+1)).filter (fun u => sig u=s)

theorem discovered_signal_step (sig : ℕ → S) (s : S) (n : ℕ) :
    discoveredSignal sig s (n+1) =
      discoveredSignal sig s n ∪ (binaryNew n).filter (fun u => sig u=s) := by
  ext u
  simp only [discoveredSignal,Finset.mem_filter,Finset.mem_range,Finset.mem_union,binaryNew,
    Finset.mem_insert,Finset.mem_singleton]
  by_cases h : sig u=s
  · simp [h]
    omega
  · simp [h]

theorem discovered_signal_card (sig : ℕ → S) (s : S) (n : ℕ) :
    (discoveredSignal sig s n).card = concreteArrived sig s n := by
  induction n with
  | zero => simp [discoveredSignal,concreteArrived,frontierGroupCount,countArrivals,Finset.range_one]
  | succ n ih =>
    rw [discovered_signal_step,Finset.card_union_of_disjoint,ih]
    · simp [concreteArrived,countArrivals,frontierGroupCount,add_assoc]
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hh := Finset.mem_range.mp (Finset.mem_filter.mp hu1).1
      have he := (Finset.mem_filter.mp hu2).1
      simp [binaryNew] at he
      omega

theorem discovered_signal_A_count (sig : ℕ → S) (typeA : ℕ → Bool) (s : S) (n : ℕ) :
    concreteTypePrefix sig typeA s (concreteArrived sig s n) =
      ((discoveredSignal sig s n).filter (fun v => typeA v)).card := by
  rw [← discovered_signal_card]
  apply type_prefix_eq_physical_count
  · intro v hv
    exact (Finset.mem_filter.mp hv).2
  · intro v hv u hu hus
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (lt_trans hu (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)),hus⟩

theorem processed_signal_card (sig : ℕ → S) (rank : S → ℕ) (s : S) (n : ℕ) :
    (processedSignal sig rank s n).card = classService (fun t => sig (binaryPick sig rank t)) s n := by
  induction n with
  | zero => simp [processedSignal,classService,countService]
  | succ n ih =>
    have hnot : binaryPick sig rank n ∉ (Finset.range n).image (binaryPick sig rank) := by
      intro h
      obtain ⟨t,ht,he⟩ := Finset.mem_image.mp h
      have := binary_pick_injective sig rank he
      have hh := Finset.mem_range.mp ht
      omega
    unfold processedSignal at *
    rw [Finset.range_add_one,Finset.image_insert,Finset.filter_insert]
    by_cases h : sig (binaryPick sig rank n)=s
    · rw [ite_eq_left h,Finset.card_insert_of_notMem (fun hh => hnot (Finset.mem_filter.mp hh).1),ih]
      simp [classService,countService,h]
    · rw [ite_eq_right h,ih]
      simp [classService,countService,h]

theorem concrete_processed_A_accounting (sig : ℕ → S) (typeA : ℕ → Bool) (rank : S → ℕ)
    (s : S) (n : ℕ) :
    concreteTypePrefix sig typeA s (classService (fun t => sig (binaryPick sig rank t)) s n) =
      ((processedSignal sig rank s n).filter (fun v => typeA v)).card := by
  rw [← processed_signal_card]
  exact processed_signal_A_count sig typeA rank s n

end
end ViramelisIII
