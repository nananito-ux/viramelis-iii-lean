module
public import Viramelis_III_ConcreteAccounting

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

def concreteInitialA (sig : ℕ → S) (typeA : ℕ → Bool) (s : S) : ℝ :=
  frontierGroupCount ({0} : Finset ℕ) (fun v => (sig v,typeA v)) (fun t => t=(s,true))

omit [Fintype S] in
/-- The actual discovered A counts match the marked outcome. -/
theorem concrete_A_arrival_accounting (sig : ℕ → S) (typeA a : ℕ → Bool)
    (hpair : ∀ t, typeA (2*t+1)=a t ∧ typeA (2*t+2)=a t)
    (n : ℕ) (s : S) :
    (concreteTypePrefix sig typeA s (concreteArrived sig s n) : ℝ) =
      concreteInitialA sig typeA s +
      ∑ t ∈ Finset.range n, signalAOffspring (a t,sig (2*t+1),sig (2*t+2)) s := by
  let sig' := fun v => (sig v,typeA v)
  have he : discoveredSignal sig' (s,true) n = (discoveredSignal sig s n).filter (fun v => typeA v) := by
    ext v
    simp [sig',discoveredSignal,and_assoc]
  rw [discovered_signal_A_count,← he,discovered_signal_card]
  rw [concrete_binary_arrival_accounting sig' a n (s,true)]
  unfold concreteInitialA
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  cases ha : a t <;> simp [sig',signalOffspring,signalAOffspring,ha,(hpair t).1,(hpair t).2]

/-- Concrete binary discovery-order policy is exhaustive and its
processed and expanded A proportions converge to the upper endpoint,
assuming only the two pathwise centered-offspring error laws for the
specified random realization. All finite frontier/priority/FIFO accounting
conditions of the preceding endpoint theorem are discharged. -/
theorem concrete_binary_upper_endpoint (ν r : S → ℝ) (m : ℝ)
    (hp : Posterior ν r) (hm : IsMedian ν r m) (hν : ∀ s, 0 < ν s)
    (sig : ℕ → S) (rank : S → ℕ) (hinj : Function.Injective rank)
    (hrank : ∀ i j, rank i ≤ rank j → r j ≤ r i)
    (typeA a : ℕ → Bool) (hpair : ∀ t, typeA (2*t+1)=a t ∧ typeA (2*t+2)=a t)
    (he : ∀ s, Tendsto (fun n : ℕ =>
      ((frontierGroupCount ({0} : Finset ℕ) sig (fun t => t=s) : ℝ) +
       ∑ t ∈ Finset.range n,
        (signalOffspring (a t,sig (2*t+1),sig (2*t+2)) s -
          meanOffspring (binaryChildLaw ν r) signalOffspring (sig (binaryPick sig rank t)) s)) /
      (n : ℝ)) atTop (𝓝 0))
    (heA : ∀ s, Tendsto (fun n : ℕ =>
      (concreteInitialA sig typeA s + ∑ t ∈ Finset.range n,
        (signalAOffspring (a t,sig (2*t+1),sig (2*t+2)) s -
          meanOffspring (binaryChildLaw ν r) signalAOffspring (sig (binaryPick sig rank t)) s)) /
      (n : ℝ)) atTop (𝓝 0)) :
    (∀ v, ∃ n, binaryPick sig rank n = v) ∧
    Tendsto (fun n : ℕ => (∑ s, (((processedSignal sig rank s n).filter (fun v => typeA v)).card : ℝ))/(n : ℝ))
      atTop (𝓝 (1/2+radius ν r m)) ∧
    Tendsto (fun n : ℕ => (∑ s, (((discoveredSignal sig s n).filter (fun v => typeA v)).card : ℝ))/
      (∑ s, ((discoveredSignal sig s n).card : ℝ))) atTop (𝓝 (1/2+radius ν r m)) := by
  obtain ⟨hprefix,hhigh,hnonlow⟩ := concrete_binary_priority_queues sig rank r hrank m
  have hh := binary_priority_queue_allstep_upper ν r m hp hm hν
    (fun t => sig (binaryPick sig rank t)) rank hinj
    (fun t => (a t,sig (2*t+1),sig (2*t+2)))
    (fun s => frontierGroupCount ({0} : Finset ℕ) sig (fun t => t=s))
    (concreteInitialA sig typeA) (concreteArrived sig) (concreteTypePrefix sig typeA) 2
    (concrete_binary_arrival_accounting sig a) (concrete_A_arrival_accounting sig typeA a hpair)
    he heA (concrete_binary_class_available sig rank)
    (concrete_type_prefix_bound sig typeA) (concrete_type_prefix_monotone sig typeA)
    (concrete_type_prefix_gap sig typeA) (concrete_binary_arrived_monotone sig)
    (concrete_binary_arrived_step sig) squareException (fun i => (square_exception_exact i).mp)
    hprefix hhigh hnonlow
  refine ⟨binary_priority_exhaustive sig rank, ?_, ?_⟩
  · simpa only [concrete_processed_A_accounting] using hh.1
  · have hh' := hh.2
    simp only [discovered_signal_A_count] at hh'
    simpa only [← discovered_signal_card] using hh'

end
end ViramelisIII
