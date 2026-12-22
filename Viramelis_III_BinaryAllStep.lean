module
public import Viramelis_III_SquareGroupService

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- All-step upper endpoint of the binary theorem, once the path obeys
the priority/FIFO conditions, the square-exception queue limits, and
the two almost-sure offspring error laws. The physical convergence
uses the common discovery-list fraction a, not the signal posterior. -/
theorem binary_priority_allstep_upper (ν r : S → ℝ) (m : ℝ)
    (hp : Posterior ν r) (hm : IsMedian ν r m) (hν : ∀ s, 0 < ν s)
    (pick : ℕ → S) (rank : S → ℕ) (hinj : Function.Injective rank)
    (actual : ℕ → Bool × S × S) (initial initialA : S → ℝ)
    (arrived typePrefix : S → ℕ → ℕ) (B : ℕ)
    (harrExact : ∀ n s, (arrived s n : ℝ) =
      initial s + ∑ t ∈ Finset.range n, signalOffspring (actual t) s)
    (hAExact : ∀ n s, (typePrefix s (arrived s n) : ℝ) =
      initialA s + ∑ t ∈ Finset.range n, signalAOffspring (actual t) s)
    (he : ∀ s, Tendsto (fun n : ℕ => (initial s + ∑ t ∈ Finset.range n,
      (signalOffspring (actual t) s - meanOffspring (binaryChildLaw ν r) signalOffspring (pick t) s)) /
      (n : ℝ)) atTop (𝓝 0))
    (heA : ∀ s, Tendsto (fun n : ℕ => (initialA s + ∑ t ∈ Finset.range n,
      (signalAOffspring (actual t) s - meanOffspring (binaryChildLaw ν r) signalAOffspring (pick t) s)) /
      (n : ℝ)) atTop (𝓝 0))
    (havail : ∀ n s, classService pick s n ≤ arrived s n)
    (hcount : ∀ s k, typePrefix s k ≤ k)
    (hmono : ∀ s, Monotone (typePrefix s))
    (hgap : ∀ s n k, n ≤ k → typePrefix s k-typePrefix s n ≤ k-n)
    (harrmono : ∀ s, Monotone (arrived s))
    (hstep : ∀ s n, arrived s (n+1) ≤ arrived s n+B)
    (hlim : ∀ k, Tendsto (fun n : ℕ => (groupService pick (fun i => rank i < k) n : ℝ)/(n : ℝ))
      atTop (𝓝 (min (2*(∑ i, if rank i < k then ν i else 0)) 1)))
    (hhigh : Tendsto (fun n : ℕ => (groupService pick (fun i => m < r i) n : ℝ)/(n : ℝ))
      atTop (𝓝 (2*upperMass ν r m)))
    (hnonlow : Tendsto (fun n : ℕ => (groupService pick (fun i => m ≤ r i) n : ℝ)/(n : ℝ))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (∑ s, (typePrefix s (classService pick s n) : ℝ))/(n : ℝ))
      atTop (𝓝 (1/2+radius ν r m)) ∧
    Tendsto (fun n : ℕ => (∑ s, (typePrefix s (arrived s n) : ℝ))/
      (∑ s, (arrived s n : ℝ))) atTop (𝓝 (1/2+radius ν r m)) := by
  obtain ⟨q,hq⟩ := all_priority_class_limits pick rank hinj ν hlim
  have ha := binary_arrival_limits ν r q pick actual initial initialA hp.2.1 hq he heA
  have harr : ∀ s, Tendsto (fun n : ℕ => (arrived s n : ℝ)/(n : ℝ)) atTop (𝓝 (2*ν s)) := by
    intro s
    simpa only [← harrExact] using ha.1 s
  have hA : ∀ s, Tendsto (fun n : ℕ => (typePrefix s (arrived s n) : ℝ)/(n : ℝ))
      atTop (𝓝 (2*ν s*score q r)) := by
    intro s
    simpa only [← hAExact] using ha.2 s
  have hqf := class_service_cap_feasible ν q pick arrived (fun _ => 0) hq harr
    (fun n s => by simpa using havail n s)
  have heq := priority_group_endpoint ν r q m hp hm hqf pick hq hhigh hnonlow
  have hh := binary_fifo_discovery_stable ν q (score q r) hqf typePrefix arrived
    (fun s n => classService pick s n) B hν hcount hmono hgap harrmono hstep harr hA hq
  rwa [heq] at hh

end
end ViramelisIII
