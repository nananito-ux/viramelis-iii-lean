module
public import Viramelis_III_BinaryAllStep

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The locally testable queue conditions for a priority group. -/
def priorityQueueCondition (pick : ℕ → S) (arrived : S → ℕ → ℕ) (ex : ℕ → Bool)
    (P : S → Prop) [DecidablePred P] : Prop :=
  ∃ (b : ℕ) (arrive : ℕ → ℕ),
      (∀ n, b + countArrivals arrive n = ∑ s, if P s then arrived s n else 0) ∧
      (∀ n, groupService pick P n ≤ b + countArrivals arrive n) ∧
      (∀ i, ex i = false → ¬P (pick i) →
        groupService pick P i = b + countArrivals arrive i)

omit [DecidableEq S] in
theorem queue_condition_limit (ν : S → ℝ) (pick : ℕ → S)
    (arrived : S → ℕ → ℕ) (ex : ℕ → Bool)
    (P : S → Prop) [DecidablePred P]
    (ha : ∀ s, Tendsto (fun n : ℕ => (arrived s n : ℝ)/(n : ℝ)) atTop (𝓝 (2*ν s)))
    (hs : ∀ i, ex i = true → ∃ k : ℕ, i = k*k)
    (hc : priorityQueueCondition pick arrived ex P) :
    Tendsto (fun n : ℕ => (groupService pick P n : ℝ)/(n : ℝ)) atTop
      (𝓝 (min (2*(∑ s, if P s then ν s else 0)) 1)) := by
  obtain ⟨b,arrive,hcount,havail,hempty⟩ := hc
  exact square_group_service_limit ν pick P arrived b arrive ex ha hs hcount havail hempty

/-- All-step physical stability for the upper endpoint follows directly
from the local priority queue conditions, sparse square exceptions, exact
discovery accounting and the offspring error laws. No class-convergence
hypothesis is assumed. -/
theorem binary_priority_queue_allstep_upper (ν r : S → ℝ) (m : ℝ)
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
    (ex : ℕ → Bool) (hs : ∀ i, ex i = true → ∃ k : ℕ, i = k*k)
    (hprefix : ∀ k, priorityQueueCondition pick arrived ex (fun i => rank i < k))
    (hhigh : priorityQueueCondition pick arrived ex (fun i => m < r i))
    (hnonlow : priorityQueueCondition pick arrived ex (fun i => m ≤ r i)) :
    Tendsto (fun n : ℕ => (∑ s, (typePrefix s (classService pick s n) : ℝ))/(n : ℝ))
      atTop (𝓝 (1/2+radius ν r m)) ∧
    Tendsto (fun n : ℕ => (∑ s, (typePrefix s (arrived s n) : ℝ))/
      (∑ s, (arrived s n : ℝ))) atTop (𝓝 (1/2+radius ν r m)) := by
  have ha := binary_signal_arrival_limit ν r pick actual initial hp.2.1 he
  have harr : ∀ s, Tendsto (fun n : ℕ => (arrived s n : ℝ)/(n : ℝ)) atTop (𝓝 (2*ν s)) := by
    intro s
    simpa only [← harrExact] using ha s
  have hlim := fun k => queue_condition_limit ν pick arrived ex (fun i => rank i < k)
    harr hs (hprefix k)
  have hhi := queue_condition_limit ν pick arrived ex (fun i => m < r i) harr hs hhigh
  have hhi' : (min (2*(∑ i, if m < r i then ν i else 0)) 1) = 2*upperMass ν r m := by
    change min (2*upperMass ν r m) 1 = _
    exact min_eq_left (by linarith [hm.1])
  rw [hhi'] at hhi
  have hlo := queue_condition_limit ν pick arrived ex (fun i => m ≤ r i) harr hs hnonlow
  have heq : (∑ i, if m ≤ r i then ν i else 0) + lowerMass ν r m = 1 := by
    unfold lowerMass
    rw [← Finset.sum_add_distrib, ← hp.2.1]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : r i < m <;> simp [h, le_of_not_gt]
  rw [min_eq_right (by linarith [hm.2,heq])] at hlo
  exact binary_priority_allstep_upper ν r m hp hm hν pick rank hinj actual initial initialA
    arrived typePrefix B harrExact hAExact he heA havail hcount hmono hgap harrmono hstep hlim hhi hlo

end
end ViramelisIII
