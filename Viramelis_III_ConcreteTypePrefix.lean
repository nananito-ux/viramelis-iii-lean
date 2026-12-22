module
public import Viramelis_III_DiscoveryRank

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

variable {S : Type*} [DecidableEq S]

def discoveryAt (sig : ℕ → S) (s : S) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ v, sig v=s ∧ discoveryRank sig s v=k then Classical.choose h else 0

def concreteTypePrefix (sig : ℕ → S) (typeA : ℕ → Bool) (s : S) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, if typeA (discoveryAt sig s j) then 1 else 0

theorem discovery_at_rank (sig : ℕ → S) (s : S) (v : ℕ) (hv : sig v=s) :
    discoveryAt sig s (discoveryRank sig s v) = v := by
  classical
  unfold discoveryAt
  have he : ∃ u, sig u=s ∧ discoveryRank sig s u=discoveryRank sig s v := ⟨v,hv,rfl⟩
  rw [dite_eq_left he]
  exact discovery_rank_injective_class sig s (Classical.choose_spec he).1 hv (Classical.choose_spec he).2

theorem concrete_type_prefix_step (sig : ℕ → S) (typeA : ℕ → Bool) (s : S) (n : ℕ) :
    concreteTypePrefix sig typeA s (n+1) =
      concreteTypePrefix sig typeA s n + if typeA (discoveryAt sig s n) then 1 else 0 := by
  unfold concreteTypePrefix
  rw [Finset.sum_range_succ]

theorem concrete_type_prefix_monotone (sig : ℕ → S) (typeA : ℕ → Bool) (s : S) :
    Monotone (concreteTypePrefix sig typeA s) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [concrete_type_prefix_step]
  omega

theorem concrete_type_prefix_bound (sig : ℕ → S) (typeA : ℕ → Bool) (s : S) :
    ∀ n, concreteTypePrefix sig typeA s n ≤ n := by
  intro n
  induction n with
  | zero => simp [concreteTypePrefix]
  | succ n ih =>
    rw [concrete_type_prefix_step]
    split_ifs <;> omega

theorem concrete_type_prefix_gap (sig : ℕ → S) (typeA : ℕ → Bool) (s : S) :
    ∀ n m, n ≤ m → concreteTypePrefix sig typeA s m-concreteTypePrefix sig typeA s n ≤ m-n := by
  intro n m h
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hc := concrete_type_prefix_monotone sig typeA s hm
    rw [concrete_type_prefix_step]
    split_ifs <;> omega

/-- Physical count in any finite discovery prefix equals the count at
its class rank, with no claim about absent ranks. -/
theorem type_prefix_eq_physical_count (sig : ℕ → S) (typeA : ℕ → Bool) (s : S)
    (F : Finset ℕ) (hc : ∀ v ∈ F, sig v=s)
    (hd : ∀ v ∈ F, ∀ u<v, sig u=s → u∈F) :
    concreteTypePrefix sig typeA s F.card =
      (F.filter (fun v => typeA v)).card := by
  unfold concreteTypePrefix
  rw [← discovery_rank_image_prefix sig s F hc hd,Finset.sum_image]
  · have he : (∑ v ∈ F, if typeA (discoveryAt sig s (discoveryRank sig s v)) then 1 else 0) =
        ∑ v ∈ F, if typeA v then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [discovery_at_rank sig s v (hc v hv)]
    rw [he,Finset.sum_boole]
    rfl
  · intro a ha b hb he
    exact discovery_rank_injective_class sig s (hc a ha) (hc b hb) he

/-- The concrete FIFO policy processes an exact prefix of each signal
class; the abstract typePrefix count is the actual physical A count. -/
theorem processed_signal_A_count (sig : ℕ → S) (typeA : ℕ → Bool)
    (rank : S → ℕ) (s : S) (n : ℕ) :
    concreteTypePrefix sig typeA s (processedSignal sig rank s n).card =
      ((processedSignal sig rank s n).filter (fun v => typeA v)).card := by
  apply type_prefix_eq_physical_count
  · intro v hv
    exact (Finset.mem_filter.mp hv).2
  · intro v hv u hlu hu
    obtain ⟨t,ht,htv⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
    have ht' : t<n := Finset.mem_range.mp ht
    have hl : u < binaryPick sig rank t := htv ▸ hlu
    have hs : sig u = sig (binaryPick sig rank t) := htv ▸ ((Finset.mem_filter.mp hv).2.symm ▸ hu)
    obtain ⟨k,hk,hku⟩ := binary_pick_FIFO sig rank t u hl hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (lt_trans hk ht'),hku⟩,hu⟩

end
end ViramelisIII
