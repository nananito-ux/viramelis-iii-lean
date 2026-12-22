module
public import Viramelis_III_ConcreteQueueConditions

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

variable {S : Type*} [DecidableEq S]

/-- Rank of a vertex within its discovery-ordered signal class. -/
def discoveryRank (sig : ℕ → S) (s : S) (v : ℕ) : ℕ :=
  ((Finset.range v).filter (fun u => sig u=s)).card

theorem discovery_rank_strict (sig : ℕ → S) (s : S) {u v : ℕ}
    (huv : u<v) (hu : sig u=s) : discoveryRank sig s u < discoveryRank sig s v := by
  unfold discoveryRank
  apply Finset.card_lt_card
  have hsub : ((Finset.range u).filter (fun i => sig i=s)) ⊆
      ((Finset.range v).filter (fun i => sig i=s)) := by
    intro x hx
    simp only [Finset.mem_filter,Finset.mem_range] at *
    exact ⟨lt_trans hx.1 huv,hx.2⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro he
  have hh : u ∈ (Finset.range v).filter (fun i => sig i=s) := by simp [huv,hu]
  rw [← he] at hh
  simp at hh

theorem discovery_rank_injective_class (sig : ℕ → S) (s : S) {u v : ℕ}
    (hu : sig u=s) (hv : sig v=s) (h : discoveryRank sig s u=discoveryRank sig s v) :
    u=v := by
  rcases lt_trichotomy u v with hlt|heq|hlt
  · exact False.elim (ne_of_lt (discovery_rank_strict sig s hlt hu) h)
  · exact heq
  · exact False.elim (ne_of_lt (discovery_rank_strict sig s hlt hv) h.symm)

/-- A finite downward-closed set within a signal class occupies precisely
an initial prefix of discovery ranks. -/
theorem discovery_rank_image_prefix (sig : ℕ → S) (s : S) (F : Finset ℕ)
    (hclass : ∀ v ∈ F, sig v=s)
    (hdown : ∀ v ∈ F, ∀ u<v, sig u=s → u∈F) :
    F.image (discoveryRank sig s) = Finset.range F.card := by
  have hsub : F.image (discoveryRank sig s) ⊆ Finset.range F.card := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_range.mpr
    unfold discoveryRank
    apply Finset.card_lt_card
    have hh : (Finset.range v).filter (fun u => sig u=s) ⊆ F := by
      intro u hu
      exact hdown v hv u (Finset.mem_range.mp (Finset.mem_filter.mp hu).1) (Finset.mem_filter.mp hu).2
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hh,fun he => by
      have hh' : v ∈ (Finset.range v).filter (fun u => sig u=s) := he ▸ hv
      simp at hh'⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_range, Finset.card_image_of_injOn]
  intro a ha b hb he
  exact discovery_rank_injective_class sig s (hclass a ha) (hclass b hb) he

/-- Processed vertices of a fixed signal form a discovery prefix for the
concrete recursively defined rule. -/
def processedSignal {S : Type*} [DecidableEq S] (sig : ℕ → S) (rank : S → ℕ) (s : S) (n : ℕ) :=
  ((Finset.range n).image (binaryPick sig rank)).filter (fun u => sig u=s)

theorem processed_signal_is_prefix (sig : ℕ → S) (rank : S → ℕ) (s : S) (n : ℕ) :
    (processedSignal sig rank s n).image (discoveryRank sig s) =
      Finset.range (processedSignal sig rank s n).card := by
  apply discovery_rank_image_prefix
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
