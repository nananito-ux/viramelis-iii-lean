module
public import Viramelis_III_PriorityRank
public import Viramelis_III_OldestService

@[expose] public section
open Filter
namespace ViramelisIII
noncomputable section

/-- Discovery indices are consecutive: root 0; at step n the next two
children are 2*n+1 and 2*n+2. -/
def binaryNew (n : ℕ) : Finset ℕ := {2*n+1, 2*n+2}

def squareException (n : ℕ) : Bool := by
  classical
  exact decide (∃ k : ℕ, n=k*k)

theorem square_exception_exact (n : ℕ) :
    squareException n = true ↔ ∃ k : ℕ, n=k*k := by
  simp [squareException]

structure BinaryStage (n : ℕ) where
  frontier : Finset ℕ
  nonempty : frontier.Nonempty
  bounded : ∀ v ∈ frontier, v < 2*n+1

def binarySelect {S : Type*} (sig : ℕ → S) (rank : S → ℕ) (n : ℕ) (st : BinaryStage n) : ℕ :=
  Classical.choose (finite_priority_choice st.frontier st.nonempty sig rank id (squareException n))

theorem binary_select_spec {S : Type*} (sig : ℕ → S) (rank : S → ℕ) (n : ℕ) (st : BinaryStage n) :
    binarySelect sig rank n st ∈ st.frontier ∧
    (squareException n = true → ∀ u ∈ st.frontier, binarySelect sig rank n st ≤ u) ∧
    (squareException n = false → ∀ u ∈ st.frontier, rank (sig (binarySelect sig rank n st)) ≤ rank (sig u)) ∧
    (∀ u ∈ st.frontier, sig u = sig (binarySelect sig rank n st) → binarySelect sig rank n st ≤ u) :=
  Classical.choose_spec (finite_priority_choice st.frontier st.nonempty sig rank id (squareException n))

def binaryAdvance {S : Type*} (sig : ℕ → S) (rank : S → ℕ) (n : ℕ) (st : BinaryStage n) :
    BinaryStage (n+1) where
  frontier := st.frontier.erase (binarySelect sig rank n st) ∪ binaryNew n
  nonempty := ⟨2*n+1, by simp [binaryNew]⟩
  bounded := by
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · have hh := st.bounded v (Finset.mem_erase.mp h).2
      omega
    · simp [binaryNew] at h
      omega

def binaryStage {S : Type*} (sig : ℕ → S) (rank : S → ℕ) : ∀ n : ℕ, BinaryStage n
  | 0 => ⟨{0},⟨0,by simp⟩,by intro v hv; simp at hv; omega⟩
  | n+1 => binaryAdvance sig rank n (binaryStage sig rank n)

def binaryFrontier {S : Type*} (sig : ℕ → S) (rank : S → ℕ) (n : ℕ) :=
  (binaryStage sig rank n).frontier

def binaryPick {S : Type*} (sig : ℕ → S) (rank : S → ℕ) (n : ℕ) :=
  binarySelect sig rank n (binaryStage sig rank n)

theorem binary_frontier_update {S : Type*} (sig : ℕ → S) (rank : S → ℕ) (n : ℕ) :
    binaryFrontier sig rank (n+1) =
    (binaryFrontier sig rank n).erase (binaryPick sig rank n) ∪ binaryNew n := rfl

theorem binary_pick_mem {S : Type*} (sig : ℕ → S) (rank : S → ℕ) (n : ℕ) :
    binaryPick sig rank n ∈ binaryFrontier sig rank n :=
  (binary_select_spec sig rank n (binaryStage sig rank n)).1

theorem binary_frontier_fresh {S : Type*} (sig : ℕ → S) (rank : S → ℕ) (n : ℕ) :
    Disjoint (binaryFrontier sig rank n) (binaryNew n) := by
  rw [Finset.disjoint_left]
  intro v hv hn
  have hh := (binaryStage sig rank n).bounded v hv
  simp [binaryNew] at hn
  omega

/-- Every discovered vertex is either processed already or still on the
frontier, and never rediscovered. -/
theorem binary_frontier_characterization {S : Type*} (sig : ℕ → S) (rank : S → ℕ) :
    ∀ n v, v ∈ binaryFrontier sig rank n ↔ v < 2*n+1 ∧ ∀ t<n, binaryPick sig rank t ≠ v := by
  intro n
  induction n with
  | zero =>
    intro v
    change v ∈ ({0} : Finset ℕ) ↔ _
    simp
  | succ n ih =>
    intro v
    rw [binary_frontier_update,Finset.mem_union,Finset.mem_erase,ih]
    simp only [binaryNew,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h
      rcases h with ⟨hne,hv,hprev⟩|h|h
      · refine ⟨by omega,?_⟩
        intro t ht
        by_cases ht' : t=n
        · exact ht' ▸ hne.symm
        · exact hprev t (by omega)
      · refine ⟨by omega,?_⟩
        intro t ht
        have hbound := (binaryStage sig rank t).bounded _ (binary_pick_mem sig rank t)
        omega
      · refine ⟨by omega,?_⟩
        intro t ht
        have hbound := (binaryStage sig rank t).bounded _ (binary_pick_mem sig rank t)
        omega
    · rintro ⟨hv,hprev⟩
      by_cases h : v < 2*n+1
      · exact Or.inl ⟨(hprev n (Nat.lt_succ_self n)).symm,h,fun t ht => hprev t (by omega)⟩
      · exact Or.inr (by omega)

theorem binary_pick_injective {S : Type*} (sig : ℕ → S) (rank : S → ℕ) :
    Function.Injective (binaryPick sig rank) := by
  intro i j h
  rcases lt_trichotomy i j with hij|hij|hij
  · have hh := (binary_frontier_characterization sig rank j _).mp (binary_pick_mem sig rank j)
    exact False.elim (hh.2 i hij h)
  · exact hij
  · have hh := (binary_frontier_characterization sig rank i _).mp (binary_pick_mem sig rank i)
    exact False.elim (hh.2 j hij h.symm)

/-- No earlier vertex of the selected signal can still be unprocessed.
The service order in each signal class is its discovery order. -/
theorem binary_pick_FIFO {S : Type*} (sig : ℕ → S) (rank : S → ℕ)
    (n v : ℕ) (hv : v < binaryPick sig rank n) (hsg : sig v = sig (binaryPick sig rank n)) :
    ∃ t<n, binaryPick sig rank t = v := by
  by_contra! h
  have hb := (binaryStage sig rank n).bounded _ (binary_pick_mem sig rank n)
  have hm := (binary_frontier_characterization sig rank n v).mpr ⟨by omega,h⟩
  have hh := (binary_select_spec sig rank n (binaryStage sig rank n)).2.2.2 v hm hsg
  exact (not_le_of_gt hv) hh

/-- The actual binary rule explores every discovered vertex (hence the
whole enumerated branching tree). Infinitely many square times are
oldest-first, and each target has only finitely many earlier indices. -/
theorem binary_priority_exhaustive {S : Type*} (sig : ℕ → S) (rank : S → ℕ) (v : ℕ) :
    ∃ n, binaryPick sig rank n = v := by
  apply discovered_vertex_eventually_served (binaryPick sig rank) (fun k => (v+k)*(v+k)) v v
    (binary_pick_injective sig rank) (square_schedule_injective v)
  · intro k
    nlinarith
  · intro k hnot hne
    let n := (v+k)*(v+k)
    have hbound : v < 2*n+1 := by dsimp [n]; nlinarith
    have hm := (binary_frontier_characterization sig rank n v).mpr ⟨hbound,hnot⟩
    have he : squareException n = true := (square_exception_exact n).2 ⟨v+k,rfl⟩
    have hle := (binary_select_spec sig rank n (binaryStage sig rank n)).2.1 he v hm
    exact lt_of_le_of_ne hle hne

end
end ViramelisIII
