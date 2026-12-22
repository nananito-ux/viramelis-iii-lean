module
public import Viramelis_III_PriorityChoice
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace ViramelisIII
noncomputable section

/-- Descending score order with an injective finite tie order. -/
def priorityBefore {S : Type*} (r : S → ℝ) (tie : S → ℕ) (i j : S) : Prop :=
  r j < r i ∨ (r i = r j ∧ tie i < tie j)

theorem priority_before_trans {S : Type*} (r : S → ℝ) (tie : S → ℕ)
    {i j k : S} (hij : priorityBefore r tie i j) (hjk : priorityBefore r tie j k) :
    priorityBefore r tie i k := by
  rcases hij with h|⟨h,ht⟩ <;> rcases hjk with g|⟨g,gt⟩
  · exact Or.inl (lt_trans g h)
  · exact Or.inl (g ▸ h)
  · exact Or.inl (h ▸ g)
  · exact Or.inr ⟨h.trans g, lt_trans ht gt⟩

theorem priority_before_total {S : Type*} (r : S → ℝ) (tie : S → ℕ)
    (ht : Function.Injective tie) {i j : S} (hne : i ≠ j) :
    priorityBefore r tie i j ∨ priorityBefore r tie j i := by
  rcases lt_trichotomy (r i) (r j) with h|h|h
  · exact Or.inr (Or.inl h)
  · rcases lt_or_gt_of_ne (fun he => hne (ht he)) with hl|hg
    · exact Or.inl (Or.inr ⟨h,hl⟩)
    · exact Or.inr (Or.inr ⟨h.symm,hg⟩)
  · exact Or.inl (Or.inl h)

def priorityRank {S : Type*} [Fintype S] (r : S → ℝ) (tie : S → ℕ) (i : S) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => priorityBefore r tie j i)).card

theorem priority_rank_strict {S : Type*} [Fintype S] (r : S → ℝ) (tie : S → ℕ)
    {i j : S} (hij : priorityBefore r tie i j) :
    priorityRank r tie i < priorityRank r tie j := by
  classical
  unfold priorityRank
  apply Finset.card_lt_card
  have hins : (Finset.univ.filter (fun k => priorityBefore r tie k i)) ⊆
      (Finset.univ.filter (fun k => priorityBefore r tie k j)) := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,priority_before_trans r tie (Finset.mem_filter.mp hk).2 hij⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hins,?_⟩
  intro he
  have hm : i ∈ Finset.univ.filter (fun k => priorityBefore r tie k j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩
  rw [← he] at hm
  have hh := (Finset.mem_filter.mp hm).2
  simp [priorityBefore] at hh

/-- Any finite signal alphabet admits a fixed tie-breaking rank in
descending posterior order. -/
theorem finite_descending_rank {S : Type*} [Fintype S] (r : S → ℝ) :
    ∃ rank : S → ℕ, Function.Injective rank ∧ ∀ i j, rank i ≤ rank j → r j ≤ r i := by
  classical
  let e := Fintype.equivFin S
  let tie : S → ℕ := fun s => (e s).val
  have ht : Function.Injective tie := fun a b he => e.injective (Fin.ext he)
  refine ⟨priorityRank r tie,?_,?_⟩
  · intro i j h
    by_contra hne
    rcases priority_before_total r tie ht hne with hh|hh
    · exact ne_of_lt (priority_rank_strict r tie hh) h
    · exact ne_of_lt (priority_rank_strict r tie hh) h.symm
  · intro i j hr
    by_contra h
    have hh : priorityBefore r tie j i := Or.inl (lt_of_not_ge h)
    exact (not_le_of_gt (priority_rank_strict r tie hh)) hr

end
end ViramelisIII
