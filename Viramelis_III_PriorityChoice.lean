module
public import Viramelis_III_BinaryQueueEndpoint
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace ViramelisIII
noncomputable section

/-- A finite nonempty frontier always admits the paper's choice: oldest
at an exceptional step, otherwise oldest among the best-ranked vertices. -/
theorem finite_priority_choice {V S : Type*} [DecidableEq V]
    (F : Finset V) (hF : F.Nonempty) (sig : V → S) (rank : S → ℕ)
    (born : V → ℕ) (exception : Bool) :
    ∃ v ∈ F,
      (exception = true → ∀ u ∈ F, born v ≤ born u) ∧
      (exception = false → ∀ u ∈ F, rank (sig v) ≤ rank (sig u)) ∧
      (∀ u ∈ F, sig u = sig v → born v ≤ born u) := by
  classical
  by_cases he : exception = true
  · obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image F born hF
    refine ⟨v,hv,fun _ => hmin, ?_,fun u hu _ => hmin u hu⟩
    intro h
    simp [he] at h
  · have hf : exception = false := by cases exception <;> simp_all
    obtain ⟨w,hw,hr⟩ := Finset.exists_min_image F (fun u => rank (sig u)) hF
    let G := F.filter (fun u => rank (sig u) = rank (sig w))
    have hg : G.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨hw,rfl⟩⟩
    obtain ⟨v,hv,hborn⟩ := Finset.exists_min_image G born hg
    have hv' := Finset.mem_filter.mp hv
    refine ⟨v,hv'.1, ?_, ?_, ?_⟩
    · intro h
      exact False.elim (he h)
    · intro _ u hu
      rw [hv'.2]
      exact hr u hu
    · intro u hu hsig
      exact hborn u (Finset.mem_filter.mpr ⟨hu, by rw [hsig,hv'.2]⟩)

/-- Ordinary priority service outside a rank prefix implies the prefix
is empty. -/
theorem rank_prefix_empty_of_priority {V S : Type*}
    (F : Finset V) (sig : V → S) (rank : S → ℕ) (v : V) (k : ℕ)
    (horder : ∀ u ∈ F, rank (sig v) ≤ rank (sig u))
    (hout : ¬ rank (sig v) < k) : ∀ u ∈ F, ¬ rank (sig u) < k := by
  intro u hu h
  exact hout (lt_of_le_of_lt (horder u hu) h)

/-- Descending posterior order gives the same emptiness fact for the
strict high-median group and the inclusive non-low group. -/
theorem median_groups_empty_of_priority {V S : Type*}
    (F : Finset V) (sig : V → S) (rank : S → ℕ) (r : S → ℝ)
    (horder : ∀ i j, rank i ≤ rank j → r j ≤ r i)
    (v : V) (m : ℝ)
    (hmin : ∀ u ∈ F, rank (sig v) ≤ rank (sig u)) :
    ((¬ m < r (sig v)) → ∀ u ∈ F, ¬ m < r (sig u)) ∧
    ((¬ m ≤ r (sig v)) → ∀ u ∈ F, ¬ m ≤ r (sig u)) := by
  constructor
  · intro hv u hu h
    exact hv (lt_of_lt_of_le h (horder _ _ (hmin u hu)))
  · intro hv u hu h
    exact hv (le_trans h (horder _ _ (hmin u hu)))

end
end ViramelisIII
