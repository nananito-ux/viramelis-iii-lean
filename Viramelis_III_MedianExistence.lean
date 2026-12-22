module
public import Viramelis_III_BinaryBounds
public import Mathlib.Data.Finset.Max

@[expose] public section

open scoped BigOperators
namespace ViramelisIII
noncomputable section
variable {ι : Type*} [Fintype ι]

def cumulativeMass (ν r : ι → ℝ) (m : ℝ) : ℝ :=
  ∑ i, if r i ≤ m then ν i else 0

theorem cumulative_upper_partition (ν r : ι → ℝ) (m : ℝ) :
    cumulativeMass ν r m + upperMass ν r m = ∑ i, ν i := by
  unfold cumulativeMass upperMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : r i ≤ m
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

/-- Every finite nonnegative probability mass has a weighted median in its support.
The first support value whose cumulative mass reaches one half works, including atoms
of zero mass and tied posterior scores. -/
theorem finite_median_exists (ν r : ι → ℝ)
    (_hn : ∀ i, 0 ≤ ν i) (hs : (∑ i, ν i) = 1) :
    ∃ m ∈ Finset.univ.image r, IsMedian ν r m := by
  classical
  have hι : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    have hz : (Finset.univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hz, Finset.sum_empty] at hs
    norm_num at hs
  let S : Finset ℝ := Finset.univ.image r
  have hS : S.Nonempty := hι.image r
  let R : Finset ℝ := S.filter (fun m => 1/2 ≤ cumulativeMass ν r m)
  have hR : R.Nonempty := by
    refine ⟨S.max' hS, Finset.mem_filter.mpr ⟨Finset.max'_mem S hS, ?_⟩⟩
    have hmax : ∀ i, r i ≤ S.max' hS := by
      intro i
      exact Finset.le_max' S (r i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have he : cumulativeMass ν r (S.max' hS) = 1 := by
      simp only [cumulativeMass, hmax, ite_true, hs]
    rw [he]
    norm_num
  let m := R.min' hR
  have hm := Finset.mem_filter.mp (Finset.min'_mem R hR)
  refine ⟨m, hm.1, ?_, ?_⟩
  · have hp := cumulative_upper_partition ν r m
    rw [hs] at hp
    linarith [hm.2]
  · let T := S.filter (fun v => v < m)
    by_cases hT : T.Nonempty
    · let u := T.max' hT
      have hu := Finset.mem_filter.mp (Finset.max'_mem T hT)
      have he : lowerMass ν r m = cumulativeMass ν r u := by
        unfold lowerMass cumulativeMass
        apply Finset.sum_congr rfl
        intro i hi
        have hiff : r i < m ↔ r i ≤ u := by
          constructor
          · intro h
            exact Finset.le_max' T (r i) (Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h⟩)
          · intro h
            exact lt_of_le_of_lt h hu.2
        simp only [hiff]
      have hnot : ¬ 1/2 ≤ cumulativeMass ν r u := by
        intro h
        have huR : u ∈ R := Finset.mem_filter.mpr ⟨hu.1, h⟩
        have hmin : m ≤ u := Finset.min'_le R u huR
        exact (not_lt_of_ge hmin) hu.2
      rw [he]
      exact (lt_of_not_ge hnot).le
    · have hnot : ∀ i, ¬ r i < m := by
        intro i h
        exact hT ⟨r i, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h⟩⟩
      simp [lowerMass, hnot]

theorem capped_score_interval_exists_median (ν r : ι → ℝ)
    (hp : Posterior ν r) :
    ∃ m, IsMedian ν r m ∧ ∀ a,
      (∃ q, Feasible ν q ∧ score q r = a) ↔ |a - 1/2| ≤ radius ν r m := by
  obtain ⟨m, _, hm⟩ := finite_median_exists ν r hp.1 hp.2.1
  exact ⟨m, hm, fun a => capped_score_interval ν r m a hp hm⟩

end
end ViramelisIII
