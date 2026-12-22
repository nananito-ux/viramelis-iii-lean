module
public import Viramelis_III_BinaryLift
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped BigOperators
namespace ViramelisIII
noncomputable section

/-- The radius does not depend on which weighted median is chosen. -/
theorem median_radius_independent {ι : Type*} [Fintype ι] (ν r : ι → ℝ) (m₁ m₂ : ℝ)
    (hp : Posterior ν r) (h₁ : IsMedian ν r m₁) (h₂ : IsMedian ν r m₂) :
    radius ν r m₁ = radius ν r m₂ := by
  have hn (m : ℝ) : 0 ≤ radius ν r m := by
    unfold radius
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hp.1 i) (abs_nonneg _)
  have he (m : ℝ) : |(1/2 + radius ν r m) - 1/2| = radius ν r m := by
    rw [add_sub_cancel_left, abs_of_nonneg (hn m)]
  apply le_antisymm
  · obtain ⟨q, hq, hscore⟩ := (capped_score_interval ν r m₁ (1/2 + radius ν r m₁) hp h₁).mpr (by rw [he])
    have hb := capped_deviation ν r q m₂ hp hq
    rwa [hscore, he] at hb
  · obtain ⟨q, hq, hscore⟩ := (capped_score_interval ν r m₂ (1/2 + radius ν r m₂) hp h₂).mpr (by rw [he])
    have hb := capped_deviation ν r q m₁ hp hq
    rwa [hscore, he] at hb

/-- Binary erasure experiment: signal 0 = BB, 1 = erasure, 2 = AA. -/
def erasureMass (α : ℝ) (s : Fin 3) : ℝ :=
  if s = 1 then 1-α else α/2

def erasurePosterior (s : Fin 3) : ℝ :=
  if s = 0 then 0 else if s = 1 then 1/2 else 1

theorem erasure_valid (α : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) :
    Posterior (erasureMass α) erasurePosterior ∧
    IsMedian (erasureMass α) erasurePosterior (1/2) ∧
    radius (erasureMass α) erasurePosterior (1/2) = α/2 := by
  classical
  unfold Posterior IsMedian radius upperMass lowerMass
  simp [Fin.sum_univ_succ, erasureMass, erasurePosterior]
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      split_ifs <;> linarith [hα.1, hα.2]
    · ring
    · intro i
      split_ifs <;> norm_num
    · ring
  · constructor
    · constructor <;> norm_num <;> linarith [hα.2]
    · ring

/-- The exact erasure interval, including α=0 and α=1. -/
theorem erasure_interval (α a : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) :
    (∃ xA xB, BinaryStable (erasureMass α) erasurePosterior xA xB a) ↔
    (1-α)/2 ≤ a ∧ a ≤ (1+α)/2 := by
  obtain ⟨hp, hm, hd⟩ := erasure_valid α hα
  rw [binary_stable_interval (erasureMass α) erasurePosterior (1/2) a hp hm, hd, abs_le]
  constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]

end
end ViramelisIII
