module
public import Viramelis_III_BinaryBounds

@[expose] public section

open scoped BigOperators
namespace ViramelisIII
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Physical A and B rows of the binary type–signal model. -/
def BinaryStable (ν r xA xB : ι → ℝ) (a : ℝ) : Prop :=
  (∀ i, 0 ≤ xA i ∧ 0 ≤ xB i) ∧
  (∑ i, (xA i + xB i)) = 1 ∧
  a = score (fun i => xA i + xB i) r ∧
  (∑ i, xA i) = a ∧
  (∀ i, xA i ≤ (Nat.cast (2 : ℕ) : ℝ) * a * ν i ∧ xB i ≤ (Nat.cast (2 : ℕ) : ℝ) * (1-a) * ν i)

/-- The state-space feasibility and stability equations reduce exactly to the capped simplex. -/
theorem binary_stable_lift (ν r : ι → ℝ) (a : ℝ) (hp : Posterior ν r) :
    (∃ xA xB, BinaryStable ν r xA xB a) ↔
    (∃ q, Feasible ν q ∧ score q r = a) := by
  constructor
  · rintro ⟨xA, xB, hN, hS, hScore, hA, hCap⟩
    refine ⟨fun i => xA i + xB i, ⟨?_, hS⟩, hScore.symm⟩
    intro i
    constructor
    · exact add_nonneg (hN i).1 (hN i).2
    · calc
        xA i + xB i ≤ 2*a*ν i + 2*(1-a)*ν i := add_le_add (hCap i).1 (hCap i).2
        _ = _ := by ring
  · rintro ⟨q, ⟨hQ, hS⟩, hScore⟩
    have ha0 : 0 ≤ a := by
      rw [← hScore, score]
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (hQ i).1 (hp.2.2.1 i).1
    have ha1 : a ≤ 1 := by
      rw [← hScore, score, ← hS]
      apply Finset.sum_le_sum
      intro i hi
      calc
        q i * r i ≤ q i * 1 := mul_le_mul_of_nonneg_left (hp.2.2.1 i).2 (hQ i).1
        _ = q i := mul_one _
    have ha' : 0 ≤ 1-a := sub_nonneg.mpr ha1
    let xA : ι → ℝ := fun i => a*q i
    let xB : ι → ℝ := fun i => (1-a)*q i
    have hAB : (fun i => xA i + xB i) = q := by
      funext i
      simp only [xA, xB]
      ring
    refine ⟨xA, xB, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact ⟨mul_nonneg ha0 (hQ i).1, mul_nonneg ha' (hQ i).1⟩
    · change (∑ i, (fun i => xA i + xB i) i) = 1
      rw [hAB, hS]
    · rw [hAB, hScore]
    · simp [xA, ← Finset.mul_sum, hS]
    · intro i
      constructor
      · calc
          a*q i ≤ a*(2*ν i) := mul_le_mul_of_nonneg_left (hQ i).2 ha0
          _ = 2*a*ν i := by ring
      · calc
          (1-a)*q i ≤ (1-a)*(2*ν i) := mul_le_mul_of_nonneg_left (hQ i).2 ha'
          _ = 2*(1-a)*ν i := by ring

/-- Exact interval for the algebraic state-space constraints in Theorem 4.1. -/
theorem binary_stable_interval (ν r : ι → ℝ) (m a : ℝ)
    (hp : Posterior ν r) (hm : IsMedian ν r m) :
    (∃ xA xB, BinaryStable ν r xA xB a) ↔ |a - 1/2| ≤ radius ν r m :=
  (binary_stable_lift ν r a hp).trans (capped_score_interval ν r m a hp hm)

end
end ViramelisIII
