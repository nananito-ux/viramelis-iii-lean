module
public import Viramelis_III_PriorityBounds
public import Viramelis_III_PriorityService
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ViramelisIII

/-- Pathwise bound for every prefix of priority classes. The only stochastic input is
    the uniform bound on the centered arrivals. No claims about its probability are made. -/
theorem prefix_service_bound (serve ex : ℕ → Bool) (arrive : ℕ → ℕ) (b n : ℕ)
    (t e : ℝ) (he : 0 ≤ e)
    (hempty : ∀ i, ex i = false → serve i = false →
        countService serve i = b + countArrivals arrive i)
    (havailable : countService serve n ≤ b + countArrivals arrive n)
    (harrival : ∀ j ≤ n, |(countArrivals arrive j : ℝ) - t * (j : ℝ)| ≤ e) :
    |(countService serve n : ℝ) - min t 1 * (n : ℝ)| ≤ (b : ℝ) + e + 1 + (countService ex n : ℝ) := by
  have hB : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hE : 0 ≤ (countService ex n : ℝ) := Nat.cast_nonneg _
  have hC : (countService serve n : ℝ) ≤ (n : ℝ) := by exact_mod_cast countService_le serve n
  have hA : (countService serve n : ℝ) ≤ (b : ℝ) + (countArrivals arrive n : ℝ) := by exact_mod_cast havailable
  have hT : (countArrivals arrive n : ℝ) ≤ t*(n : ℝ)+e := by linarith [(abs_le.mp (harrival n le_rfl)).2]
  have hU := priority_upper t n b (countArrivals arrive n) (countService serve n) e hB he hT hA hC
  have hL : min t 1 * (n : ℝ) - e - (1 + (countService ex n : ℝ)) ≤ (countService serve n : ℝ) := by
    rcases priority_last_empty serve ex arrive b hempty n with h | ⟨j, hj, hz, hl⟩
    · have h' : (n : ℝ) ≤ (countService serve n : ℝ) + (countService ex n : ℝ) := by exact_mod_cast h
      have hm : min t 1 * (n : ℝ) ≤ (n : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right (min_le_right t 1) hN
      linarith
    · have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
      have hz' : (countService serve j : ℝ) = (b : ℝ) + (countArrivals arrive j : ℝ) := by exact_mod_cast hz
      have hl' : (n : ℝ) + (countService serve j : ℝ) ≤ (countService serve n : ℝ) + (j : ℝ) + 1 + (countService ex n : ℝ) := by exact_mod_cast hl
      have hTi : t*(j : ℝ)-e ≤ (countArrivals arrive j : ℝ) := by linarith [(abs_le.mp (harrival j hj.le)).1]
      apply priority_lower t n j b (countArrivals arrive j) (countService serve n) e (1+(countService ex n : ℝ)) ⟨hj0,hjn⟩ hB hTi
      linarith
  rw [abs_le]
  constructor <;> linarith

end ViramelisIII
