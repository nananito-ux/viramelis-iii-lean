module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ViramelisIII

/-- Number of selected prefix members through the first n service steps. -/
def countService (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => countService s n + if s n then 1 else 0

/-- Sum of arrivals through the first n service steps. -/
def countArrivals (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => countArrivals a n + a n

/-- A nonexception service outside the prefix is allowed only if its queue is empty.
    Starting at time zero, either there was no ordinary miss, or a previous ordinary miss
    gives the exact last-empty count and a lower bound from that time onwards. -/
theorem priority_last_empty (s ex : ℕ → Bool) (a : ℕ → ℕ) (b : ℕ)
    (hempty : ∀ i, ex i = false → s i = false → countService s i = b + countArrivals a i) :
    ∀ n, n ≤ countService s n + countService ex n ∨
      ∃ j < n, countService s j = b + countArrivals a j ∧
          n + countService s j ≤ countService s n + j + 1 + countService ex n := by
  intro n
  induction n with
  | zero => exact Or.inl (by simp [countService])
  | succ n ih =>
    cases hs : s n <;> cases he : ex n
    · refine Or.inr ⟨n, Nat.lt_succ_self n, hempty n he hs, ?_⟩
      simp only [countService, hs, he, Bool.false_eq_true, ite_false, add_zero]
      omega
    · rcases ih with h | ⟨j, hj, hz, h⟩
      · left
        simp [countService, hs, he]
        omega
      · right
        refine ⟨j, by omega, hz, ?_⟩
        simp [countService, hs, he]
        omega
    · rcases ih with h | ⟨j, hj, hz, h⟩
      · left
        simp [countService, hs, he]
        omega
      · right
        refine ⟨j, by omega, hz, ?_⟩
        simp [countService, hs, he]
        omega
    · rcases ih with h | ⟨j, hj, hz, h⟩
      · left
        simp [countService, hs, he]
        omega
      · right
        refine ⟨j, by omega, hz, ?_⟩
        simp [countService, hs, he]
        omega

/-- Unit service cannot process more than n vertices by step n. -/
theorem countService_le (s : ℕ → Bool) : ∀ n, countService s n ≤ n := by
  intro n
  induction n with
  | zero => simp [countService]
  | succ n ih =>
    cases h : s n <;> simp [countService, h] <;> omega

end ViramelisIII
