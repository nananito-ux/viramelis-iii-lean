module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ViramelisIII

/-- The lower estimate at a last nonpriority service step, valid on both sides
    of the unit-service threshold. `j` is the index just after the earlier count. -/
theorem priority_lower (t n j b Tj C e s : ℝ)
    (hj : 0 ≤ j ∧ j ≤ n) (hb : 0 ≤ b)
    (hT : t*j-e ≤ Tj) (hC : b+Tj+n-j-s ≤ C) :
    min t 1 * n - e - s ≤ C := by
  rcases le_total t 1 with ht | ht
  · rw [min_eq_left ht]
    have hp := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hj.2)
    nlinarith
  · rw [min_eq_right ht, one_mul]
    have hp := mul_nonneg (sub_nonneg.mpr ht) hj.1
    nlinarith

/-- The upper estimate from available arrivals and at most one service per step. -/
theorem priority_upper (t n b Tn C e : ℝ)
    (hb : 0 ≤ b) (he : 0 ≤ e)
    (hT : Tn ≤ t*n+e) (hC₁ : C ≤ b+Tn) (hC₂ : C ≤ n) :
    C ≤ min t 1 * n + b + e := by
  rcases le_total t 1 with ht | ht
  · rw [min_eq_left ht]
    linarith
  · rw [min_eq_right ht, one_mul]
    linarith

/-- Exact absolute deviation bound for a prefix of priorities under a sparse
    exception schedule. Arrival deviations and the exception count are explicit;
    their almost-sure bounds are separate obligations. -/
theorem priority_deviation (t n j b Tj Tn C e s : ℝ)
    (hj : 0 ≤ j ∧ j ≤ n) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hs : 0 ≤ s)
    (hlT : t*j-e ≤ Tj) (huT : Tn ≤ t*n+e)
    (hlC : b+Tj+n-j-s ≤ C) (huC : C ≤ b+Tn) (hC : C ≤ n) :
    |C-min t 1*n| ≤ b+e+s := by
  have hl := priority_lower t n j b Tj C e s hj hb hlT hlC
  have hu := priority_upper t n b Tn C e hb he huT huC hC
  rw [abs_le]
  constructor <;> linarith

end ViramelisIII
