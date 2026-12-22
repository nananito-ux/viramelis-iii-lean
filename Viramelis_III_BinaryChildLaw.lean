module
public import Viramelis_III_BinaryPriorityFIFO
public import Viramelis_III_OffspringCounts
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- At a selected signal v: AA with posterior r(v), BB otherwise;
both children's own signals have common distribution ν. -/
def binaryChildLaw (ν r : S → ℝ) (v : S) (a : Bool × S × S) : ℝ :=
  (if a.1 then r v else 1-r v) * ν a.2.1 * ν a.2.2

def signalOffspring (a : Bool × S × S) (s : S) : ℝ :=
  (if a.2.1 = s then 1 else 0) + (if a.2.2 = s then 1 else 0)

def signalAOffspring (a : Bool × S × S) (s : S) : ℝ :=
  if a.1 then signalOffspring a s else 0

omit [DecidableEq S] in
theorem binary_double_mass (ν : S → ℝ) (c : ℝ) (hν : ∑ s, ν s = 1) :
    (∑ a : S, ∑ b : S, c * ν a * ν b) = c := by
  simp_rw [← Finset.mul_sum, hν, mul_one]
  rw [← Finset.mul_sum, hν, mul_one]

omit [DecidableEq S] in
theorem binary_child_law_normalized (ν r : S → ℝ) (v : S)
    (hν : ∑ s, ν s = 1) : ∑ a, binaryChildLaw ν r v a = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, binaryChildLaw]
  change (∑ b : Bool, ∑ a : S, ∑ c : S, (if b then r v else 1-r v) * ν a * ν c) = 1
  simp_rw [binary_double_mass ν _ hν]
  rw [Fintype.sum_bool]
  simp

theorem binary_double_signal_mean (ν : S → ℝ) (c : ℝ) (s : S)
    (hν : ∑ s, ν s = 1) :
    (∑ a : S, ∑ b : S, c*ν a*ν b*((if a=s then 1 else 0)+(if b=s then 1 else 0))) =
      2*c*ν s := by
  have hh (a : S) : (∑ b : S, c*ν a*ν b*((if a=s then 1 else 0)+(if b=s then 1 else 0))) =
      c*ν a*(if a=s then 1 else 0)+c*ν a*ν s := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · calc
        _ = ∑ b : S, (c*ν a*(if a=s then 1 else 0))*ν b := by
          apply Finset.sum_congr rfl
          intro b _
          ring
        _ = _ := by rw [← Finset.mul_sum, hν, mul_one]
    · simp [mul_ite]
  simp_rw [hh]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ a : S, c*ν a*(if a=s then 1 else 0)) = c*ν s := by simp [mul_ite]
  have h2 : (∑ a : S, c*ν a*ν s) = c*ν s := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hν, mul_one]
  rw [h1,h2]
  ring

theorem binary_signal_mean (ν r : S → ℝ) (v s : S)
    (hν : ∑ s, ν s = 1) :
    meanOffspring (binaryChildLaw ν r) signalOffspring v s = 2*ν s := by
  unfold meanOffspring
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, binaryChildLaw, signalOffspring]
  change (∑ b : Bool, ∑ a : S, ∑ d : S, (if b then r v else 1-r v)*ν a*ν d*
    ((if a=s then 1 else 0)+(if d=s then 1 else 0))) = _
  simp_rw [binary_double_signal_mean ν _ s hν]
  rw [Fintype.sum_bool]
  simp; ring

theorem binary_A_signal_mean (ν r : S → ℝ) (v s : S)
    (hν : ∑ s, ν s = 1) :
    meanOffspring (binaryChildLaw ν r) signalAOffspring v s = 2*ν s*r v := by
  unfold meanOffspring
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [signalAOffspring]
  rw [Fintype.sum_prod_type]
  simp_rw [binaryChildLaw, signalOffspring, ite_true]
  change (∑ a : S, ∑ d : S, r v * ν a * ν d *
    ((if a=s then 1 else 0)+(if d=s then 1 else 0))) = _
  rw [binary_double_signal_mean ν _ s hν]
  ring

end
end ViramelisIII
