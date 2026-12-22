module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped BigOperators

namespace ViramelisIII
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Finite posterior distribution for the binary model of Theorem 4.1. -/
def Posterior (ν r : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ ν i) ∧ (∑ i, ν i) = 1 ∧
  (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧ (∑ i, ν i * r i) = 1/2

/-- Feasible signal frequencies obtained by processing one vertex and discovering two. -/
def Feasible (ν q : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ q i ∧ q i ≤ 2 * ν i) ∧ (∑ i, q i) = 1

def score (q r : ι → ℝ) : ℝ := ∑ i, q i * r i

def radius (ν r : ι → ℝ) (m : ℝ) : ℝ := ∑ i, ν i * |r i - m|

/-- The upper and lower capped-simplex bounds, the algebraic necessity in Theorem 4.1. -/
theorem capped_deviation (ν r q : ι → ℝ) (m : ℝ)
    (hp : Posterior ν r) (hq : Feasible ν q) :
    |score q r - 1/2| ≤ radius ν r m := by
  rcases hp with ⟨hn, hs, hr, hm⟩
  rcases hq with ⟨hc, hqs⟩
  have he : (∑ i, (q i - ν i)) = 0 := by rw [Finset.sum_sub_distrib, hqs, hs, sub_self]
  have hv : (∑ i, (q i - ν i) * (r i - m)) = score q r - 1/2 := by
    calc
      (∑ i, (q i - ν i) * (r i - m)) = ∑ i, (q i * r i - ν i * r i - (q i - ν i) * m) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = score q r - 1/2 := by
        simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, he, zero_mul, sub_zero, score, hm]
  rw [← hv, radius]
  calc
    |∑ i, (q i - ν i) * (r i - m)| ≤ ∑ i, |(q i - ν i) * (r i - m)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ν i * |r i - m| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [(hc i).1, (hc i).2]

/-- A zero-mean signed perturbation gives feasible frequencies. -/
theorem feasible_of_perturbation (ν h : ι → ℝ)
    (hn : ∀ i, 0 ≤ ν i) (hs : (∑ i, ν i) = 1)
    (hb : ∀ i, |h i| ≤ 1) (hz : (∑ i, ν i * h i) = 0) :
    Feasible ν (fun i => ν i * (1 + h i)) := by
  constructor
  · intro i
    have hb' := abs_le.mp (hb i)
    constructor
    · apply mul_nonneg (hn i)
      linarith
    · calc
        ν i * (1 + h i) ≤ ν i * 2 := mul_le_mul_of_nonneg_left (by linarith) (hn i)
        _ = 2 * ν i := by ring
  · simp only [mul_add, mul_one, Finset.sum_add_distrib, hs, hz, add_zero]

/-- The saturating signed perturbation realizes the upper endpoint. -/
theorem score_saturation (ν r h : ι → ℝ) (m : ℝ)
    (hp : Posterior ν r) (hz : (∑ i, ν i * h i) = 0)
    (hh : ∀ i, h i * (r i - m) = |r i - m|) :
    score (fun i => ν i * (1 + h i)) r = 1/2 + radius ν r m := by
  rcases hp with ⟨hn, hs, hr, hm⟩
  have he : ∑ i, ν i * h i * (r i - m) = radius ν r m := by
    unfold radius
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc, hh i]
  calc
    score (fun i => ν i * (1 + h i)) r =
        (∑ i, ν i * r i) + (∑ i, ν i * h i * (r i - m)) + (∑ i, ν i * h i) * m := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, score]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [hm, he, hz, zero_mul, add_zero]

/-- Convex combinations of feasible frequencies are feasible. -/
theorem feasible_mix (ν q₁ q₂ : ι → ℝ) (t : ℝ)
    (ht : 0 ≤ t ∧ t ≤ 1) (h₁ : Feasible ν q₁) (h₂ : Feasible ν q₂) :
    Feasible ν (fun i => t * q₁ i + (1 - t) * q₂ i) := by
  rcases h₁ with ⟨hb₁, hs₁⟩
  rcases h₂ with ⟨hb₂, hs₂⟩
  have ht' : 0 ≤ 1-t := by linarith [ht.2]
  constructor
  · intro i
    constructor
    · exact add_nonneg (mul_nonneg ht.1 (hb₁ i).1) (mul_nonneg ht' (hb₂ i).1)
    · calc
        _ ≤ t * (2 * ν i) + (1-t) * (2 * ν i) := add_le_add
              (mul_le_mul_of_nonneg_left (hb₁ i).2 ht.1)
              (mul_le_mul_of_nonneg_left (hb₂ i).2 ht')
        _ = _ := by ring
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs₁, hs₂]
    ring

/-- Strict upper, strict lower and tie mass for a proposed weighted median. -/
noncomputable def upperMass (ν r : ι → ℝ) (m : ℝ) : ℝ :=
  ∑ i, if m < r i then ν i else 0
noncomputable def lowerMass (ν r : ι → ℝ) (m : ℝ) : ℝ :=
  ∑ i, if r i < m then ν i else 0
noncomputable def tieMass (ν r : ι → ℝ) (m : ℝ) : ℝ :=
  ∑ i, if r i = m then ν i else 0

def IsMedian (ν r : ι → ℝ) (m : ℝ) : Prop :=
  upperMass ν r m ≤ 1/2 ∧ lowerMass ν r m ≤ 1/2

noncomputable def medianSign (ν r : ι → ℝ) (m : ℝ) (i : ι) : ℝ :=
  if m < r i then 1 else if r i < m then -1 else
    (lowerMass ν r m - upperMass ν r m) / tieMass ν r m

theorem mass_partition (ν r : ι → ℝ) (m : ℝ) :
    upperMass ν r m + lowerMass ν r m + tieMass ν r m = ∑ i, ν i := by
  unfold upperMass lowerMass tieMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases lt_trichotomy (r i) m with h | h | h
  · simp [h, ne_of_lt h, not_lt_of_ge h.le]
  · simp [h]
  · simp [h, ne_of_gt h, not_lt_of_ge h.le]

theorem tie_nonneg (ν r : ι → ℝ) (m : ℝ) (hn : ∀ i, 0 ≤ ν i) :
    0 ≤ tieMass ν r m := by
  apply Finset.sum_nonneg
  intro i hi
  split_ifs <;> simp [hn i]

theorem median_adjustment (ν r : ι → ℝ) (m : ℝ)
    (hn : ∀ i, 0 ≤ ν i) (hs : (∑ i, ν i) = 1) (hm : IsMedian ν r m) :
    |(lowerMass ν r m - upperMass ν r m) / tieMass ν r m| ≤ 1 ∧
    tieMass ν r m * ((lowerMass ν r m - upperMass ν r m) / tieMass ν r m) =
      lowerMass ν r m - upperMass ν r m := by
  have hpart := mass_partition ν r m
  rw [hs] at hpart
  rcases hm with ⟨hu, hl⟩
  have hz := tie_nonneg ν r m hn
  have hdiff : |lowerMass ν r m - upperMass ν r m| ≤ tieMass ν r m := by
    rw [abs_le]
    constructor <;> linarith
  by_cases ht : tieMass ν r m = 0
  · have hzero : lowerMass ν r m - upperMass ν r m = 0 := by
      rw [ht, abs_le] at hdiff
      linarith [hdiff.1, hdiff.2]
    simp [ht, hzero]
  · have hpos : 0 < tieMass ν r m := lt_of_le_of_ne hz (Ne.symm ht)
    constructor
    · rw [abs_div, abs_of_nonneg hz, div_le_iff₀ hpos, one_mul]
      exact hdiff
    · field_simp

/-- The median adjustment has the exact mean and sign required for upper attainment. -/
theorem medianSign_properties (ν r : ι → ℝ) (m : ℝ)
    (hp : Posterior ν r) (hm : IsMedian ν r m) :
    (∀ i, |medianSign ν r m i| ≤ 1) ∧
    (∑ i, ν i * medianSign ν r m i) = 0 ∧
    (∀ i, medianSign ν r m i * (r i - m) = |r i - m|) := by
  obtain ⟨ha, he⟩ := median_adjustment ν r m hp.1 hp.2.1 hm
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold medianSign
    split_ifs <;> simp [ha]
  · let c := (lowerMass ν r m - upperMass ν r m) / tieMass ν r m
    have hc : tieMass ν r m * c = lowerMass ν r m - upperMass ν r m := he
    calc
      (∑ i, ν i * medianSign ν r m i) =
          ∑ i, ((if m < r i then ν i else 0) - (if r i < m then ν i else 0) +
              (if r i = m then ν i else 0) * c) := by
        apply Finset.sum_congr rfl
        intro i hi
        rcases lt_trichotomy (r i) m with h | h | h
        · simp [medianSign, h, ne_of_lt h, not_lt_of_ge h.le]
        · simp [medianSign, h, c]
        · simp [medianSign, h, ne_of_gt h, not_lt_of_ge h.le]
      _ = upperMass ν r m - lowerMass ν r m + tieMass ν r m * c := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, upperMass, lowerMass, tieMass, Finset.sum_mul]
      _ = 0 := by rw [hc]; ring
  · intro i
    rcases lt_trichotomy (r i) m with h | h | h
    · simp [medianSign, h, not_lt_of_ge h.le, abs_of_nonpos (sub_nonpos.mpr h.le)]
    · simp [medianSign, h]
    · simp [medianSign, h, abs_of_nonneg (sub_nonneg.mpr h.le)]

/-- The finite-dimensional interval in Theorem 4.1, for any weighted median.
    This is not yet a stochastic all-step attainment theorem. -/
theorem capped_score_interval (ν r : ι → ℝ) (m a : ℝ)
    (hp : Posterior ν r) (hm : IsMedian ν r m) :
    (∃ q, Feasible ν q ∧ score q r = a) ↔ |a - 1/2| ≤ radius ν r m := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact capped_deviation ν r q m hp hq
  · intro ha
    obtain ⟨hb, hz, hh⟩ := medianSign_properties ν r m hp hm
    let h := medianSign ν r m
    have hb' : ∀ i, |-(h i)| ≤ 1 := by intro i; simpa using hb i
    have hz' : (∑ i, ν i * (-h i)) = 0 := by
      simp only [mul_neg, Finset.sum_neg_distrib]
      rw [hz, neg_zero]
    let qPlus : ι → ℝ := fun i => ν i * (1 + h i)
    let qMinus : ι → ℝ := fun i => ν i * (1 - h i)
    have hpPlus : Feasible ν qPlus := feasible_of_perturbation ν h hp.1 hp.2.1 hb hz
    have hpMinus : Feasible ν qMinus := by
      simpa only [qMinus, sub_eq_add_neg] using feasible_of_perturbation ν (fun i => -h i) hp.1 hp.2.1 hb' hz'
    have hscorePlus : score qPlus r = 1/2 + radius ν r m := score_saturation ν r h m hp hz hh
    have hscore_sum : score qPlus r + score qMinus r = 1 := by
      rw [score, score, ← Finset.sum_add_distrib, ← show (2 : ℝ) * (∑ i, ν i * r i) = 1 by rw [hp.2.2.2]; norm_num]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [qPlus, qMinus]
      ring
    have hscoreMinus : score qMinus r = 1/2 - radius ν r m := by linarith
    by_cases hD : radius ν r m = 0
    · refine ⟨qPlus, hpPlus, ?_⟩
      rw [hscorePlus]
      rw [hD, abs_le] at ha
      linarith [ha.1, ha.2]
    · have hDpos : 0 < radius ν r m := lt_of_le_of_ne (le_trans (abs_nonneg _) ha) (Ne.symm hD)
      let t := (a - (1/2 - radius ν r m)) / (2 * radius ν r m)
      have htden : 0 < 2 * radius ν r m := by positivity
      have ht : 0 ≤ t ∧ t ≤ 1 := by
        rw [abs_le] at ha
        dsimp [t]
        constructor
        · exact div_nonneg (by linarith [ha.1]) htden.le
        · rw [div_le_iff₀ htden]; linarith [ha.2]
      refine ⟨fun i => t * qPlus i + (1-t) * qMinus i, feasible_mix ν qPlus qMinus t ht hpPlus hpMinus, ?_⟩
      have hmixed : score (fun i => t * qPlus i + (1-t) * qMinus i) r =
          t * score qPlus r + (1-t) * score qMinus r := by
        unfold score
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [hmixed, hscorePlus, hscoreMinus]
      dsimp [t]
      field_simp
      ring

end
end ViramelisIII
