module
public import Viramelis_III_BinaryCorollaries
public import Viramelis_III_MedianExistence
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {S : Type*} [Fintype S]

/-- Independently keep the original signal with probability t, otherwise
replace it by a new erasure symbol. -/
def mixedSignalMass (ν : S → ℝ) (t : ℝ) : Option S → ℝ
  | none => 1-t
  | some s => t*ν s

def mixedSignalPosterior (r : S → ℝ) : Option S → ℝ
  | none => 1 / (Nat.cast (2 : ℕ) : ℝ)
  | some s => r s

theorem mixed_posterior_valid (ν r : S → ℝ) (hp : Posterior ν r)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Posterior (mixedSignalMass ν t) (mixedSignalPosterior r) := by
  constructor
  · intro s
    cases s with
    | none => exact sub_nonneg.mpr ht.2
    | some s => exact mul_nonneg ht.1 (hp.1 s)
  · refine ⟨?_, ?_, ?_⟩
    · rw [Fintype.sum_option]
      simp only [mixedSignalMass, ← Finset.mul_sum, hp.2.1, mul_one]
      ring
    · intro s
      cases s with
      | none => norm_num [mixedSignalPosterior]
      | some s => exact hp.2.2.1 s
    · rw [Fintype.sum_option]
      simp only [mixedSignalMass, mixedSignalPosterior, mul_assoc, ← Finset.mul_sum, hp.2.2.2]
      ring

/-- The mixture's absolute-deviation objective is affine in the retention
parameter for each fixed candidate median. -/
theorem mixed_radius_formula (ν r : S → ℝ) (t m : ℝ) :
    radius (mixedSignalMass ν t) (mixedSignalPosterior r) m =
      (1-t)*|1/2-m| + t*radius ν r m := by
  unfold radius
  rw [Fintype.sum_option]
  simp only [mixedSignalMass, mixedSignalPosterior, mul_assoc, ← Finset.mul_sum]
  norm_num

/-- The weighted median minimizes the absolute-deviation function. This
follows directly from the previously proved exact capped-simplex optimum. -/
theorem radius_minimized_at_median (ν r : S → ℝ) (hp : Posterior ν r)
    (m u : ℝ) (hm : IsMedian ν r m) : radius ν r m ≤ radius ν r u := by
  have hn : 0 ≤ radius ν r m := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hp.1 i) (abs_nonneg _))
  obtain ⟨q,hq,hscore⟩ := (capped_score_interval ν r m (1/2+radius ν r m) hp hm).mpr
    (by rw [add_sub_cancel_left, abs_of_nonneg hn])
  have hb := capped_deviation ν r q u hp hq
  rwa [hscore, add_sub_cancel_left, abs_of_nonneg hn] at hb

theorem radius_in_unit_interval (ν r : S → ℝ) (hp : Posterior ν r)
    (m : ℝ) (hm : m ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ radius ν r m ∧ radius ν r m ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (abs_nonneg _))
  · unfold radius
    rw [← hp.2.1]
    apply Finset.sum_le_sum
    intro i _
    have hb : |r i - m| ≤ 1 := abs_le.mpr ⟨by linarith [(hp.2.2.1 i).1, hm.2],
      by linarith [(hp.2.2.1 i).2, hm.1]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (hp.1 i)

theorem mixed_radius_lipschitz_at (ν r : S → ℝ) (hp : Posterior ν r)
    (t u m : ℝ) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    |radius (mixedSignalMass ν t) (mixedSignalPosterior r) m -
     radius (mixedSignalMass ν u) (mixedSignalPosterior r) m| ≤ |t-u| := by
  rw [mixed_radius_formula, mixed_radius_formula]
  have hdiff : (1-t)*|1/2-m| + t*radius ν r m -
      ((1-u)*|1/2-m| + u*radius ν r m) = (t-u)*(radius ν r m-|1/2-m|) := by ring
  rw [hdiff, abs_mul]
  have ha : |1/2-m| ≤ 1 := abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hb := radius_in_unit_interval ν r hp m hm
  have hc : |radius ν r m - (|1/2-m|)| ≤ 1 := abs_le.mpr
    ⟨by linarith [hb.1, ha], by linarith [hb.2, abs_nonneg (1/2-m)]⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (abs_nonneg (t-u))

theorem mixed_median_in_interval (ν r : S → ℝ) (hp : Posterior ν r)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ m ∈ Set.Icc (0 : ℝ) 1, IsMedian (mixedSignalMass ν t) (mixedSignalPosterior r) m := by
  classical
  have hv := mixed_posterior_valid ν r hp t ht
  obtain ⟨m, hm, hmed⟩ := finite_median_exists _ _ hv.1 hv.2.1
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
  exact ⟨_, hv.2.2.1 i, hmed⟩

/-- Exact optimum with a chosen median on the unit retention interval. -/
def mixedOptimalRadius (ν r : S → ℝ) (hp : Posterior ν r) (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Icc (0 : ℝ) 1 then
    radius (mixedSignalMass ν t) (mixedSignalPosterior r)
      (Classical.choose (mixed_median_in_interval ν r hp t ht))
  else 0

theorem mixed_optimal_radius_at_median (ν r : S → ℝ) (hp : Posterior ν r)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (m : ℝ)
    (hm : IsMedian (mixedSignalMass ν t) (mixedSignalPosterior r) m) :
    mixedOptimalRadius ν r hp t = radius (mixedSignalMass ν t) (mixedSignalPosterior r) m := by
  rw [mixedOptimalRadius, dite_eq_left ht]
  exact median_radius_independent _ _ _ _ (mixed_posterior_valid ν r hp t ht)
    (Classical.choose_spec (mixed_median_in_interval ν r hp t ht)).2 hm

theorem mixed_optimal_radius_lipschitz (ν r : S → ℝ) (hp : Posterior ν r) :
    LipschitzOnWith 1 (mixedOptimalRadius ν r hp) (Set.Icc (0 : ℝ) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  obtain ⟨m, hm, hmedm⟩ := mixed_median_in_interval ν r hp t ht
  obtain ⟨n, hn, hmedn⟩ := mixed_median_in_interval ν r hp u hu
  rw [mixed_optimal_radius_at_median ν r hp t ht m hmedm,
    mixed_optimal_radius_at_median ν r hp u hu n hmedn, abs_le]
  have h1 := radius_minimized_at_median _ _ (mixed_posterior_valid ν r hp t ht) m n hmedm
  have h2 := radius_minimized_at_median _ _ (mixed_posterior_valid ν r hp u hu) n m hmedn
  have h3 := abs_le.mp (mixed_radius_lipschitz_at ν r hp t u m hm)
  have h4 := abs_le.mp (mixed_radius_lipschitz_at ν r hp t u n hn)
  constructor <;> linarith

/-- The radius at retention zero is zero, and at retention one it is
the original median radius. -/
theorem mixed_optimal_radius_endpoints (ν r : S → ℝ) (hp : Posterior ν r)
    (m : ℝ) (hm : IsMedian ν r m) :
    mixedOptimalRadius ν r hp 0 = 0 ∧ mixedOptimalRadius ν r hp 1 = radius ν r m := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hm0 : IsMedian (mixedSignalMass ν 0) (mixedSignalPosterior r) (1/2) := by
    unfold IsMedian upperMass lowerMass
    rw [Fintype.sum_option, Fintype.sum_option]
    simp [mixedSignalMass, mixedSignalPosterior]
  have hm1 : IsMedian (mixedSignalMass ν 1) (mixedSignalPosterior r) m := by
    unfold IsMedian upperMass lowerMass at *
    rw [Fintype.sum_option, Fintype.sum_option]
    simpa [mixedSignalMass, mixedSignalPosterior] using hm
  constructor
  · rw [mixed_optimal_radius_at_median ν r hp 0 h0 (1/2) hm0, mixed_radius_formula]
    norm_num
  · rw [mixed_optimal_radius_at_median ν r hp 1 h1 m hm1, mixed_radius_formula]
    ring

/-- All desired deviations from zero to the original radius occur as
endpoint deviations of a degraded signal experiment (the IVT step). -/
theorem mixed_radius_attains_every_deviation (ν r : S → ℝ) (hp : Posterior ν r)
    (m : ℝ) (hm : IsMedian ν r m) (d : ℝ) (hd : 0 ≤ d ∧ d ≤ radius ν r m) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ mt,
      IsMedian (mixedSignalMass ν t) (mixedSignalPosterior r) mt ∧
      radius (mixedSignalMass ν t) (mixedSignalPosterior r) mt = d := by
  obtain ⟨h0,h1⟩ := mixed_optimal_radius_endpoints ν r hp m hm
  have hcont := (mixed_optimal_radius_lipschitz ν r hp).continuousOn
  have him := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hcont
  have hmem : d ∈ Set.Icc (mixedOptimalRadius ν r hp 0) (mixedOptimalRadius ν r hp 1) := by
    rw [h0,h1]
    exact hd
  obtain ⟨t,ht,he⟩ := him hmem
  obtain ⟨mt,_,hmt⟩ := mixed_median_in_interval ν r hp t ht
  exact ⟨t,ht,mt,hmt,(mixed_optimal_radius_at_median ν r hp t ht mt hmt).symm.trans he⟩

end
end ViramelisIII
