module
public import Viramelis_III_BinaryBounds
public import Viramelis_III_SquareLimits

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {S : Type*} [Fintype S]

/-- Every capped allocation that fills the strictly-above-median classes
and gives no service to strictly-below-median classes attains the upper
endpoint, independently of how the median ties are resolved. -/
theorem priority_median_endpoint (ν r q : S → ℝ) (m : ℝ)
    (hp : Posterior ν r) (hq : Feasible ν q)
    (hhigh : ∀ i, m < r i → q i = 2 * ν i)
    (hlow : ∀ i, r i < m → q i = 0) :
    score q r = 1/2 + radius ν r m := by
  have he : (∑ i, (q i - ν i)) = 0 := by
    rw [Finset.sum_sub_distrib, hq.2, hp.2.1, sub_self]
  have hv : (∑ i, (q i - ν i) * (r i - m)) = score q r - 1/2 := by
    calc
      _ = ∑ i, (q i * r i - ν i * r i - (q i - ν i) * m) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, he, zero_mul,
          sub_zero, score, hp.2.2.2]
  have hr : (∑ i, (q i - ν i) * (r i - m)) = radius ν r m := by
    unfold radius
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (r i) m with h | h | h
    · rw [hlow i h, abs_of_nonpos (sub_nonpos.mpr h.le)]
      ring
    · simp [h]
    · rw [hhigh i h, abs_of_nonneg (sub_nonneg.mpr h.le)]
      ring
  linarith

/-- Prefix constraints force each above-median class to exhaust its cap,
and each below-median class to have zero service. -/
theorem priority_prefix_endpoint (ν r q : S → ℝ) (m : ℝ)
    (hp : Posterior ν r) (hq : Feasible ν q)
    (hhigh : (∑ i, if m < r i then q i else 0) = 2 * upperMass ν r m)
    (hlow : (∑ i, if r i < m then q i else 0) = 0) :
    score q r = 1/2 + radius ν r m := by
  classical
  apply priority_median_endpoint ν r q m hp hq
  · intro i hi
    have hz : (∑ j, if m < r j then (2*ν j - q j) else 0) = 0 := by
      have hh : (∑ j, if m < r j then (2*ν j - q j) else 0) =
          2 * upperMass ν r m - (∑ j, if m < r j then q j else 0) := by
        unfold upperMass
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      rw [hh, hhigh, sub_self]
    have hn : ∀ j ∈ (Finset.univ : Finset S), 0 ≤
        (if m < r j then (2*ν j - q j) else 0) := by
      intro j _
      split_ifs
      · exact sub_nonneg.mpr (hq.1 j).2
      · exact le_rfl
    have hle := Finset.single_le_sum hn (Finset.mem_univ i)
    rw [hz, ite_eq_left hi] at hle
    linarith [(hq.1 i).2]
  · intro i hi
    have hn : ∀ j ∈ (Finset.univ : Finset S), 0 ≤ (if r j < m then q j else 0) := by
      intro j _
      split_ifs
      · exact (hq.1 j).1
      · exact le_rfl
    have hle := Finset.single_le_sum hn (Finset.mem_univ i)
    rw [hlow, ite_eq_left hi] at hle
    exact le_antisymm hle (hq.1 i).1

/-- Priority on the strictly-above-median group exhausts its aggregate
arrival frequency, with only square-time exceptions. -/
theorem priority_upper_mass_limit (ν r : S → ℝ) (m : ℝ)
    (hm : IsMedian ν r m) (serve ex : ℕ → Bool) (arrive : ℕ → ℕ) (b : ℕ)
    (hs : ∀ i, ex i = true → ∃ k : ℕ, i = k*k)
    (hempty : ∀ i, ex i = false → serve i = false →
        countService serve i = b + countArrivals arrive i)
    (havailable : ∀ n, countService serve n ≤ b + countArrivals arrive n)
    (harrival : Tendsto (fun n => ((countArrivals arrive n : ℝ) -
        (2 * upperMass ν r m) * n) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (countService serve n : ℝ) / (n : ℝ)) atTop
      (𝓝 (2 * upperMass ν r m)) := by
  have h := square_priority_limit serve ex arrive b (2 * upperMass ν r m)
    hs hempty havailable harrival
  rwa [min_eq_left (by linarith [hm.1])] at h

end
end ViramelisIII
