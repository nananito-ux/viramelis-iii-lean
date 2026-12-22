module
public import Viramelis_III_PriorityMedian
public import Viramelis_III_FIFOLimits
public import Mathlib.Tactic

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

/-- All finite FIFO signal classes contribute their posterior fraction
times their asymptotic service frequency to the physical type count. -/
theorem fifo_physical_limit {S : Type*} [Fintype S]
    (typePrefix served : S → ℕ → ℕ) (r q : S → ℝ)
    (hcount : ∀ i k, typePrefix i k ≤ k)
    (hprefix : ∀ i, Tendsto (fun k : ℕ => (typePrefix i k : ℝ) / (k : ℝ)) atTop (𝓝 (r i)))
    (hq : ∀ i, Tendsto (fun n : ℕ => (served i n : ℝ) / (n : ℝ)) atTop (𝓝 (q i))) :
    Tendsto (fun n : ℕ => (∑ i, (typePrefix i (served i n) : ℝ)) / (n : ℝ))
      atTop (𝓝 (score q r)) := by
  have hc : ∀ i, Tendsto (fun n : ℕ => (typePrefix i (served i n) : ℝ) / (n : ℝ))
      atTop (𝓝 (q i * r i)) := by
    intro i
    have hn : 0 ≤ q i := ge_of_tendsto (hq i)
      (Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    rcases eq_or_lt_of_le hn with hz | hp
    · have h := fifo_zero_class (typePrefix i) (served i) (hcount i)
        (by simpa only [← hz] using hq i)
      simpa only [← hz, zero_mul] using h
    · have h := fifo_positive_class (typePrefix i) (served i) (r i) (q i)
        (hprefix i) (positive_service_tendsto_atTop (served i) (q i) hp (hq i)) (hq i)
      simpa only [mul_comm] using h
  have hh := tendsto_finsetSum Finset.univ (fun i _ => hc i)
  simpa only [← Finset.sum_div, score] using hh

/-- Finite prefix service frequencies yield individual class frequencies
by successive differences; here the classes are numbered in priority order. -/
theorem priority_class_from_prefixes (cum : ℕ → ℕ → ℕ) (c : ℕ → ℝ)
    (k : ℕ)
    (hmono : ∀ n, cum k n ≤ cum (k+1) n)
    (h₁ : Tendsto (fun n : ℕ => (cum k n : ℝ)/(n : ℝ)) atTop (𝓝 (min (c k) 1)))
    (h₂ : Tendsto (fun n : ℕ => (cum (k+1) n : ℝ)/(n : ℝ)) atTop (𝓝 (min (c (k+1)) 1))) :
    Tendsto (fun n : ℕ => ((cum (k+1) n - cum k n : ℕ) : ℝ)/(n : ℝ))
      atTop (𝓝 (min (c (k+1)) 1 - min (c k) 1)) := by
  have h := h₂.sub h₁
  apply h.congr
  intro n
  rw [← sub_div, Nat.cast_sub (hmono n)]

/-- Combining the priority-median allocation with FIFO proves the exact
physical endpoint on every path satisfying the class convergence and
prefix allocation conditions. -/
theorem binary_priority_fifo_endpoint {S : Type*} [Fintype S]
    (ν r q : S → ℝ) (m : ℝ) (typePrefix served : S → ℕ → ℕ)
    (hp : Posterior ν r) (hq : Feasible ν q)
    (hhigh : (∑ i, if m < r i then q i else 0) = 2 * upperMass ν r m)
    (hlow : (∑ i, if r i < m then q i else 0) = 0)
    (hcount : ∀ i k, typePrefix i k ≤ k)
    (hprefix : ∀ i, Tendsto (fun k : ℕ => (typePrefix i k : ℝ) / (k : ℝ)) atTop (𝓝 (r i)))
    (hserved : ∀ i, Tendsto (fun n : ℕ => (served i n : ℝ) / (n : ℝ)) atTop (𝓝 (q i))) :
    Tendsto (fun n : ℕ => (∑ i, (typePrefix i (served i n) : ℝ)) / (n : ℝ))
      atTop (𝓝 (1/2 + radius ν r m)) := by
  rw [← priority_prefix_endpoint ν r q m hp hq hhigh hlow]
  exact fifo_physical_limit typePrefix served r q hcount hprefix hserved

end
end ViramelisIII
