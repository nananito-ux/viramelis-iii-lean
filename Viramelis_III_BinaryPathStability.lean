module
public import Viramelis_III_BinaryPriorityFIFO
public import Viramelis_III_DiscoveryPrefixLimit
public import Viramelis_III_BinaryChildLaw

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

def classService (pick : ℕ → S) (s : S) (n : ℕ) : ℕ :=
  countService (fun t => decide (pick t = s)) n

theorem class_service_sum (pick : ℕ → S) (n : ℕ) :
    ∑ s, classService pick s n = n := by
  induction n with
  | zero => simp [classService, countService]
  | succ n ih =>
    unfold classService at *
    simp only [countService, decide_eq_true_eq, Finset.sum_add_distrib, ih]
    simp

theorem class_service_cap_feasible (ν q : S → ℝ) (pick : ℕ → S)
    (arrive : S → ℕ → ℕ) (b : S → ℕ)
    (hq : ∀ s, Tendsto (fun n : ℕ => (classService pick s n : ℝ)/(n : ℝ))
      atTop (𝓝 (q s)))
    (ha : ∀ s, Tendsto (fun n : ℕ => (arrive s n : ℝ)/(n : ℝ)) atTop (𝓝 (2*ν s)))
    (hc : ∀ n s, classService pick s n ≤ b s + arrive s n) : Feasible ν q := by
  constructor
  · intro s
    have hnon := ge_of_tendsto (hq s)
      (Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hb : Tendsto (fun n : ℕ => (b s : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hr := hb.add (ha s)
    rw [zero_add] at hr
    refine ⟨hnon, le_of_tendsto_of_tendsto (hq s) hr ?_⟩
    exact Eventually.of_forall (fun n => by
      change (classService pick s n : ℝ)/(n:ℝ) ≤ (b s : ℝ)/(n:ℝ)+(arrive s n : ℝ)/(n:ℝ)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc n s) (Nat.cast_nonneg _))
  · have hsum := tendsto_finsetSum Finset.univ (fun s _ => hq s)
    have h1 : Tendsto (fun n : ℕ => ∑ s, (classService pick s n : ℝ)/(n : ℝ)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      symm
      rw [← Finset.sum_div, ← Nat.cast_sum, class_service_sum, div_self (by exact_mod_cast (Nat.ne_of_gt hn))]
    exact tendsto_nhds_unique hsum h1

omit [DecidableEq S] in
/-- Physical type composition of each discovery list is the overall
asymptotic A-offspring fraction a, not the posterior r(s) of that list's
signal. In particular every positive-frequency FIFO class contributes
q(s)*a to the processed type A count. -/
theorem binary_fifo_discovery_stable (ν q : S → ℝ) (a : ℝ)
    (hq : Feasible ν q)
    (typePrefix arrived served : S → ℕ → ℕ) (B : ℕ)
    (hν : ∀ s, 0 < ν s)
    (hcount : ∀ s k, typePrefix s k ≤ k)
    (hmono : ∀ s, Monotone (typePrefix s))
    (hgap : ∀ s n m, n ≤ m → typePrefix s m-typePrefix s n ≤ m-n)
    (harrmono : ∀ s, Monotone (arrived s))
    (hstep : ∀ s n, arrived s (n+1) ≤ arrived s n+B)
    (harr : ∀ s, Tendsto (fun n : ℕ => (arrived s n : ℝ)/(n : ℝ)) atTop (𝓝 (2*ν s)))
    (hA : ∀ s, Tendsto (fun n : ℕ => (typePrefix s (arrived s n) : ℝ)/(n : ℝ))
      atTop (𝓝 (2*ν s*a)))
    (hserved : ∀ s, Tendsto (fun n : ℕ => (served s n : ℝ)/(n : ℝ)) atTop (𝓝 (q s))) :
    Tendsto (fun n : ℕ => (∑ s, (typePrefix s (served s n) : ℝ))/(n : ℝ)) atTop (𝓝 a) ∧
    Tendsto (fun n : ℕ => (∑ s, (typePrefix s (arrived s n) : ℝ))/
      (∑ s, (arrived s n : ℝ))) atTop (𝓝 a) := by
  have hd : ∀ s, Tendsto (fun n : ℕ => (typePrefix s n : ℝ)/(n : ℝ)) atTop (𝓝 a) := by
    intro s
    have hpos : 0 < 2*ν s := mul_pos (by norm_num) (hν s)
    have hinf := positive_service_tendsto_atTop (arrived s) (2*ν s) hpos (harr s)
    have hratio := (hA s).div (harr s) (ne_of_gt hpos)
    have hlim : Tendsto (fun n : ℕ => (typePrefix s (arrived s n) : ℝ)/(arrived s n : ℝ))
      atTop (𝓝 a) := by
      have hh : 2*ν s*a/(2*ν s) = a := by field_simp [ne_of_gt (hν s)]
      rw [hh] at hratio
      apply hratio.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ), hinf.eventually (eventually_gt_atTop (0 : ℕ))] with n hn hs
      have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have hsz : (arrived s n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
      change ((typePrefix s (arrived s n) : ℝ)/(n:ℝ))/((arrived s n : ℝ)/(n:ℝ)) = _
      field_simp [hnz,hsz]
    exact discovery_prefix_limit (typePrefix s) (arrived s) B a (hcount s)
      (hmono s) (hgap s) (harrmono s) hinf (hstep s) hlim
  have hf := fifo_physical_limit typePrefix served (fun _ => a) q hcount hd hserved
  have hscore : score q (fun _ => a) = a := by unfold score; rw [← Finset.sum_mul, hq.2, one_mul]
  rw [hscore] at hf
  refine ⟨hf, ?_⟩
  have hm := tendsto_finsetSum Finset.univ (fun s _ => hA s)
  have hn := tendsto_finsetSum Finset.univ (fun s _ => harr s)
  have hpos : 0 < ∑ s, 2*ν s := by
    have hh : 0 < ∑ s, q s := by rw [hq.2]; norm_num
    exact lt_of_lt_of_le hh (Finset.sum_le_sum (fun s _ => (hq.1 s).2))
  have hr := hm.div hn (ne_of_gt hpos)
  rw [← Finset.sum_mul] at hr
  have hcancel : (∑ s, 2*ν s) * a / (∑ s, 2*ν s) = a := by field_simp [ne_of_gt hpos]
  rw [hcancel] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn')
  change ((∑ s, (typePrefix s (arrived s n) : ℝ)/(n:ℝ)) / (∑ s, (arrived s n : ℝ)/(n:ℝ))) = _
  simp only [← Finset.sum_div]
  by_cases hz : (∑ s, (arrived s n : ℝ)) = 0
  · simp [hz]
  · field_simp [hnz,hz]

end
end ViramelisIII
