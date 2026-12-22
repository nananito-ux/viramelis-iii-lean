module
public import Viramelis_III_StateLimits
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

/-- Boundary targets can be approached by strictly positive feasible
targets with strictly positive mean frontier surplus. -/
theorem strict_target_sequence {Z : Type*} [Fintype Z]
    (G : Z → Z → ℝ) (x u : Z → ℝ)
    (hx : StateFeasible G x) (hu : Simplex u) (hupos : ∀ i, 0 < u i)
    (hb : ∀ i, 0 < surplus u G i) :
    ∃ ys : ℕ → Z → ℝ,
      (∀ n, Simplex (ys n) ∧ (∀ i, 0 < ys n i) ∧ (∀ i, 0 < surplus (ys n) G i)) ∧
      ∀ i, Tendsto (fun n => ys n i) atTop (𝓝 (x i)) := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < t n ∧ t n ≤ 1 := by
    dsimp [t]
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have htlim : Tendsto t atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_atTop.2 (fun a => by
      filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) a)] with n hn
      linarith))
  refine ⟨fun n i => (1-t n)*x i+t n*u i, ?_, ?_⟩
  · intro n
    obtain ⟨hs, hp⟩ := strict_mixture G x u (t n) hx hu hb (ht n)
    exact ⟨hs, fun i => add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (ht n).2) (hx.1.1 i))
      (mul_pos (ht n).1 (hupos i)), hp⟩
  · intro i
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub htlim).mul_const (x i)
    have h' := htlim.mul_const (u i)
    simpa using h.add h'

/-- The diagonal stopping-stage argument: arbitrarily late visits to each
target, after that stage's prescribed exhaustion cutoff, yield one strictly
increasing sequence of visit times converging to the boundary target.
This is the deterministic selection step, not a proof of the urn law. -/
theorem boundary_diagonal_selection {Z : Type*}
    (xs ys : ℕ → Z → ℝ) (x : Z → ℝ) (cutoff : ℕ → ℕ)
    (hy : ∀ i, Tendsto (fun n => ys n i) atTop (𝓝 (x i)))
    (hvisit : ∀ n N, ∃ t : ℕ, N ≤ t ∧ cutoff n ≤ t ∧
      ∀ i, |xs t i - ys n i| ≤ 1 / ((n : ℝ)+1)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ (∀ n, cutoff n ≤ τ n) ∧
      (∀ i, Tendsto (fun n => xs (τ n) i) atTop (𝓝 (x i))) := by
  classical
  choose c hc using hvisit
  let τ : ℕ → ℕ := Nat.rec (c 0 0) (fun n prev => c (n+1) (prev+1))
  have hτ0 : τ 0 = c 0 0 := rfl
  have hτs (n : ℕ) : τ (n+1) = c (n+1) (τ n+1) := rfl
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ (fun n => by
    rw [hτs]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hc (n+1) (τ n+1)).1)
  have hcut : ∀ n, cutoff n ≤ τ n := by
    intro n
    cases n with
    | zero => exact (hc 0 0).2.1
    | succ n => exact (hc (n+1) (τ n+1)).2.1
  have hclose : ∀ n i, |xs (τ n) i - ys n i| ≤ 1 / ((n : ℝ)+1) := by
    intro n i
    cases n with
    | zero => exact (hc 0 0).2.2 i
    | succ n => exact (hc (n+1) (τ n+1)).2.2 i
  refine ⟨τ, hmono, hcut, ?_⟩
  intro i
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop.2 (fun a => by
      filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) a)] with n hn
      linarith))
  have habs : Tendsto (fun n => |xs (τ n) i - ys n i|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg _))
      (Eventually.of_forall (fun n => hclose n i)) hlim
  have hdiff : Tendsto (fun n => xs (τ n) i - ys n i) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Real.dist_eq, sub_zero] using habs
  simpa only [sub_add_cancel, zero_add] using hdiff.add (hy i)

end
end ViramelisIII
