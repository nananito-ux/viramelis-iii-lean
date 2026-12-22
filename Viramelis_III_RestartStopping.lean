module
public import Viramelis_III_BoundarySelection
public import Mathlib.Tactic

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

/-- Adding the finite processed prior of a previous phase does not
change any limiting empirical frequency of a restarted phase. -/
theorem finite_restart_frequency (counts : ℕ → ℝ) (prior : ℝ) (N : ℕ) (x : ℝ)
    (h : Tendsto (fun n : ℕ => counts n / (n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (prior + counts n) / ((N : ℝ) + n)) atTop (𝓝 x) := by
  have hn : Tendsto (fun n : ℕ => (N : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => prior / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hden := hn.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hh := (hp.add h).div hden (by simp : (0 : ℝ) + 1 ≠ 0)
  rw [zero_add, zero_add, div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hpos
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  have hNz : (N : ℝ) + n ≠ 0 := ne_of_gt (by positivity)
  change (prior / (n : ℝ) + counts n / (n : ℝ)) / ((N : ℝ)/(n : ℝ)+1) = _
  field_simp [hnz, hNz]

/-- Joint finite-target convergence ensures a visit after any exhaustion
cutoff. Thus the stopping stage can use the first such visit, rather than
assuming that arbitrarily late visits exist. -/
theorem finite_target_eventual_hit {Z : Type*} [Fintype Z]
    (xs : ℕ → Z → ℝ) (y : Z → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hlim : ∀ i, Tendsto (fun n => xs n i) atTop (𝓝 (y i))) :
    ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ ∀ i, |xs t i - y i| ≤ ε := by
  intro N
  have hclose : ∀ i, ∀ᶠ n in atTop, |xs n i - y i| ≤ ε := by
    intro i
    have hh := (hlim i).sub (tendsto_const_nhds (x := y i))
    rw [sub_self] at hh
    have hh' := hh.abs
    rw [abs_zero] at hh'
    exact hh'.eventually (Iic_mem_nhds hε)
  have hall : ∀ᶠ n in atTop, ∀ i, |xs n i - y i| ≤ ε :=
    Filter.eventually_all.2 hclose
  exact ((eventually_ge_atTop N).and hall).exists

/-- Least-hit stopping rule and its finite-prior characterization:
the stage ends by time t iff a qualifying visit occurred by t. -/
theorem first_qualified_hit (P : ℕ → Prop) (N : ℕ)
    (hex : ∃ t, N ≤ t ∧ P t) :
    ∃ T : ℕ, N ≤ T ∧ P T ∧
      (∀ t, T ≤ t ↔ ∃ k ≤ t, N ≤ k ∧ P k) := by
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro t
  constructor
  · intro ht
    exact ⟨Nat.find hex, ht, Nat.find_spec hex⟩
  · rintro ⟨k, hk, hNk, hP⟩
    exact le_trans (Nat.find_min' hex ⟨hNk,hP⟩) hk

/-- Applying the urn law after any finite prior with the corresponding
exhaustion cutoff gives a finite least-hit time for every strict target.
This lemma uses a supplied limit from the external urn theorem. -/
theorem strict_restart_first_hit {Z : Type*} [Fintype Z]
    (counts : ℕ → Z → ℝ) (prior : Z → ℝ) (N cutoff : ℕ) (x : Z → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (hurn : ∀ i, Tendsto (fun n : ℕ => counts n i / (n : ℝ)) atTop (𝓝 (x i))) :
    ∃ T : ℕ, cutoff ≤ T ∧
      (∀ i, |(prior i + counts T i) / ((N : ℝ)+T) - x i| ≤ ε) ∧
      (∀ t, T ≤ t ↔ ∃ k ≤ t, cutoff ≤ k ∧
        ∀ i, |(prior i + counts k i) / ((N : ℝ)+k) - x i| ≤ ε) := by
  exact first_qualified_hit
    (fun t => ∀ i, |(prior i + counts t i) / ((N : ℝ)+t) - x i| ≤ ε)
    cutoff (finite_target_eventual_hit (fun t i => (prior i + counts t i) / ((N : ℝ)+t))
      x ε hε (fun i => finite_restart_frequency (fun t => counts t i) (prior i) N (x i)
        (hurn i)) cutoff)

end
end ViramelisIII
