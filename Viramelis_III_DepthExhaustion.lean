module
public import Viramelis_III_RestartStages
public import Mathlib.Tactic

@[expose] public section
namespace ViramelisIII
noncomputable section

/-- An ancestor-closed finite depth target that is not yet processed
contains an available frontier vertex: follow parents to the first
unprocessed ancestor. -/
theorem shallow_target_has_frontier {V : Type*} [DecidableEq V]
    (target processed frontier : Finset V) (parent : V → Option V) (depth : V → ℕ)
    (hclosed : ∀ v ∈ target, ∀ u, parent v = some u → u ∈ target)
    (hdepth : ∀ v u, parent v = some u → depth u < depth v)
    (hfront : ∀ v ∈ target, v ∉ processed →
      (parent v = none ∨ ∃ u ∈ processed, parent v = some u) → v ∈ frontier)
    (v : V) (hv : v ∈ target) (hnot : v ∉ processed) :
    ∃ u ∈ target, u ∈ frontier := by
  induction hd : depth v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    cases he : parent v with
    | none => exact ⟨v,hv,hfront v hv hnot (Or.inl he)⟩
    | some u =>
      by_cases hu : u ∈ processed
      · exact ⟨v,hv,hfront v hv hnot (Or.inr ⟨u,hu,he⟩)⟩
      · have ht := hclosed v hv u he
        exact ih (depth u) (by rw [← hd]; exact hdepth v u he) u ht hu rfl

/-- A finite forced-depth clearing phase finishes after finitely many
distinct services: until completion every selected vertex belongs to the
finite depth target. -/
theorem finite_forced_phase_finishes {V : Type*} [DecidableEq V]
    (target : Finset V) (pick : ℕ → V) (done : ℕ → Prop) (N : ℕ)
    (hinj : Function.Injective pick)
    (hchoice : ∀ n, N ≤ n → ¬ done n → pick n ∈ target) :
    ∃ t, N ≤ t ∧ t ≤ N + target.card ∧ done t := by
  classical
  by_contra! h
  let f : Fin (target.card+1) → {v // v ∈ target} :=
    fun k => ⟨pick (N+k),hchoice _ (by omega) (h _ (by omega) (by omega))⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have hh := hinj (congrArg Subtype.val he)
    exact Nat.add_left_cancel hh
  have hc := Fintype.card_le_of_injective f hf
  simp at hc

/-- In a depth-clearing phase, shallowest-available service belongs to the
depth target until it is processed, assuming that target consists exactly
of vertices at depth at most k. -/
theorem shallowest_choice_in_target {V : Type*} [DecidableEq V]
    (target processed frontier : Finset V) (parent : V → Option V) (depth : V → ℕ)
    (k : ℕ) (v : V) (_hv : v ∈ frontier)
    (hclosed : ∀ v ∈ target, ∀ u, parent v = some u → u ∈ target)
    (hdepth : ∀ v u, parent v = some u → depth u < depth v)
    (hfront : ∀ v ∈ target, v ∉ processed →
      (parent v = none ∨ ∃ u ∈ processed, parent v = some u) → v ∈ frontier)
    (hcut : ∀ u, u ∈ target ↔ depth u ≤ k) (hmin : ∀ u ∈ frontier, depth v ≤ depth u)
    (hnot : ¬target ⊆ processed) :
    v ∈ target := by
  classical
  have h : ∃ w ∈ target, w ∉ processed := by
    by_contra! hn
    exact hnot hn
  obtain ⟨w,hw,hwp⟩ := h
  obtain ⟨u,hu,huf⟩ := shallow_target_has_frontier target processed frontier parent depth hclosed hdepth hfront w hw hwp
  exact (hcut v).mpr (le_trans (hmin u huf) ((hcut u).mp hu))

end
end ViramelisIII
