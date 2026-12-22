module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ViramelisIII

/-- An injective service order cannot choose only from finitely many predecessors
    at infinitely many oldest-first steps. Here `special` indexes those steps. -/
theorem oldest_eventual_service (pick special : ℕ → ℕ) (target k₀ : ℕ)
    (hpick : Function.Injective pick) (hspecial : Function.Injective special)
    (hafter : ∀ k, k₀ ≤ special k)
    (holdest : ∀ k, pick (special k) ≠ target → pick (special k) < target) :
    ∃ n, k₀ ≤ n ∧ pick n = target := by
  by_contra! h
  have hlt : ∀ k, pick (special k) < target := fun k => holdest k (h (special k) (hafter k))
  let f : Fin (target+1) → Fin target := fun k => ⟨pick (special k), hlt k⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    apply hspecial
    apply hpick
    exact congrArg Fin.val hab
  have hc := Fintype.card_le_of_injective f hf
  simp at hc

/-- Service at the square times has a strictly increasing schedule. -/
theorem square_schedule_injective (k₀ : ℕ) : Function.Injective (fun k : ℕ => (k₀+k)*(k₀+k)) := by
  intro a b h
  have : k₀+a = k₀+b := by nlinarith
  omega

/-- Actual oldest-first rule need only prioritize the target while it remains unserved. -/
theorem discovered_vertex_eventually_served (pick special : ℕ → ℕ) (target k₀ : ℕ)
    (hpick : Function.Injective pick) (hspecial : Function.Injective special)
    (hafter : ∀ k, k₀ ≤ special k)
    (holdest : ∀ k, (∀ j < special k, pick j ≠ target) →
        pick (special k) ≠ target → pick (special k) < target) :
    ∃ n, pick n = target := by
  by_contra! h
  obtain ⟨n, _, hn⟩ := oldest_eventual_service pick special target k₀ hpick hspecial hafter
    (fun k hk => holdest k (fun j _ => h j) hk)
  exact h n hn

end ViramelisIII
