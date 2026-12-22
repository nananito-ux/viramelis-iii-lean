module
public import Viramelis_III_RecursiveHistoryMass

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

variable {A S : Type} {I R J : ℕ → Type}
variable [∀ n, Fintype (I n)] [∀ n, Fintype (R n)]
variable [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)] [Fintype A] [Fintype S]

/-- Deterministic update of hidden assignment: retain every unselected
old slot, then insert fresh lists. -/
def extendAssignment (K : FrontierKernel A S I R J) (n : ℕ)
    (h : FrontierTrace A S J n) (old : I n → A) (s : J n → S) (y : J n → A) :
    I (n+1) → A :=
  fun i => match K.join n (h, old ((K.split n h).symm none), s) i with
    | .inl r => old ((K.split n h).symm (some r))
    | .inr j => y j

omit [(n : ℕ) → Fintype (I n)] [(n : ℕ) → Fintype (R n)] [(n : ℕ) → Fintype (J n)] [(n : ℕ) → DecidableEq (J n)] [Fintype A] [Fintype S] in
/-- Revealing one selected coordinate and retaining the rest reconstructs
the original assignment exactly. -/
theorem reassemble_extended_assignment (K : FrontierKernel A S I R J) (n : ℕ)
    (h : FrontierTrace A S J n) (old : I n → A) (s : J n → S) (y : J n → A) :
    reassembleFrontier (K.split n h) (old ((K.split n h).symm none))
      (fun r => extendAssignment K n h old s y
        ((K.join n (h, old ((K.split n h).symm none), s)).symm (.inl r))) = old := by
  funext i
  unfold reassembleFrontier extendAssignment
  simp only [Equiv.apply_symm_apply]
  have hit := congrArg old ((K.split n h).symm_apply_apply i)
  cases he : (K.split n h) i <;> simpa only [he, Option.elim] using hit

omit [(n : ℕ) → Fintype (R n)] [(n : ℕ) → DecidableEq (J n)] [Fintype A] [Fintype S] in
/-- Exact one-step probability kernel for the complete hidden/observed
state. It is the product of the fresh joint list/signal laws. -/
theorem recursive_joint_extension_mass (K : FrontierKernel A S I R J) (n : ℕ)
    (h : FrontierTrace A S J n) (old : I n → A) (s : J n → S) (y : J n → A) :
    recursiveJointMass K (n+1) (h, old ((K.split n h).symm none), s)
      (extendAssignment K n h old s y) =
      recursiveJointMass K n h old *
        ∏ j, K.fresh n h (old ((K.split n h).symm none)) j (s j) (y j) := by
  rw [recursiveJointMass, reassemble_extended_assignment]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp [extendAssignment]

omit [(n : ℕ) → Fintype (R n)] in
/-- Summing all fresh list and signal outcomes recovers the full previous
joint mass. This is consistency of the complete finite experiment, not
just its observed-history marginal. -/
theorem recursive_joint_total_extension_mass (K : FrontierKernel A S I R J)
    (hf : ∀ n h a j, ∑ s : S, ∑ b : A, K.fresh n h a j s b = 1)
    (n : ℕ) (h : FrontierTrace A S J n) (old : I n → A) :
    (∑ s : J n → S, ∑ y : J n → A,
      recursiveJointMass K (n+1) (h, old ((K.split n h).symm none), s)
        (extendAssignment K n h old s y)) = recursiveJointMass K n h old := by
  simp_rw [recursive_joint_extension_mass, ← Finset.mul_sum]
  have hsum (s : J n → S) :
      (∑ y : J n → A, ∏ j, K.fresh n h (old ((K.split n h).symm none)) j (s j) (y j)) =
        ∏ j, ∑ b : A, K.fresh n h (old ((K.split n h).symm none)) j (s j) b := by
    exact (Fintype.prod_sum _).symm
  simp_rw [hsum]
  rw [finite_product_normalized (fun j s => ∑ b : A,
    K.fresh n h (old ((K.split n h).symm none)) j s b) (hf n h _), mul_one]

end
end ViramelisIII
