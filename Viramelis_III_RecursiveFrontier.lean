module
public import Viramelis_III_RecursiveFrontierStep

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

/-- Complete finite observed history: prior history, revealed selected list,
and one observed signal for each fresh child slot. -/
@[reducible] def FrontierTrace (A S : Type) (J : ℕ → Type) : ℕ → Type :=
  Nat.rec (motive := fun _ => Type) Unit
    (fun n previous => previous × A × (J n → S))

/-- Finite stage model. Slot equivalences may depend on the complete
history and encode the adaptive selection and enumeration of the frontier.
Unused fresh slots can represent dummy variables. -/
structure FrontierKernel (A S : Type) (I R J : ℕ → Type) where
  split : ∀ n, FrontierTrace A S J n → (I n ≃ Option (R n))
  join : ∀ n, FrontierTrace A S J (n+1) → (I (n+1) ≃ R n ⊕ J n)
  initial : I 0 → A → ℝ
  default : A → ℝ
  fresh : ∀ n, FrontierTrace A S J n → A → J n → S → A → ℝ

variable {A S : Type} {I R J : ℕ → Type}
variable [∀ n, Fintype (I n)] [∀ n, Fintype (R n)]
variable [∀ n, Fintype (J n)] [Fintype A]

def recursiveWeights (K : FrontierKernel A S I R J) :
    ∀ n, FrontierTrace A S J n → I n → A → ℝ
  | 0, _, i, a => K.initial i a
  | n+1, h, i, a =>
    match K.join n h i with
      | .inl r => recursiveWeights K n h.1 ((K.split n h.1).symm (.some r)) a
      | .inr j => safePosterior (K.fresh n h.1 h.2.1 j) K.default (h.2.2 j) a

def recursiveHistoryMass (K : FrontierKernel A S I R J) :
    ∀ n, FrontierTrace A S J n → ℝ
  | 0, _ => 1
  | n+1, h => recursiveHistoryMass K n h.1 *
      recursiveWeights K n h.1 ((K.split n h.1).symm .none) h.2.1 *
      ∏ j, jointSignalMass (K.fresh n h.1 h.2.1 j) (h.2.2 j)

/-- Actual joint mass obtained by multiplying the previous joint mass
of the reconstructed old assignment by the fresh list/signal weights.
This recursion does not assume the hidden product invariant. -/
def recursiveJointMass (K : FrontierKernel A S I R J) :
    ∀ n, FrontierTrace A S J n → (I n → A) → ℝ
  | 0, _, x => ∏ i, K.initial i (x i)
  | n+1, h, x =>
      recursiveJointMass K n h.1
        (reassembleFrontier (K.split n h.1) h.2.1
          (fun r => x ((K.join n h).symm (.inl r)))) *
      ∏ j, K.fresh n h.1 h.2.1 j (h.2.2 j) (x ((K.join n h).symm (.inr j)))

/-- The factorization theorem holds by induction, including histories
having zero probability. The finite-stage posterior independence is a
theorem of the recursive transition mass, not an independence axiom. -/
theorem recursive_frontier_product (K : FrontierKernel A S I R J)
    (hk : ∀ n h a j s b, 0 ≤ K.fresh n h a j s b) :
    ∀ n (h : FrontierTrace A S J n) (x : I n → A),
      recursiveJointMass K n h x =
        recursiveHistoryMass K n h * ∏ i, recursiveWeights K n h i (x i) := by
  intro n
  induction n with
  | zero =>
    intros
    simp [recursiveJointMass, recursiveHistoryMass, recursiveWeights]
  | succ n ih =>
    intro h x
    rw [recursiveJointMass, ih]
    rw [unnormalized_frontier_step (K.split n h.1) (K.join n h)
      (recursiveWeights K n h.1) (K.fresh n h.1 h.2.1) K.default
      (hk n h.1 h.2.1) (recursiveHistoryMass K n h.1) h.2.1 h.2.2 x,
      recursiveHistoryMass]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [recursiveWeights]
    cases K.join n h i <;> rfl

omit [(n : ℕ) → Fintype (I n)] [(n : ℕ) → Fintype (R n)] [(n : ℕ) → Fintype (J n)] in
theorem recursive_weights_normalized (K : FrontierKernel A S I R J)
    (hi : ∀ i, ∑ a, K.initial i a = 1) (hd : ∑ a, K.default a = 1) :
    ∀ n (h : FrontierTrace A S J n) (i : I n), ∑ a, recursiveWeights K n h i a = 1 := by
  intro n
  induction n with
  | zero =>
    intro h i
    exact hi i
  | succ n ih =>
    intro h i
    simp only [recursiveWeights]
    cases he : K.join n h i with
    | inl r => simpa [he] using ih h.1 ((K.split n h.1).symm (.some r))
    | inr j =>
      simpa [he] using (safe_posterior_normalized (K.fresh n h.1 h.2.1 j) K.default hd (h.2.2 j))

/-- The history mass is exactly the marginal of the recursive joint law. -/
theorem recursive_history_marginal [∀ n, DecidableEq (I n)]
    (K : FrontierKernel A S I R J)
    (hi : ∀ i, ∑ a, K.initial i a = 1) (hd : ∑ a, K.default a = 1)
    (hk : ∀ n h a j s b, 0 ≤ K.fresh n h a j s b)
    (n : ℕ) (h : FrontierTrace A S J n) :
    (∑ x : I n → A, recursiveJointMass K n h x) = recursiveHistoryMass K n h := by
  simp_rw [recursive_frontier_product K hk]
  rw [← Finset.mul_sum, finite_product_normalized (recursiveWeights K n h)
    (recursive_weights_normalized K hi hd n h), mul_one]

end
end ViramelisIII
