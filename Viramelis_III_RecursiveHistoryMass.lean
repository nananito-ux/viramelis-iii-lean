module
public import Viramelis_III_RecursiveFrontier

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

instance frontierTraceFintype {A S : Type} {J : ℕ → Type}
    [Fintype A] [Fintype S] [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)] :
    ∀ n, Fintype (FrontierTrace A S J n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
      letI := frontierTraceFintype (A := A) (S := S) (J := J) n
      inferInstanceAs (Fintype (FrontierTrace A S J n × A × (J n → S)))

variable {A S : Type} {I R J : ℕ → Type}
variable [∀ n, Fintype (I n)] [Fintype A]

theorem safe_posterior_nonneg (k : S → A → ℝ) (default : A → ℝ)
    (hk : ∀ s a, 0 ≤ k s a) (hd : ∀ a, 0 ≤ default a) (s : S) (a : A) :
    0 ≤ safePosterior k default s a := by
  unfold safePosterior
  split_ifs
  · exact hd a
  · exact div_nonneg (hk s a) (Finset.sum_nonneg (fun b _ => hk s b))

omit [(n : ℕ) → Fintype (I n)] in
theorem recursive_weights_nonneg (K : FrontierKernel A S I R J)
    (hi : ∀ i a, 0 ≤ K.initial i a) (hd : ∀ a, 0 ≤ K.default a)
    (hk : ∀ n h a j s b, 0 ≤ K.fresh n h a j s b) :
    ∀ n (h : FrontierTrace A S J n) (i : I n) a, 0 ≤ recursiveWeights K n h i a := by
  intro n
  induction n with
  | zero =>
    intro h i a
    exact hi i a
  | succ n ih =>
    intro h i a
    simp only [recursiveWeights]
    cases he : K.join n h i with
    | inl r => simpa [he] using ih h.1 ((K.split n h.1).symm (.some r)) a
    | inr j =>
      simpa [he] using (safe_posterior_nonneg (K.fresh n h.1 h.2.1 j)
        K.default (hk n h.1 h.2.1 j) hd (h.2.2 j) a)

variable [∀ n, Fintype (R n)] [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)] [Fintype S]

omit [(n : ℕ) → Fintype (I n)] [(n : ℕ) → Fintype (R n)] [(n : ℕ) → DecidableEq (J n)] [Fintype S] in
theorem recursive_history_nonneg (K : FrontierKernel A S I R J)
    (hi : ∀ i a, 0 ≤ K.initial i a) (hd : ∀ a, 0 ≤ K.default a)
    (hk : ∀ n h a j s b, 0 ≤ K.fresh n h a j s b) :
    ∀ n (h : FrontierTrace A S J n), 0 ≤ recursiveHistoryMass K n h := by
  intro n
  induction n with
  | zero => intro h; simp [recursiveHistoryMass]
  | succ n ih =>
    intro h
    rw [recursiveHistoryMass]
    exact mul_nonneg (mul_nonneg (ih h.1)
      (recursive_weights_nonneg K hi hd hk n h.1 _ _))
      (Finset.prod_nonneg (fun j _ => Finset.sum_nonneg (fun b _ => hk n h.1 h.2.1 j (h.2.2 j) b)))

omit [(n : ℕ) → Fintype (I n)] [(n : ℕ) → Fintype (R n)] in
/-- The probability of each old history is exactly the sum of the masses
of its immediate history extensions. This is the finite consistency
condition for the recursive experiment. -/
theorem recursive_history_extension_mass (K : FrontierKernel A S I R J)
    (hi : ∀ i, ∑ a, K.initial i a = 1) (hd : ∑ a, K.default a = 1)
    (hf : ∀ n h a j, ∑ s : S, ∑ b : A, K.fresh n h a j s b = 1)
    (n : ℕ) (h : FrontierTrace A S J n) :
    (∑ a : A, ∑ s : J n → S, recursiveHistoryMass K (n+1) (h,a,s)) =
      recursiveHistoryMass K n h := by
  simp only [recursiveHistoryMass]
  simp_rw [← Finset.mul_sum]
  have hsignal (a : A) : (∑ s : J n → S, ∏ j, jointSignalMass (K.fresh n h a j) (s j)) = 1 := by
    exact finite_product_normalized (fun j s => jointSignalMass (K.fresh n h a j) s)
      (hf n h a)
  simp_rw [hsignal, mul_one]
  rw [← Finset.mul_sum, recursive_weights_normalized K hi hd n h _, mul_one]

omit [(n : ℕ) → Fintype (I n)] [(n : ℕ) → Fintype (R n)] in
/-- Every finite history distribution has mass one. -/
theorem recursive_history_total_mass (K : FrontierKernel A S I R J)
    (hi : ∀ i, ∑ a, K.initial i a = 1) (hd : ∑ a, K.default a = 1)
    (hf : ∀ n h a j, ∑ s : S, ∑ b : A, K.fresh n h a j s b = 1) :
    ∀ n, (∑ h : FrontierTrace A S J n, recursiveHistoryMass K n h) = 1 := by
  intro n
  induction n with
  | zero =>
    change (∑ h : Unit, recursiveHistoryMass K 0 h) = 1
    simp [recursiveHistoryMass]
  | succ n ih =>
    change (∑ h : FrontierTrace A S J n × A × (J n → S), recursiveHistoryMass K (n+1) h) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [recursive_history_extension_mass K hi hd hf]
    exact ih

end
end ViramelisIII
