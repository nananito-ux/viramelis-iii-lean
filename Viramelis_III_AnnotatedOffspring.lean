module
public import Viramelis_III_PriorityChoice
public import Viramelis_III_SelectedMarginal

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

variable {Z P A J S : Type*}
variable [Fintype A] [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
variable [DecidableEq P]

/-- Pad an ordered finite offspring list by absent slots, and annotate
each actual child by an independent signal drawn according to its type.
Unused slots carry an arbitrary normalized dummy law. -/
def annotatedListLaw (p : Z → A → ℝ) (child : A → J → Option P)
    (signal : Option P → S → ℝ) (z : Z) (a : A × (J → S)) : ℝ :=
  p z a.1 * ∏ j, signal (child a.1 j) (a.2 j)

def physicalOffspringCount (child : A → J → Option P) (a : A) (i : P) : ℝ :=
  ∑ j, if child a j = some i then 1 else 0

def markedOffspringCount (child : A → J → Option P) (a : A × (J → S)) (w : P × S) : ℝ :=
  ∑ j, if child a.1 j = some w.1 ∧ a.2 j = w.2 then 1 else 0

omit [DecidableEq P] [DecidableEq S] in
theorem annotated_list_mass_one (p : Z → A → ℝ) (child : A → J → Option P)
    (signal : Option P → S → ℝ) (z : Z)
    (hp : ∑ a, p z a = 1) (hs : ∀ i, ∑ s, signal i s = 1) :
    ∑ a, annotatedListLaw p child signal z a = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [annotatedListLaw, ← Finset.mul_sum]
  have h (a : A) : (∑ x : J → S, ∏ j, signal (child a j) (x j)) = 1 :=
    finite_product_normalized (fun j s => signal (child a j) s) (fun j => hs (child a j))
  simp_rw [h, mul_one]
  exact hp

omit [Fintype A] in
/-- Summing over the fresh child signal assignment leaves the original
offspring count times the type-specific signal probability. -/
theorem marked_count_conditional_mean (child : A → J → Option P)
    (signal : Option P → S → ℝ) (hs : ∀ i, ∑ s, signal i s = 1)
    (a : A) (i : P) (t : S) :
    (∑ x : J → S, (∏ j, signal (child a j) (x j)) *
       markedOffspringCount child (a,x) (i,t)) =
      physicalOffspringCount child a i * signal (some i) t := by
  unfold markedOffspringCount physicalOffspringCount
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : child a j = some i
  · simp only [h, true_and, ite_true, one_mul, mul_ite, mul_one, mul_zero]
    have hm := finite_selected_marginal (fun k s => signal (child a k) s)
      (fun k => hs (child a k)) j t
    simpa only [h] using hm
  · simp [h]

/-- Exact G entry of the paper: the expected marked child count at state
(i,t) equals the conditional physical child count at i times its signal
probability, without assuming independent physical sibling types. -/
theorem annotated_mean_matrix (p : P × S → A → ℝ) (child : A → J → Option P)
    (signal : Option P → S → ℝ) (hs : ∀ i, ∑ s, signal i s = 1)
    (z : P × S) (i : P) (t : S) :
    meanOffspring (annotatedListLaw p child signal) (markedOffspringCount child) z (i,t) =
      (∑ a, p z a * physicalOffspringCount child a i) * signal (some i) t := by
  unfold meanOffspring
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [annotatedListLaw, mul_assoc]
  rw [← Finset.mul_sum, marked_count_conditional_mean child signal hs]

end
end ViramelisIII
