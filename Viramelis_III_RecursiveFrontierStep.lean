module
public import Viramelis_III_FrontierUpdate
public import Viramelis_III_SelectedMarginal

@[expose] public section
open scoped BigOperators
namespace ViramelisIII
noncomputable section

/-- Population of a fresh list together with its observed signal. -/
def jointSignalMass {A S : Type*} [Fintype A] (k : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, k s a

/-- The posterior chooses a fixed normalized default on an impossible
signal. The default does not affect the unnormalized joint law. -/
def safePosterior {A S : Type*} [Fintype A] (k : S → A → ℝ)
    (default : A → ℝ) (s : S) (a : A) : ℝ :=
  if jointSignalMass k s = 0 then default a else k s a / jointSignalMass k s

theorem safe_posterior_normalized {A S : Type*} [Fintype A]
    (k : S → A → ℝ) (default : A → ℝ) (hdefault : ∑ a, default a = 1) (s : S) :
    ∑ a, safePosterior k default s a = 1 := by
  unfold safePosterior
  by_cases h : jointSignalMass k s = 0
  · simp [h, hdefault]
  · simp only [h, ite_false, ← Finset.sum_div]
    exact div_self h

theorem safe_posterior_mass_identity {A S : Type*} [Fintype A]
    (k : S → A → ℝ) (default : A → ℝ)
    (hk : ∀ s a, 0 ≤ k s a) (s : S) (a : A) :
    k s a = jointSignalMass k s * safePosterior k default s a := by
  unfold safePosterior
  by_cases h : jointSignalMass k s = 0
  · have hh : k s a ≤ jointSignalMass k s :=
      Finset.single_le_sum (fun b _ => hk s b) (Finset.mem_univ a)
    have hz : k s a = 0 := le_antisymm (h ▸ hh) (hk s a)
    simp [h, hz]
  · simp only [h, ite_false]
    field_simp

/-- The old hidden assignment is recovered from one selected observed
value and the remaining unobserved values through the slot equivalence. -/
def reassembleFrontier {I R A : Type*} (e : I ≃ Option R)
    (selected : A) (rest : R → A) : I → A :=
  fun i => match e i with
    | none => selected
    | some j => rest j

theorem old_frontier_product_split {I R A : Type*} [Fintype I] [Fintype R]
    (e : I ≃ Option R) (w : I → A → ℝ) (a : A) (x : R → A) :
    (∏ i, w i (reassembleFrontier e a x i)) =
      w (e.symm none) a * ∏ j, w (e.symm (some j)) (x j) := by
  classical
  calc
    _ = ∏ j : Option R, w (e.symm j) (reassembleFrontier e a x (e.symm j)) := by
      exact (e.symm.prod_comp _).symm
    _ = _ := by
      rw [Fintype.prod_option]
      simp [reassembleFrontier]

/-- At each step the old frontier is split into the chosen vertex and
the remaining vertices. Fresh children get independent joint list/signal
weights. The new history mass factors out exactly, including zero mass. -/
theorem unnormalized_frontier_step {I R J K A S : Type*}
    [Fintype I] [Fintype R] [Fintype J] [Fintype K] [Fintype A]
    (e : I ≃ Option R) (f : K ≃ R ⊕ J)
    (w : I → A → ℝ) (k : J → S → A → ℝ)
    (default : A → ℝ) (hk : ∀ j s a, 0 ≤ k j s a)
    (mass : ℝ) (a : A) (s : J → S) (x : K → A) :
    mass * (∏ i, w i (reassembleFrontier e a (fun j => x (f.symm (.inl j))) i)) *
       (∏ j, k j (s j) (x (f.symm (.inr j)))) =
    (mass * w (e.symm none) a * ∏ j, jointSignalMass (k j) (s j)) *
       ∏ i, (match f i with
          | .inl j => w (e.symm (some j)) (x i)
          | .inr j => safePosterior (k j) default (s j) (x i)) := by
  classical
  rw [old_frontier_product_split]
  have hnew : (∏ i, match f i with
          | .inl j => w (e.symm (some j)) (x i)
          | .inr j => safePosterior (k j) default (s j) (x i)) =
       (∏ j, w (e.symm (some j)) (x (f.symm (.inl j)))) *
       ∏ j, safePosterior (k j) default (s j) (x (f.symm (.inr j))) := by
    calc
      _ = ∏ z : R ⊕ J, (match f (f.symm z) with
          | .inl j => w (e.symm (some j)) (x (f.symm z))
          | .inr j => safePosterior (k j) default (s j) (x (f.symm z))) := by
        exact (f.symm.prod_comp _).symm
      _ = _ := by
        rw [Fintype.prod_sum_type]
        simp
  rw [hnew]
  have hmass : (∏ j, k j (s j) (x (f.symm (.inr j)))) =
      (∏ j, jointSignalMass (k j) (s j)) *
        ∏ j, safePosterior (k j) default (s j) (x (f.symm (.inr j))) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    exact safe_posterior_mass_identity (k j) default (hk j) (s j) _
  rw [hmass]
  ring

end
end ViramelisIII
