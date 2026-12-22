module
public import Viramelis_III_UrnUniqueness
public import Viramelis_III_BoundarySelection

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]

omit [Nonempty Z] in
/-- The diagonal shift keeps every positive edge of the original mean
matrix when the target and surplus are strictly positive. -/
theorem shifted_generator_reachable (x : Z → ℝ) (G : Z → Z → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hb : ∀ i, 0 < surplus x G i)
    (hc : ∀ i, activity x G i ≤ c)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < G i j) i j) :
    ∀ i j, Relation.ReflTransGen (fun i j => 0 < shiftedGenerator x G c i j) i j := by
  have hedge (a b : Z) (hab : 0 < G a b) : 0 < shiftedGenerator x G c a b := by
    unfold shiftedGenerator generator
    apply add_pos_of_pos_of_nonneg
    · exact mul_pos (div_pos (hx a) (hb a)) hab
    · split_ifs
      · exact sub_nonneg.mpr (hc a)
      · exact le_rfl
  intro i j
  induction hconn i j with
  | refl => exact Relation.ReflTransGen.refl
  | tail h1 h2 ih => exact ih.tail (hedge _ _ h2)

/-- At the strict-target generator, any complex right eigenvalue of the
shifted matrix has modulus at most 1+c, and the positive left row is
unique up to scale. This is the paper-specific spectral input to the
external urn convergence theorem. -/
theorem strict_urn_spectral_certificate (x : Z → ℝ) (G : Z → Z → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hb : ∀ i, 0 < surplus x G i)
    (hG : ∀ i j, 0 ≤ G i j) (hc : ∀ i, activity x G i ≤ c)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < G i j) i j) :
    (∀ v : Z → ℂ, ∀ lam : ℂ, (∃ i, v i ≠ 0) →
      (∀ i, (∑ j, (shiftedGenerator x G c i j : ℂ) * v j) = lam * v i) →
        ‖lam‖ ≤ 1+c) ∧
    (∀ v : Z → ℝ, (∀ j, rowMul v (shiftedGenerator x G c) j = (1+c)*v j) →
      ∃ s : ℝ, ∀ i, v i = s * surplus x G i) := by
  have hn := shifted_generator_nonneg x G c (fun i => (hx i).le) hb hG hc
  have he := shifted_generator_eigenrow x G c hb
  constructor
  · intro v lam hv hright
    exact nonnegative_matrix_complex_spectral_bound
      (shiftedGenerator x G c) (surplus x G) v (1+c) lam hn hb he hright hv
  · intro v hv
    exact positive_eigenrow_unique_up_to_scale
      (shiftedGenerator x G c) (surplus x G) v (1+c) hn hb he hv
      (shifted_generator_reachable x G c hx hb hc hconn)

omit [DecidableEq Z] [Nonempty Z] in
/-- Once the standard urn theorem supplies draw limits proportional to the
activities times the normalized eigenrow, the inverse-activity construction
makes those limits exactly the desired strict target. No urn convergence
theorem is asserted inside Lean by this lemma. -/
theorem strict_target_from_urn_limit (x : Z → ℝ) (G : Z → Z → ℝ)
    (hb : ∀ i, 0 < surplus x G i) (freq : ℕ → Z → ℝ)
    (hurn : ∀ i, Tendsto (fun n => freq n i) atTop
      (𝓝 (surplus x G i * activity x G i))) :
    ∀ i, Tendsto (fun n => freq n i) atTop (𝓝 (x i)) := by
  intro i
  simpa only [activity_identity x G hb i] using hurn i

end
end ViramelisIII
