module
public import Viramelis_III_AnnotatedOffspring
public import Viramelis_III_RecursiveFrontier
public import Viramelis_III_RecursiveTreeLimits
public import Viramelis_III_PhysicalWitness
public import Viramelis_III_StrictUrnCertificate
public import Viramelis_III_BinaryLift
public import Viramelis_III_BinaryQueueEndpoint
public import Viramelis_III_BinaryMixtureRadius
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace PalomarIII
open ViramelisIII
noncomputable section
section
variable {Z P A J S : Type*}
variable [Fintype A] [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
variable [DecidableEq P]
theorem annotated_mean_matrix (p : P × S → A → ℝ) (child : A → J → Option P)
    (signal : Option P → S → ℝ) (hs : ∀ i, ∑ s, signal i s = 1)
    (z : P × S) (i : P) (t : S) :
    meanOffspring (annotatedListLaw p child signal) (markedOffspringCount child) z (i,t) =
      (∑ a, p z a * physicalOffspringCount child a i) * signal (some i) t := by
  exact ViramelisIII.annotated_mean_matrix p child signal hs z i t
end

section
variable {A S : Type} {I R J : ℕ → Type}
variable [∀ n, Fintype (I n)] [∀ n, Fintype (R n)]
variable [∀ n, Fintype (J n)] [Fintype A]
theorem recursive_frontier_product (K : FrontierKernel A S I R J)
    (hk : ∀ n h a j s b, 0 ≤ K.fresh n h a j s b) :
    ∀ n (h : FrontierTrace A S J n) (x : I n → A),
      recursiveJointMass K n h x =
        recursiveHistoryMass K n h * ∏ i, recursiveWeights K n h i (x i) := by
  exact ViramelisIII.recursive_frontier_product K hk
end

section
variable {A S Z P : Type} {I R J : ℕ → Type}
variable [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
variable [∀ n, Fintype (R n)] [∀ n, Fintype (J n)]
variable [∀ n, DecidableEq (J n)] [Fintype A] [DecidableEq A] [Fintype S] [Fintype Z] [DecidableEq Z]
theorem realized_recursive_tree_limits {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : FrontierKernel A S I R J)
    (hi : ∀ i, ∑ a, K.initial i a = 1) (hd : ∑ a, K.default a = 1)
    (hk : ∀ n h a j s b, 0 ≤ K.fresh n h a j s b)
    (hist : ∀ n, Ω → FrontierTrace A S J n) (hidden : ∀ n, Ω → I n → A)
    (out : ℕ → Ω → A)
    (hm : ∀ n, MeasurableSpace.comap (hist n) ⊤ ≤ m0)
    (hmeas : ∀ n h x, MeasurableSet {ω | hist n ω = h ∧ hidden n ω = x})
    (hlaw : ∀ n h x, μ.real {ω | hist n ω = h ∧ hidden n ω = x} =
      recursiveJointMass K n h x)
    (hprev : ∀ n ω, (hist (n+1) ω).1 = hist n ω)
    (hreveal : ∀ n ω, (hist (n+1) ω).2.1 = out n ω)
    (hout : ∀ n ω, out n ω = hidden n ω ((K.split n (hist n ω)).symm none))
    (pick : ∀ n, FrontierTrace A S J n → Z)
    (p : Z → A → ℝ) (offspring : A → Z → ℝ) (initial : Z → ℝ)
    (hp : ∀ i, ∑ a, p i a = 1)
    (hstate : ∀ n h a, recursiveWeights K n h ((K.split n h).symm none) a = p (pick n h) a)
    (front : Ω → ℕ → Z → ℝ)
    (hzero : ∀ ω j, front ω 0 j = initial j)
    (hstep : ∀ ω n j, front ω (n+1) j = front ω n j + offspring (out n ω) j -
      (if pick n (hist n ω) = j then 1 else 0))
    (hnonneg : ∀ᵐ ω ∂μ, ∀ n j, 0 ≤ front ω n j)
    (L : Z → P → ℝ) :
    ∀ᵐ ω ∂μ, ∀ (τ : ℕ → ℕ) (x : Z → ℝ),
      Tendsto τ atTop atTop →
      (∀ j, Tendsto (fun k => normalizedProcessed (fun t => pick t (hist t ω)) (τ k) j)
        atTop (𝓝 (x j))) →
      StateFeasible (meanOffspring p offspring) x ∧
      ((∀ j, Tendsto (fun k =>
          project (expandedCounts (fun t => offspring (out t ω)) initial (τ k)) L j /
            total (expandedCounts (fun t => offspring (out t ω)) initial (τ k)) -
          project (normalizedProcessed (fun t => pick t (hist t ω)) (τ k)) L j)
          atTop (𝓝 0)) ↔
        (∀ j, project (rowMul x (meanOffspring p offspring)) L j =
          total (rowMul x (meanOffspring p offspring)) * project x L j)) := by
  exact ViramelisIII.realized_recursive_tree_limits μ K hi hd hk hist hidden out hm hmeas hlaw hprev hreveal hout pick p offspring initial hp hstate front hzero hstep hnonneg L
end

section
variable {Z P : Type*} [Fintype Z] [DecidableEq Z]
theorem physical_limit_has_state_witness (pick : ℕ → Z) (G : Z → Z → ℝ)
    (actual : ℕ → Z → ℝ) (initial : Z → ℝ) (L : Z → P → ℝ)
    (τ : ℕ → ℕ) (hτ : Tendsto τ atTop atTop) (y : P → ℝ)
    (he : ∀ j, Tendsto (fun n => (initial j + ∑ t ∈ Finset.range n,
        (actual t j - G (pick t) j)) / (n : ℝ)) atTop (𝓝 0))
    (hfront : ∀ n j, 0 ≤ expandedCounts actual initial n j - processedRow pick n j)
    (hy : ∀ j, Tendsto (fun k => project (normalizedProcessed pick (τ k)) L j) atTop (𝓝 (y j)))
    (hs : ∀ j, Tendsto (fun k => project (expandedCounts actual initial (τ k)) L j /
      total (expandedCounts actual initial (τ k)) -
        project (normalizedProcessed pick (τ k)) L j) atTop (𝓝 0)) :
    ∃ x : Z → ℝ, StateFeasible G x ∧ (∀ j, project x L j = y j) ∧
      ∀ j, project (rowMul x G) L j = total (rowMul x G) * project x L j := by
  exact ViramelisIII.physical_limit_has_state_witness pick G actual initial L τ hτ y he hfront hy hs
end

section
variable {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
theorem strict_urn_spectral_certificate (x : Z → ℝ) (G : Z → Z → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i) (hb : ∀ i, 0 < surplus x G i)
    (hG : ∀ i j, 0 ≤ G i j) (hc : ∀ i, activity x G i ≤ c)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < G i j) i j) :
    (∀ v : Z → ℂ, ∀ lam : ℂ, (∃ i, v i ≠ 0) →
      (∀ i, (∑ j, (shiftedGenerator x G c i j : ℂ) * v j) = lam * v i) →
        ‖lam‖ ≤ 1+c) ∧
    (∀ v : Z → ℝ, (∀ j, rowMul v (shiftedGenerator x G c) j = (1+c)*v j) →
      ∃ s : ℝ, ∀ i, v i = s * surplus x G i) := by
  exact ViramelisIII.strict_urn_spectral_certificate x G c hx hb hG hc hconn
end

section
variable {ι : Type*} [Fintype ι]
theorem binary_stable_interval (ν r : ι → ℝ) (m a : ℝ)
    (hp : Posterior ν r) (hm : IsMedian ν r m) :
    (∃ xA xB, BinaryStable ν r xA xB a) ↔ |a - 1/2| ≤ radius ν r m := by
  exact ViramelisIII.binary_stable_interval ν r m a hp hm
end

section
variable {S : Type*} [Fintype S] [DecidableEq S]
theorem binary_priority_queue_allstep_upper (ν r : S → ℝ) (m : ℝ)
    (hp : Posterior ν r) (hm : IsMedian ν r m) (hν : ∀ s, 0 < ν s)
    (pick : ℕ → S) (rank : S → ℕ) (hinj : Function.Injective rank)
    (actual : ℕ → Bool × S × S) (initial initialA : S → ℝ)
    (arrived typePrefix : S → ℕ → ℕ) (B : ℕ)
    (harrExact : ∀ n s, (arrived s n : ℝ) =
      initial s + ∑ t ∈ Finset.range n, signalOffspring (actual t) s)
    (hAExact : ∀ n s, (typePrefix s (arrived s n) : ℝ) =
      initialA s + ∑ t ∈ Finset.range n, signalAOffspring (actual t) s)
    (he : ∀ s, Tendsto (fun n : ℕ => (initial s + ∑ t ∈ Finset.range n,
      (signalOffspring (actual t) s - meanOffspring (binaryChildLaw ν r) signalOffspring (pick t) s)) /
      (n : ℝ)) atTop (𝓝 0))
    (heA : ∀ s, Tendsto (fun n : ℕ => (initialA s + ∑ t ∈ Finset.range n,
      (signalAOffspring (actual t) s - meanOffspring (binaryChildLaw ν r) signalAOffspring (pick t) s)) /
      (n : ℝ)) atTop (𝓝 0))
    (havail : ∀ n s, classService pick s n ≤ arrived s n)
    (hcount : ∀ s k, typePrefix s k ≤ k)
    (hmono : ∀ s, Monotone (typePrefix s))
    (hgap : ∀ s n k, n ≤ k → typePrefix s k-typePrefix s n ≤ k-n)
    (harrmono : ∀ s, Monotone (arrived s))
    (hstep : ∀ s n, arrived s (n+1) ≤ arrived s n+B)
    (ex : ℕ → Bool) (hs : ∀ i, ex i = true → ∃ k : ℕ, i = k*k)
    (hprefix : ∀ k, priorityQueueCondition pick arrived ex (fun i => rank i < k))
    (hhigh : priorityQueueCondition pick arrived ex (fun i => m < r i))
    (hnonlow : priorityQueueCondition pick arrived ex (fun i => m ≤ r i)) :
    Tendsto (fun n : ℕ => (∑ s, (typePrefix s (classService pick s n) : ℝ))/(n : ℝ))
      atTop (𝓝 (1/2+radius ν r m)) ∧
    Tendsto (fun n : ℕ => (∑ s, (typePrefix s (arrived s n) : ℝ))/
      (∑ s, (arrived s n : ℝ))) atTop (𝓝 (1/2+radius ν r m)) := by
  exact ViramelisIII.binary_priority_queue_allstep_upper ν r m hp hm hν pick rank hinj actual initial initialA arrived typePrefix B harrExact hAExact he heA havail hcount hmono hgap harrmono hstep ex hs hprefix hhigh hnonlow
end

section
variable {S : Type*} [Fintype S]
theorem mixed_radius_attains_every_deviation (ν r : S → ℝ) (hp : Posterior ν r)
    (m : ℝ) (hm : IsMedian ν r m) (d : ℝ) (hd : 0 ≤ d ∧ d ≤ radius ν r m) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ mt,
      IsMedian (mixedSignalMass ν t) (mixedSignalPosterior r) mt ∧
      radius (mixedSignalMass ν t) (mixedSignalPosterior r) mt = d := by
  exact ViramelisIII.mixed_radius_attains_every_deviation ν r hp m hm d hd
end

end
end PalomarIII
