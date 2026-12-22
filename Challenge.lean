module
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
/-! Independent statement specification for eight scoped article III claims. The intentional proof holes occur only here; the compared implementations are in Solution.lean. See README for the external infinite-realization and urn-convergence premises. -/
namespace ViramelisIII
noncomputable section
section
variable {Z : Type*} [Fintype Z]
def rowMul (x : Z → ℝ) (G : Z → Z → ℝ) (j : Z) := ∑ i, x i * G i j

def Simplex (x : Z → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1

def StateFeasible (G : Z → Z → ℝ) (x : Z → ℝ) : Prop :=
  Simplex x ∧ ∀ j, x j ≤ rowMul x G j

def surplus (x : Z → ℝ) (G : Z → Z → ℝ) (j : Z) := rowMul x G j - x j

def activity (x : Z → ℝ) (G : Z → Z → ℝ) (j : Z) := x j / surplus x G j

def generator (x : Z → ℝ) (G : Z → Z → ℝ) (i j : Z) : ℝ :=
  activity x G i * G i j
end

section
variable {Z : Type*} [Fintype Z] [DecidableEq Z]
def shiftedGenerator (x : Z → ℝ) (G : Z → Z → ℝ) (c : ℝ) (i j : Z) :=
  generator x G i j + if i = j then c - activity x G i else 0
end

section
variable {Z I : Type*} [Fintype Z]
def project (x : Z → ℝ) (L : Z → I → ℝ) (j : I) := ∑ i, x i * L i j

def total (x : Z → ℝ) := ∑ i, x i
end

def meanOffspring {Z A : Type*} [Fintype A] (p : Z → A → ℝ)
    (offspring : A → Z → ℝ) (i j : Z) : ℝ :=
  ∑ a, p i a * offspring a j
def processedRow {Z : Type*} [DecidableEq Z] (pick : ℕ → Z) (n : ℕ) (z : Z) : ℝ :=
  ∑ t ∈ Finset.range n, if pick t = z then 1 else 0
section
variable {Z : Type*} [DecidableEq Z]
def normalizedProcessed (pick : ℕ → Z) (n : ℕ) (j : Z) : ℝ :=
  processedRow pick n j / (n : ℝ)
end

section
variable {Z : Type*}
def expandedCounts (actual : ℕ → Z → ℝ) (initial : Z → ℝ) (n : ℕ) (j : Z) :=
  initial j + ∑ t ∈ Finset.range n, actual t j
end

section
variable {ι : Type*} [Fintype ι]
def Posterior (ν r : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ ν i) ∧ (∑ i, ν i) = 1 ∧
  (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧ (∑ i, ν i * r i) = 1/2

def Feasible (ν q : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ q i ∧ q i ≤ 2 * ν i) ∧ (∑ i, q i) = 1

def score (q r : ι → ℝ) : ℝ := ∑ i, q i * r i

def radius (ν r : ι → ℝ) (m : ℝ) : ℝ := ∑ i, ν i * |r i - m|

noncomputable def upperMass (ν r : ι → ℝ) (m : ℝ) : ℝ :=
  ∑ i, if m < r i then ν i else 0

noncomputable def lowerMass (ν r : ι → ℝ) (m : ℝ) : ℝ :=
  ∑ i, if r i < m then ν i else 0

def IsMedian (ν r : ι → ℝ) (m : ℝ) : Prop :=
  upperMass ν r m ≤ 1/2 ∧ lowerMass ν r m ≤ 1/2

def BinaryStable (ν r xA xB : ι → ℝ) (a : ℝ) : Prop :=
  (∀ i, 0 ≤ xA i ∧ 0 ≤ xB i) ∧
  (∑ i, (xA i + xB i)) = 1 ∧
  a = score (fun i => xA i + xB i) r ∧
  (∑ i, xA i) = a ∧
  (∀ i, xA i ≤ (Nat.cast (2 : ℕ) : ℝ) * a * ν i ∧ xB i ≤ (Nat.cast (2 : ℕ) : ℝ) * (1-a) * ν i)
end

section
variable {S : Type*} [Fintype S]
def mixedSignalMass (ν : S → ℝ) (t : ℝ) : Option S → ℝ
  | none => 1-t
  | some s => t*ν s

def mixedSignalPosterior (r : S → ℝ) : Option S → ℝ
  | none => 1 / (Nat.cast (2 : ℕ) : ℝ)
  | some s => r s
end

section
variable {S : Type*} [Fintype S] [DecidableEq S]
def binaryChildLaw (ν r : S → ℝ) (v : S) (a : Bool × S × S) : ℝ :=
  (if a.1 then r v else 1-r v) * ν a.2.1 * ν a.2.2

def signalOffspring (a : Bool × S × S) (s : S) : ℝ :=
  (if a.2.1 = s then 1 else 0) + (if a.2.2 = s then 1 else 0)

def signalAOffspring (a : Bool × S × S) (s : S) : ℝ :=
  if a.1 then signalOffspring a s else 0
end

def countService (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => countService s n + if s n then 1 else 0
def countArrivals (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => countArrivals a n + a n
section
variable {S : Type*} [Fintype S] [DecidableEq S]
def classService (pick : ℕ → S) (s : S) (n : ℕ) : ℕ :=
  countService (fun t => decide (pick t = s)) n

def groupService (pick : ℕ → S) (P : S → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
  countService (fun t => decide (P (pick t))) n

def priorityQueueCondition (pick : ℕ → S) (arrived : S → ℕ → ℕ) (ex : ℕ → Bool)
    (P : S → Prop) [DecidablePred P] : Prop :=
  ∃ (b : ℕ) (arrive : ℕ → ℕ),
      (∀ n, b + countArrivals arrive n = ∑ s, if P s then arrived s n else 0) ∧
      (∀ n, groupService pick P n ≤ b + countArrivals arrive n) ∧
      (∀ i, ex i = false → ¬P (pick i) →
        groupService pick P i = b + countArrivals arrive i)
end

section
variable {Z P A J S : Type*}
variable [Fintype A] [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
variable [DecidableEq P]
def annotatedListLaw (p : Z → A → ℝ) (child : A → J → Option P)
    (signal : Option P → S → ℝ) (z : Z) (a : A × (J → S)) : ℝ :=
  p z a.1 * ∏ j, signal (child a.1 j) (a.2 j)

def physicalOffspringCount (child : A → J → Option P) (a : A) (i : P) : ℝ :=
  ∑ j, if child a j = some i then 1 else 0

def markedOffspringCount (child : A → J → Option P) (a : A × (J → S)) (w : P × S) : ℝ :=
  ∑ j, if child a.1 j = some w.1 ∧ a.2 j = w.2 then 1 else 0
end

def jointSignalMass {A S : Type*} [Fintype A] (k : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, k s a
def safePosterior {A S : Type*} [Fintype A] (k : S → A → ℝ)
    (default : A → ℝ) (s : S) (a : A) : ℝ :=
  if jointSignalMass k s = 0 then default a else k s a / jointSignalMass k s
def reassembleFrontier {I R A : Type*} (e : I ≃ Option R)
    (selected : A) (rest : R → A) : I → A :=
  fun i => Option.elim (e i) selected rest
@[reducible] def FrontierTrace (A S : Type) (J : ℕ → Type) : ℕ → Type :=
  Nat.rec (motive := fun _ => Type) Unit
    (fun n previous => previous × A × (J n → S))
structure FrontierKernel (A S : Type) (I R J : ℕ → Type) where
  split : ∀ n, FrontierTrace A S J n → (I n ≃ Option (R n))
  join : ∀ n, FrontierTrace A S J (n+1) → (I (n+1) ≃ R n ⊕ J n)
  initial : I 0 → A → ℝ
  default : A → ℝ
  fresh : ∀ n, FrontierTrace A S J n → A → J n → S → A → ℝ
section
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

def recursiveJointMass (K : FrontierKernel A S I R J) :
    ∀ n, FrontierTrace A S J n → (I n → A) → ℝ
  | 0, _, x => ∏ i, K.initial i (x i)
  | n+1, h, x =>
      recursiveJointMass K n h.1
        (reassembleFrontier (K.split n h.1) h.2.1
          (fun r => x ((K.join n h).symm (.inl r)))) *
      ∏ j, K.fresh n h.1 h.2.1 j (h.2.2 j) (x ((K.join n h).symm (.inr j)))
end

end
end ViramelisIII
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
      (∑ a, p z a * physicalOffspringCount child a i) * signal (some i) t := by sorry
end

section
variable {A S : Type} {I R J : ℕ → Type}
variable [∀ n, Fintype (I n)] [∀ n, Fintype (R n)]
variable [∀ n, Fintype (J n)] [Fintype A]
theorem recursive_frontier_product (K : FrontierKernel A S I R J)
    (hk : ∀ n h a j s b, 0 ≤ K.fresh n h a j s b) :
    ∀ n (h : FrontierTrace A S J n) (x : I n → A),
      recursiveJointMass K n h x =
        recursiveHistoryMass K n h * ∏ i, recursiveWeights K n h i (x i) := by sorry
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
          total (rowMul x (meanOffspring p offspring)) * project x L j)) := by sorry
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
      ∀ j, project (rowMul x G) L j = total (rowMul x G) * project x L j := by sorry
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
      ∃ s : ℝ, ∀ i, v i = s * surplus x G i) := by sorry
end

section
variable {ι : Type*} [Fintype ι]
theorem binary_stable_interval (ν r : ι → ℝ) (m a : ℝ)
    (hp : Posterior ν r) (hm : IsMedian ν r m) :
    (∃ xA xB, BinaryStable ν r xA xB a) ↔ |a - 1/2| ≤ radius ν r m := by sorry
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
      (∑ s, (arrived s n : ℝ))) atTop (𝓝 (1/2+radius ν r m)) := by sorry
end

section
variable {S : Type*} [Fintype S]
theorem mixed_radius_attains_every_deviation (ν r : S → ℝ) (hp : Posterior ν r)
    (m : ℝ) (hm : IsMedian ν r m) (d : ℝ) (hd : 0 ≤ d ∧ d ≤ radius ν r m) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ mt,
      IsMedian (mixedSignalMass ν t) (mixedSignalPosterior r) mt ∧
      radius (mixedSignalMass ν t) (mixedSignalPosterior r) mt = d := by sorry
end

end
end PalomarIII
