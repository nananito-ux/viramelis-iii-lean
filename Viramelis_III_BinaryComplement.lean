module
public import Viramelis_III_BinaryQueueEndpoint

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace ViramelisIII
noncomputable section

variable {S : Type*} [Fintype S]

/-- Relabeling A and B changes every posterior r to 1-r, exchanges the
strict median tails and preserves the exact deviation radius. -/
theorem binary_complement_posterior (ν r : S → ℝ) (hp : Posterior ν r)
    (m : ℝ) (hm : IsMedian ν r m) :
    Posterior ν (fun s => 1-r s) ∧ IsMedian ν (fun s => 1-r s) (1-m) ∧
      radius ν (fun s => 1-r s) (1-m) = radius ν r m := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨hp.1,hp.2.1,?_,?_⟩
    · intro s
      constructor <;> linarith [(hp.2.2.1 s).1,(hp.2.2.1 s).2]
    · simp [mul_sub,Finset.sum_sub_distrib,hp.2.1,hp.2.2.2]; norm_num
  · have hu : upperMass ν (fun s => 1-r s) (1-m) = lowerMass ν r m := by
      unfold upperMass lowerMass
      apply Finset.sum_congr rfl
      intro i _
      have hh : 1-m < 1-r i ↔ r i < m := by constructor <;> intro h <;> linarith
      simp only [hh]
    have hl : lowerMass ν (fun s => 1-r s) (1-m) = upperMass ν r m := by
      unfold lowerMass upperMass
      apply Finset.sum_congr rfl
      intro i _
      have hh : 1-r i < 1-m ↔ m < r i := by constructor <;> intro h <;> linarith
      simp only [hh]
    unfold IsMedian
    rw [hu,hl]
    exact ⟨hm.2,hm.1⟩
  · unfold radius
    apply Finset.sum_congr rfl
    intro i _
    have hh : 1-r i-(1-m) = -(r i-m) := by ring
    rw [hh,abs_neg]

/-- If the B fraction tends to the upper endpoint then the complementary
A fraction tends to the lower endpoint, for both processed and expanded
proportions. The identities of the two physical types are not conflated
with the posterior of a signal. -/
theorem binary_lower_from_complement (a b : ℕ → ℝ) (D : ℝ)
    (hab : ∀ᶠ n in atTop, a n = 1-b n)
    (hb : Tendsto b atTop (𝓝 (1/2 + D))) :
    Tendsto a atTop (𝓝 (1/2-D)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hb
  have he : 1-(1/2+D) = 1/2-D := by ring
  rw [he] at h
  exact h.congr' (hab.mono (fun n hn => hn.symm))

end
end ViramelisIII
