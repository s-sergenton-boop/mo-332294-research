import Mathlib

/-! Cut identities and small-cut exclusions. This is a finite-network
formalization, not a proof of the geometric construction of that network. -/
namespace Mo332294.Cuts
open scoped BigOperators
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Signed flow into a vertex, with edges oriented from lo to hi. -/
def inflow (lo hi : E → V) (w : E → ℚ) (v : V) : ℚ :=
  ∑ e, ((if hi e = v then w e else 0) - (if lo e = v then w e else 0))

/-- Signed contribution of a single edge to the inflow of a vertex set. -/
def contribution (lo hi : E → V) (w : E → ℚ) (A : Finset V) (e : E) : ℚ :=
  (if hi e ∈ A then w e else 0) - (if lo e ∈ A then w e else 0)

/-- Physical edges crossing the cut. -/
def crossing (lo hi : E → V) (A : Finset V) : Finset E :=
  Finset.univ.filter (fun e =>
    (hi e ∈ A ∧ lo e ∉ A) ∨ (lo e ∈ A ∧ hi e ∉ A))

private theorem sum_indicator (A : Finset V) (v : V) (c : ℚ) :
    (∑ a ∈ A, if v = a then c else 0) = if v ∈ A then c else 0 := by
  by_cases hv : v ∈ A
  · rw [if_pos hv, Finset.sum_eq_single v]
    · simp
    · intro a _ hne
      simp [Ne.symm hne]
    · intro h
      exact (h hv).elim
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro a ha
    have hne : v ≠ a := by
      intro h
      exact hv (h.symm ▸ ha)
    simp [hne]

/-- Summing Kirchhoff fluxes over vertices gives signed flow through the cut. -/
theorem cut_identity (lo hi : E → V) (w : E → ℚ) (A : Finset V) :
    (∑ v ∈ A, inflow lo hi w v) = ∑ e, contribution lo hi w A e := by
  unfold inflow contribution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib, sum_indicator, sum_indicator]

/-- Only crossing edges contribute. -/
theorem cut_identity_crossing (lo hi : E → V) (w : E → ℚ) (A : Finset V) :
    (∑ v ∈ A, inflow lo hi w v) =
      ∑ e ∈ crossing lo hi A, contribution lo hi w A e := by
  rw [cut_identity]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ hnot
  have hn : ¬ ((hi e ∈ A ∧ lo e ∉ A) ∨ (lo e ∈ A ∧ hi e ∉ A)) := by
    simpa [crossing] using hnot
  by_cases hhi : hi e ∈ A <;> by_cases hlo : lo e ∈ A <;>
    simp_all [contribution]

/-- Each physical crossing edge contributes its weight with a sign. -/
theorem contribution_abs (lo hi : E → V) (w : E → ℚ) (A : Finset V)
    {e : E} (he : e ∈ crossing lo hi A) (hw : 0 < w e) :
    |contribution lo hi w A e| = w e := by
  have h : (hi e ∈ A ∧ lo e ∉ A) ∨ (lo e ∈ A ∧ hi e ∉ A) := by
    simpa [crossing] using he
  rcases h with ⟨hhi,hlo⟩ | ⟨hlo,hhi⟩
  · simp [contribution,hhi,hlo,abs_of_pos hw]
  · simp [contribution,hhi,hlo,abs_of_pos hw]

/-- A zero-net cut cannot consist of one positive edge. -/
theorem zero_cut_not_singleton (lo hi : E → V) (w : E → ℚ) (A : Finset V)
    (hw : ∀ e, 0 < w e) (hzero : (∑ v ∈ A, inflow lo hi w v) = 0)
    (e : E) (hcross : crossing lo hi A = {e}) : False := by
  have he : e ∈ crossing lo hi A := by simp [hcross]
  have ha := contribution_abs lo hi w A he (hw e)
  rw [cut_identity_crossing, hcross, Finset.sum_singleton] at hzero
  rw [hzero, abs_zero] at ha
  linarith [hw e]

/-- A zero-net cut cannot consist of two distinct positive unequal edges. -/
theorem zero_cut_not_pair (lo hi : E → V) (w : E → ℚ) (A : Finset V)
    (hw : ∀ e, 0 < w e) (hinj : Function.Injective w)
    (hzero : (∑ v ∈ A, inflow lo hi w v) = 0)
    (e f : E) (hef : e ≠ f) (hcross : crossing lo hi A = {e,f}) : False := by
  have he : e ∈ crossing lo hi A := by simp [hcross]
  have hf : f ∈ crossing lo hi A := by simp [hcross]
  have h1 := contribution_abs lo hi w A he (hw e)
  have h2 := contribution_abs lo hi w A hf (hw f)
  rw [cut_identity_crossing, hcross, Finset.sum_insert (by simpa using hef),
    Finset.sum_singleton] at hzero
  have hn : contribution lo hi w A e = -contribution lo hi w A f := by linarith
  rw [hn, abs_neg, h2] at h1
  exact hef (hinj h1.symm)

/-- A pole-separating cut with a single physical edge has a weight equal
 to the absolute net flux. A bound strictly below that flux excludes it. -/
theorem nonzero_cut_not_singleton (lo hi : E → V) (w : E → ℚ) (A : Finset V)
    (W : ℚ) (hw : ∀ e, 0 < w e ∧ w e < W)
    (hnet : |∑ v ∈ A, inflow lo hi w v| = W)
    (e : E) (hcross : crossing lo hi A = {e}) : False := by
  have he : e ∈ crossing lo hi A := by simp [hcross]
  have ha := contribution_abs lo hi w A he (hw e).1
  rw [cut_identity_crossing, hcross, Finset.sum_singleton, ha] at hnet
  exact (ne_of_lt (hw e).2) hnet

#print axioms cut_identity
#print axioms cut_identity_crossing
#print axioms contribution_abs
#print axioms zero_cut_not_singleton
#print axioms zero_cut_not_pair
#print axioms nonzero_cut_not_singleton
end Mo332294.Cuts
