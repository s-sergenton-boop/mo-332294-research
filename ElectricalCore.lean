import Mathlib

/-! Candidate formalization for mo-332294: finite electrical identities.
This file does NOT assume or prove planarity or the reduction from real tilings.
All statements are independent of any graph catalogue.
-/

namespace Mo332294.Electrical
open scoped BigOperators

section FiniteNetwork
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Signed net inflow of the unit-conductance network with labelled edges. -/
def flux (lo hi : E → V) (u : V → ℚ) (v : V) : ℚ :=
  ∑ e, ((if hi e = v then u (hi e) - u (lo e) else 0) -
        (if lo e = v then u (hi e) - u (lo e) else 0))

private theorem weighted_indicator (u : V → ℚ) (a : V) (b : ℚ) :
    (∑ v, u v * (if a = v then b else 0)) = u a * b := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

/-- Discrete integration by parts / electrical energy identity. -/
theorem energy_identity (lo hi : E → V) (u : V → ℚ) :
    (∑ v, u v * flux lo hi u v) = ∑ e, (u (hi e) - u (lo e))^2 := by
  unfold flux
  simp only [Finset.mul_sum, mul_sub]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib, weighted_indicator, weighted_indicator]
  ring

/-- The signed inflow is linear in the potential. -/
theorem flux_sub (lo hi : E → V) (u w : V → ℚ) (v : V) :
    flux lo hi (fun a => u a - w a) v = flux lo hi u v - flux lo hi w v := by
  unfold flux
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hh : hi e = v <;> by_cases hl : lo e = v <;>
    simp [hh, hl] <;> ring

/-- If two potentials coincide on the boundary and have equal net inflow
at all other vertices, their drops agree on every edge. No connectivity
assumption is needed for edge drops (as opposed to vertex potentials). -/
theorem unique_drops (lo hi : E → V) (u w : V → ℚ)
    (h : ∀ v, u v = w v ∨ flux lo hi u v = flux lo hi w v) :
    ∀ e, u (hi e) - u (lo e) = w (hi e) - w (lo e) := by
  have hz : (∑ v, (u v - w v) * flux lo hi (fun a => u a - w a) v) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rcases h v with hv | hv
    · simp [hv]
    · rw [flux_sub, hv, sub_self, mul_zero]
  have he := energy_identity lo hi (fun a => u a - w a)
  change (∑ v, (u v - w v) * flux lo hi (fun a => u a - w a) v) =
    ∑ e, ((u (hi e) - w (hi e)) - (u (lo e) - w (lo e)))^2 at he
  rw [hz] at he
  intro e
  have hle : ((u (hi e) - w (hi e)) - (u (lo e) - w (lo e)))^2 ≤ 0 := by
    calc
      _ ≤ ∑ a : E, ((u (hi a) - w (hi a)) - (u (lo a) - w (lo a)))^2 :=
        Finset.single_le_sum (fun a _ => sq_nonneg _) (Finset.mem_univ e)
      _ = 0 := he.symm
  have hd : (u (hi e) - w (hi e)) - (u (lo e) - w (lo e)) = 0 := by
    by_contra hn
    have hp := sq_pos_of_ne_zero hn
    linarith
  linarith

/-- Positive injective drops exclude parallel labelled edges. -/
theorem no_parallel (lo hi : E → V) (u : V → ℚ) (s : E → ℚ)
    (hs : Function.Injective s) (hdrop : ∀ e, u (hi e) - u (lo e) = s e)
    {e f : E} (hl : lo e = lo f) (hh : hi e = hi f) : e = f := by
  apply hs
  rw [← hdrop e, ← hdrop f, hl, hh]

end FiniteNetwork

section IntegerCuts
variable {E : Type*} [Fintype E]

/-- The load of a horizontal row of unit cells. -/
def cutLoad (lo hi : E → ℕ) (j : ℕ) : ℚ :=
  ∑ e, if lo e ≤ j ∧ j < hi e then (hi e : ℚ) - lo e else 0

/-- A single positive interval changes its cut incidence only at its endpoints. -/
theorem interval_boundary_delta {a b j : ℕ} (hab : a < b) (hj : 0 < j) (c : ℚ) :
    (if a ≤ j ∧ j < b then c else 0) -
      (if a ≤ j-1 ∧ j-1 < b then c else 0) =
      (if a = j then c else 0) - (if b = j then c else 0) := by
  split_ifs <;> first | omega | ring

/-- Conservation of the row load implies conservation at an internal level.
Vertices here are coordinate levels, not maximal connected segments. -/
theorem level_conservation (lo hi : E → ℕ) (hpos : ∀ e, lo e < hi e)
    {j : ℕ} (hj : 0 < j) (hload : cutLoad lo hi j = cutLoad lo hi (j-1)) :
    (∑ e, if hi e = j then (hi e : ℚ) - lo e else 0) =
    ∑ e, if lo e = j then (hi e : ℚ) - lo e else 0 := by
  have hdiff : cutLoad lo hi j - cutLoad lo hi (j-1) =
      (∑ e, if lo e = j then (hi e : ℚ) - lo e else 0) -
      (∑ e, if hi e = j then (hi e : ℚ) - lo e else 0) := by
    unfold cutLoad
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    exact interval_boundary_delta (hpos e) hj _
  rw [hload, sub_self] at hdiff
  linarith

end IntegerCuts

/-- Algebraic end-counting argument. T counts all T-junctions, including
boundary T-junctions; X counts four-way junctions. The hypotheses are the
geometric counting identities, not asserted as proved here. -/
theorem segment_count {k T X vH vV : ℕ}
    (hcorners : 4*k = 4 + 2*T + 4*X)
    (hends : 2*(vH+vV) = 8+T) : vH+vV+X = k+3 := by
  omega

theorem small_orientation {k vH vV X : ℕ} (h : vH+vV+X = k+3) :
    min vH vV ≤ (k+3)/2 := by
  by_cases hv : vH ≤ vV
  · rw [min_eq_left hv]
    omega
  · rw [min_eq_right (by omega : vV ≤ vH)]
    omega

#print axioms energy_identity
#print axioms flux_sub
#print axioms unique_drops
#print axioms no_parallel
#print axioms interval_boundary_delta
#print axioms level_conservation
#print axioms segment_count
#print axioms small_orientation
end Mo332294.Electrical
