import Mathlib

/-! Algebraic determinant bounds for primitive squared rectangles.
The integer Dirichlet equation and the nonzero determinant are explicit
hypotheses; this file does not establish the geometric matrix construction
or Cauchy--Binet / total unimodularity for the incidence matrix. -/
namespace Mo332294.Determinant
open scoped BigOperators Matrix

section LinearSystem
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Integral adjugate identity for a scaled right-hand side. -/
theorem adjugate_scaled_system (A : Matrix I I ℤ) (z b : I → ℤ) (H : ℤ)
    (heq : A.mulVec z = H • b) :
    ∀ j, A.det * z j = H * (A.adjugate.mulVec b) j := by
  have hh : A.det • z = H • A.adjugate.mulVec b := by
    calc
      A.det • z = A.adjugate.mulVec (A.mulVec z) := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = H • A.adjugate.mulVec b := by
        rw [heq, Matrix.mulVec_smul]
  intro j
  have hj := congrFun hh j
  simpa only [Pi.smul_apply, smul_eq_mul] using hj

/-- Every interior potential has an integral determinant multiple after
normalizing the boundary potential to 1. -/
theorem system_coordinate_dvd (A : Matrix I I ℤ) (z b : I → ℤ) (H : ℤ)
    (heq : A.mulVec z = H • b) (j : I) : H ∣ A.det * z j :=
  ⟨(A.adjugate.mulVec b) j, adjugate_scaled_system A z b H heq j⟩

end LinearSystem

/-- Primitive integer edge drops force H to divide the absolute determinant. -/
theorem primitive_height_dvd {S : Finset ℕ} {H : ℕ} {D : ℤ}
    (hprim : S.gcd id = 1)
    (hdiv : ∀ i ∈ S, (H : ℤ) ∣ D * (i : ℤ)) : H ∣ D.natAbs := by
  have h : H ∣ S.gcd (fun i => D.natAbs * i) := by
    apply Finset.dvd_gcd
    intro i hi
    obtain ⟨q,hq⟩ := hdiv i hi
    refine ⟨q.natAbs, ?_⟩
    have he := congrArg Int.natAbs hq
    simpa [Int.natAbs_mul] using he
  rw [Finset.gcd_mul_left] at h
  change S.gcd (fun i : ℕ => i) = 1 at hprim
  rw [hprim, mul_one] at h
  simpa using h

/-- Divisibility extends from interior potentials to all edge drops,
including the two prescribed pole potentials. -/
theorem edge_drop_dvd {I V : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (z b : I → ℤ) (H : ℕ)
    (heq : A.mulVec z = (H : ℤ) • b)
    (u : V → ℤ) (lo hi : ℕ → V) (S : Finset ℕ)
    (hpot : ∀ v, u v = 0 ∨ u v = (H : ℤ) ∨ ∃ j, u v = z j)
    (hdrop : ∀ i ∈ S, u (hi i) - u (lo i) = (i : ℤ)) :
    ∀ i ∈ S, (H : ℤ) ∣ A.det * (i : ℤ) := by
  have hv : ∀ v, (H : ℤ) ∣ A.det * u v := by
    intro v
    rcases hpot v with hz | ht | ⟨j,hj⟩
    · simp [hz]
    · rw [ht, mul_comm]
      exact ⟨A.det, rfl⟩
    · rw [hj]
      exact system_coordinate_dvd A z b (H : ℤ) heq j
  intro i hiS
  rw [← hdrop i hiS, mul_sub]
  exact dvd_sub (hv (hi i)) (hv (lo i))

/-- Conditional determinant bound on every side of a primitive inventory.
The matrix equation must be supplied by the actual Dirichlet construction. -/
theorem primitive_system_bound {I V : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (z b : I → ℤ) (H : ℕ)
    (heq : A.mulVec z = (H : ℤ) • b) (hdet : A.det ≠ 0)
    (u : V → ℤ) (lo hi : ℕ → V) (S : Finset ℕ)
    (hprim : S.gcd id = 1)
    (hpot : ∀ v, u v = 0 ∨ u v = (H : ℤ) ∨ ∃ j, u v = z j)
    (hdrop : ∀ i ∈ S, u (hi i) - u (lo i) = (i : ℤ))
    (hfit : ∀ i ∈ S, i ≤ H) :
    H ∣ A.det.natAbs ∧ H ≤ A.det.natAbs ∧
      ∀ i ∈ S, i ≤ A.det.natAbs := by
  have hd := primitive_height_dvd hprim (edge_drop_dvd A z b H heq u lo hi S hpot hdrop)
  have hp := Int.natAbs_pos.mpr hdet
  have hb := Nat.le_of_dvd hp hd
  exact ⟨hd,hb,fun i hiS => (hfit i hiS).trans hb⟩

#print axioms adjugate_scaled_system
#print axioms system_coordinate_dvd
#print axioms primitive_height_dvd
#print axioms edge_drop_dvd
#print axioms primitive_system_bound
end Mo332294.Determinant
