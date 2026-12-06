import Mathlib

/-! Reduced incidence matrices and nonsingularity of the Dirichlet matrix.
The vertices are I ⊕ Bool: I indexes interior vertices, and false/true
index the two poles. Edges have labels E. The reachability hypothesis is
independent of planarity and follows mathematically from GridCoverage.
The identification with that specific grid network is not done here. -/
namespace Mo332294.Dirichlet
open scoped BigOperators Matrix

section Gram
variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]

/-- The quadratic form of a Gram matrix is a sum of squares. -/
theorem gram_energy (B : Matrix E I ℚ) (z : I → ℚ) :
    dotProduct z ((B.transpose * B).mulVec z) =
      ∑ e, (B.mulVec z e)^2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, pow_two]

/-- Injectivity of a rectangular matrix implies nonsingularity of its Gram matrix. -/
theorem gram_det_ne_zero (B : Matrix E I ℚ)
    (hinj : Function.Injective B.mulVec) : (B.transpose * B).det ≠ 0 := by
  have hker : ∀ z : I → ℚ, (B.transpose * B).mulVec z = 0 → z = 0 := by
    intro z hz
    have he := gram_energy B z
    rw [hz] at he
    have hs : (∑ e, (B.mulVec z e)^2) = 0 := by
      simpa [dotProduct] using he.symm
    have hb : B.mulVec z = 0 := by
      funext e
      have hh : (B.mulVec z e)^2 ≤ 0 := by
        calc
          _ ≤ ∑ f : E, (B.mulVec z f)^2 :=
            Finset.single_le_sum (fun f _ => sq_nonneg _) (Finset.mem_univ e)
          _ = 0 := hs
      change B.mulVec z e = 0
      by_contra hn
      have hp := sq_pos_of_ne_zero hn
      linarith
    apply hinj
    simpa using hb
  have hG : Function.Injective (B.transpose * B).mulVec := by
    intro x y hxy
    have hz : (B.transpose * B).mulVec (x-y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hker (x-y) hz)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hG)).ne_zero
end Gram

section Network
variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]

/-- A potential with zero boundary conditions. -/
def zeroExtend {R : Type*} [Zero R] (z : I → R) : I ⊕ Bool → R
  | .inl i => z i
  | .inr _ => 0

/-- Reduced incidence: rows are edges and columns are interior vertices. -/
def incidence (R : Type*) [Ring R] (lo hi : E → I ⊕ Bool) : Matrix E I R :=
  fun e i => (if Sum.inl i = hi e then 1 else 0) -
             (if Sum.inl i = lo e then 1 else 0)

private theorem indicator_sum {R : Type*} [Ring R] (z : I → R) (v : I ⊕ Bool) :
    (∑ i, (if Sum.inl i = v then (1 : R) else 0) * z i) = zeroExtend z v := by
  cases v with
  | inl j =>
    rw [Finset.sum_eq_single j]
    · simp [zeroExtend]
    · intro i _ hij
      simp [hij]
    · simp
  | inr b => simp [zeroExtend]

/-- Incidence multiplication computes the potential difference on each edge. -/
theorem incidence_drop {R : Type*} [Ring R]
    (lo hi : E → I ⊕ Bool) (z : I → R) (e : E) :
    (incidence R lo hi).mulVec z e =
      zeroExtend z (hi e) - zeroExtend z (lo e) := by
  change (∑ i, ((if Sum.inl i = hi e then 1 else 0) -
      (if Sum.inl i = lo e then 1 else 0)) * z i) = _
  simp only [sub_mul, Finset.sum_sub_distrib, indicator_sum]

/-- Directed paths, including empty paths, with no planarity assumption. -/
inductive Reach (lo hi : E → I ⊕ Bool) : (I ⊕ Bool) → (I ⊕ Bool) → Prop where
  | refl (v) : Reach lo hi v v
  | edge (e : E) : Reach lo hi (lo e) (hi e)
  | trans {v w a} : Reach lo hi v w → Reach lo hi w a → Reach lo hi v a

/-- A function constant on edges is constant along each directed walk. -/
theorem reach_constant {lo hi : E → I ⊕ Bool} {R : Type*}
    (u : I ⊕ Bool → R) (hu : ∀ e, u (lo e) = u (hi e))
    {v w} (hr : Reach lo hi v w) : u v = u w := by
  induction hr with
  | refl v => rfl
  | edge e => exact hu e
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Reachability from the bottom pole suffices for injective reduced incidence. -/
theorem incidence_injective (lo hi : E → I ⊕ Bool)
    (hr : ∀ i : I, Reach lo hi (.inr false) (.inl i)) :
    Function.Injective (incidence ℚ lo hi).mulVec := by
  intro z w heq
  have hd : (incidence ℚ lo hi).mulVec (z-w) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  have he : ∀ e, zeroExtend (z-w) (lo e) = zeroExtend (z-w) (hi e) := by
    intro e
    have hh := congrFun hd e
    rw [incidence_drop] at hh
    change zeroExtend (z-w) (hi e) - zeroExtend (z-w) (lo e) = 0 at hh
    exact (sub_eq_zero.mp hh).symm
  funext i
  have hh := reach_constant (zeroExtend (z-w)) he (hr i)
  change (0 : ℚ) = z i - w i at hh
  exact sub_eq_zero.mp hh.symm

/-- The rational Dirichlet Gram matrix is nonsingular. -/
theorem rational_dirichlet_det_ne_zero (lo hi : E → I ⊕ Bool)
    (hr : ∀ i : I, Reach lo hi (.inr false) (.inl i)) :
    ((incidence ℚ lo hi).transpose * incidence ℚ lo hi).det ≠ 0 :=
  gram_det_ne_zero _ (incidence_injective lo hi hr)

/-- The integral Dirichlet Gram matrix is nonsingular too. -/
theorem integer_dirichlet_det_ne_zero (lo hi : E → I ⊕ Bool)
    (hr : ∀ i : I, Reach lo hi (.inr false) (.inl i)) :
    ((incidence ℤ lo hi).transpose * incidence ℤ lo hi).det ≠ 0 := by
  let A : Matrix I I ℤ := (incidence ℤ lo hi).transpose * incidence ℤ lo hi
  have hmap : A.map (fun a : ℤ => (a : ℚ)) =
      (incidence ℚ lo hi).transpose * incidence ℚ lo hi := by
    ext i j
    change ((∑ e, incidence ℤ lo hi e i * incidence ℤ lo hi e j : ℤ) : ℚ) =
      ∑ e, incidence ℚ lo hi e i * incidence ℚ lo hi e j
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    simp only [incidence]
    split_ifs <;> norm_num
  change A.det ≠ 0
  intro hzero
  have hc : (A.det : ℚ) = (A.map (fun a : ℤ => (a : ℚ))).det := Int.cast_det A
  rw [hzero, hmap] at hc
  exact rational_dirichlet_det_ne_zero lo hi hr (by simpa using hc.symm)

/-- The top-pole unit potential, extended by zero everywhere else. -/
def topUnit (R : Type*) [Zero R] [One R] : I ⊕ Bool → R
  | .inl _ => 0
  | .inr b => if b then 1 else 0

/-- Integer right-hand side associated with the upper pole. -/
def poleVector (lo hi : E → I ⊕ Bool) : E → ℤ :=
  fun e => topUnit ℤ (hi e) - topUnit ℤ (lo e)

/-- Full potential with zero lower pole and upper pole H. -/
def potential (z : I → ℤ) (H : ℤ) (v : I ⊕ Bool) : ℤ :=
  zeroExtend z v + H * topUnit ℤ v

/-- Each physical drop splits into the interior and prescribed-boundary parts. -/
theorem drop_decomposition (lo hi : E → I ⊕ Bool) (z : I → ℤ) (H : ℤ) :
    (fun e => potential z H (hi e) - potential z H (lo e)) =
      (incidence ℤ lo hi).mulVec z + H • poleVector lo hi := by
  funext e
  change potential z H (hi e) - potential z H (lo e) =
    (incidence ℤ lo hi).mulVec z e + H * poleVector lo hi e
  rw [incidence_drop]
  unfold potential poleVector
  ring

/-- Kirchhoff's equation in incidence form yields the integral Dirichlet system. -/
theorem dirichlet_system (lo hi : E → I ⊕ Bool) (z : I → ℤ) (H : ℤ)
    (hk : (incidence ℤ lo hi).transpose.mulVec
      (fun e => potential z H (hi e) - potential z H (lo e)) = 0) :
    ((incidence ℤ lo hi).transpose * incidence ℤ lo hi).mulVec z =
      H • (-(incidence ℤ lo hi).transpose.mulVec (poleVector lo hi)) := by
  rw [drop_decomposition, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec] at hk
  rw [smul_neg]
  calc
    _ = ((incidence ℤ lo hi).transpose * incidence ℤ lo hi).mulVec z +
          H • (incidence ℤ lo hi).transpose.mulVec (poleVector lo hi) -
          H • (incidence ℤ lo hi).transpose.mulVec (poleVector lo hi) := by abel
    _ = _ := by rw [hk, zero_sub]

/-- Transposed incidence computes signed net inflow at each interior vertex. -/
theorem transpose_flux (lo hi : E → I ⊕ Bool) (q : E → ℤ) (i : I) :
    (incidence ℤ lo hi).transpose.mulVec q i =
      ∑ e, ((if Sum.inl i = hi e then q e else 0) -
        (if Sum.inl i = lo e then q e else 0)) := by
  change (∑ e, ((if Sum.inl i = hi e then 1 else 0) -
    (if Sum.inl i = lo e then 1 else 0)) * q e) = _
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

/-- The actual signed conservation equations imply the Dirichlet system. -/
theorem dirichlet_system_from_flux (lo hi : E → I ⊕ Bool) (z : I → ℤ) (H : ℤ)
    (hk : ∀ i : I, (∑ e,
      ((if Sum.inl i = hi e then potential z H (hi e) - potential z H (lo e) else 0) -
       (if Sum.inl i = lo e then potential z H (hi e) - potential z H (lo e) else 0))) = 0) :
    ((incidence ℤ lo hi).transpose * incidence ℤ lo hi).mulVec z =
      H • (-(incidence ℤ lo hi).transpose.mulVec (poleVector lo hi)) := by
  apply dirichlet_system
  funext i
  rw [transpose_flux]
  exact hk i

end Network

#print axioms gram_energy
#print axioms gram_det_ne_zero
#print axioms incidence_drop
#print axioms reach_constant
#print axioms incidence_injective
#print axioms rational_dirichlet_det_ne_zero
#print axioms integer_dirichlet_det_ne_zero
#print axioms drop_decomposition
#print axioms dirichlet_system
#print axioms transpose_flux
#print axioms dirichlet_system_from_flux
end Mo332294.Dirichlet
