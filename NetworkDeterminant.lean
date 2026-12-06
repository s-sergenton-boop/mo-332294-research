import GridCoverage
import DirichletCore
import DeterminantCore

/-! Explicit identification of the geometric network with the two-pole
matrix model. No planarity or determinant upper bound is assumed here. -/
namespace Mo332294.NetworkDeterminant
open scoped BigOperators Matrix
open Mo332294.Grid

/-- The finite set of strictly interior horizontal segments. -/
def interiorVertices (S : Finset ℕ) (x y : ℕ → ℕ) (H : ℕ) : Finset (ℕ × ℕ) :=
  (networkVertices S x y).filter (fun v => 0 < v.1 ∧ v.1 < H)

abbrev Interior (S : Finset ℕ) (x y : ℕ → ℕ) (H : ℕ) :=
  ↥(interiorVertices S x y H)

/-- Encode interior vertices by their subtype and the poles by Booleans. -/
def encode (S : Finset ℕ) (x y : ℕ → ℕ) (H : ℕ) (v : ℕ × ℕ) :
    Interior S x y H ⊕ Bool :=
  if h : v ∈ interiorVertices S x y H then Sum.inl ⟨v,h⟩
  else Sum.inr (decide (v.1 = H))

def lower (S : Finset ℕ) (x y : ℕ → ℕ) (H : ℕ) (i : ↥S) :
    Interior S x y H ⊕ Bool := encode S x y H (lowerVertex S x y i.val)

def upper (S : Finset ℕ) (x y : ℕ → ℕ) (H : ℕ) (i : ↥S) :
    Interior S x y H ⊕ Bool := encode S x y H (upperVertex S x y i.val)

def heightVector (S : Finset ℕ) (x y : ℕ → ℕ) (H : ℕ)
    (v : Interior S x y H) : ℤ := v.val.1

/-- Interior vertex equality is preserved exactly by the encoding. -/
theorem encode_interior_iff (S : Finset ℕ) (x y : ℕ → ℕ) (H : ℕ)
    (v : ℕ × ℕ) (j : Interior S x y H) :
    encode S x y H v = Sum.inl j ↔ v = j.val := by
  unfold encode
  split
  next h =>
    constructor
    · intro he
      exact congrArg Subtype.val (Sum.inl.inj he)
    · intro he
      exact congrArg Sum.inl (Subtype.ext he)
  next h =>
    constructor
    · intro he
      cases he
    · intro he
      exact False.elim (h (he.symm ▸ j.property))

/-- The algebraic potential agrees with the geometric height on each vertex. -/
theorem encoded_potential {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hH : 0 < H) (hf : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    {v : ℕ × ℕ} (hv : v ∈ networkVertices S x y) :
    Dirichlet.potential (heightVector S x y H) (H : ℤ) (encode S x y H v) = (v.1 : ℤ) := by
  have hb := network_vertex_bounds hf hv
  by_cases hm : v ∈ interiorVertices S x y H
  · simp [encode,hm,heightVector,Dirichlet.potential,Dirichlet.zeroExtend,Dirichlet.topUnit]
  · have hn : ¬ (0 < v.1 ∧ v.1 < H) := by
      intro hh
      exact hm (Finset.mem_filter.mpr ⟨hv,hh⟩)
    have he : v.1 = 0 ∨ v.1 = H := by omega
    rcases he with he | he
    · simp [encode,hm,he,Ne.symm (Nat.ne_of_gt hH),Dirichlet.potential,
        Dirichlet.zeroExtend,Dirichlet.topUnit]
    · simp [encode,hm,he,Dirichlet.potential,Dirichlet.zeroExtend,Dirichlet.topUnit]

/-- Transport geometric walks to the abstract two-pole network. -/
theorem encode_reach {S : Finset ℕ} {x y : ℕ → ℕ} (H : ℕ)
    {v w : ℕ × ℕ} (hr : DirectedReach S x y v w) :
    Dirichlet.Reach (lower S x y H) (upper S x y H)
      (encode S x y H v) (encode S x y H w) := by
  induction hr with
  | refl v => exact Dirichlet.Reach.refl _
  | edge i hi =>
    exact Dirichlet.Reach.edge (lo := lower S x y H)
      (hi := upper S x y H) (⟨i, hi⟩ : ↥S)
  | trans _ _ h₁ h₂ => exact Dirichlet.Reach.trans h₁ h₂

/-- Every interior vertex is reachable from the bottom in the matrix model. -/
theorem encoded_reachable {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hH : 0 < H) (hp : ∀ i ∈ S, 0 < i)
    (hf : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hs : separated S x y) (ha : (∑ i ∈ S, i^2) = W*H)
    (j : Interior S x y H) :
    Dirichlet.Reach (lower S x y H) (upper S x y H) (Sum.inr false) (Sum.inl j) := by
  have hj : j.val ∈ networkVertices S x y := (Finset.mem_filter.mp j.property).1
  have hr := encode_reach H (network_vertex_reach hp hf hs ha hj).1
  have hb : encode S x y H (0,0) = Sum.inr false := by
    simp [encode,interiorVertices,Ne.symm (Nat.ne_of_gt hH)]
  rw [hb, (encode_interior_iff S x y H j.val j).mpr rfl] at hr
  exact hr

/-- Integer potential differences equal the square labels. -/
theorem encoded_drop {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hH : 0 < H) (hf : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H) (i : ↥S) :
    Dirichlet.potential (heightVector S x y H) (H : ℤ) (upper S x y H i) -
    Dirichlet.potential (heightVector S x y H) (H : ℤ) (lower S x y H i) = (i.val : ℤ) := by
  have hl : lowerVertex S x y i.val ∈ networkVertices S x y :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩))
  have hu : upperVertex S x y i.val ∈ networkVertices S x y :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩))
  unfold lower upper
  rw [encoded_potential hH hf hu, encoded_potential hH hf hl]
  change ((y i.val+i.val : ℕ) : ℤ) - (y i.val : ℤ) = (i.val : ℤ)
  omega

/-- Kirchhoff conservation becomes exactly the signed matrix flux equation. -/
theorem encoded_flux {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hH : 0 < H) (hp : ∀ i ∈ S, 0 < i)
    (hf : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hs : separated S x y) (ha : (∑ i ∈ S, i^2) = W*H)
    (j : Interior S x y H) :
    (∑ i : ↥S,
      ((if Sum.inl j = upper S x y H i then
          Dirichlet.potential (heightVector S x y H) (H : ℤ) (upper S x y H i) -
          Dirichlet.potential (heightVector S x y H) (H : ℤ) (lower S x y H i) else 0) -
       (if Sum.inl j = lower S x y H i then
          Dirichlet.potential (heightVector S x y H) (H : ℤ) (upper S x y H i) -
          Dirichlet.potential (heightVector S x y H) (H : ℤ) (lower S x y H i) else 0))) = 0 := by
  have hj := Finset.mem_filter.mp j.property
  have hc := network_kirchhoff hp hf hs ha hj.1 hj.2.1 hj.2.2
  have hcz : (∑ i ∈ S.filter (fun i => lowerVertex S x y i = j.val), (i : ℤ)) =
      ∑ i ∈ S.filter (fun i => upperVertex S x y i = j.val), (i : ℤ) := by
    simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℤ)) hc
  have hterm : ∀ i : ↥S,
    (Sum.inl j = upper S x y H i ↔ upperVertex S x y i.val = j.val) ∧
    (Sum.inl j = lower S x y H i ↔ lowerVertex S x y i.val = j.val) := by
    intro i
    exact ⟨eq_comm.trans (encode_interior_iff S x y H _ j),
      eq_comm.trans (encode_interior_iff S x y H _ j)⟩
  calc
    _ = ∑ i : ↥S, ((if upperVertex S x y i.val = j.val then (i.val : ℤ) else 0) -
                  (if lowerVertex S x y i.val = j.val then (i.val : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [encoded_drop hH hf i, (hterm i).1, (hterm i).2]
    _ = ∑ i ∈ S, ((if upperVertex S x y i = j.val then (i : ℤ) else 0) -
                  (if lowerVertex S x y i = j.val then (i : ℤ) else 0)) :=
      Finset.sum_coe_sort S (fun i : ℕ =>
        (if upperVertex S x y i = j.val then (i : ℤ) else 0) -
        (if lowerVertex S x y i = j.val then (i : ℤ) else 0))
    _ = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← hcz, sub_self]

/-- The actual reduced incidence matrix of the geometric network. -/
def reducedIncidence (S : Finset ℕ) (x y : ℕ → ℕ) (H : ℕ) :
    Matrix ↥S (Interior S x y H) ℤ :=
  Dirichlet.incidence ℤ (lower S x y H) (upper S x y H)

def laplacian (S : Finset ℕ) (x y : ℕ → ℕ) (H : ℕ) :
    Matrix (Interior S x y H) (Interior S x y H) ℤ :=
  (reducedIncidence S x y H).transpose * reducedIncidence S x y H

/-- The geometric Dirichlet matrix is nonsingular and satisfies its integer system. -/
theorem geometric_system {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hH : 0 < H) (hp : ∀ i ∈ S, 0 < i)
    (hf : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hs : separated S x y) (ha : (∑ i ∈ S, i^2) = W*H) :
    (laplacian S x y H).det ≠ 0 ∧
    (laplacian S x y H).mulVec (heightVector S x y H) =
      (H : ℤ) • (-(reducedIncidence S x y H).transpose.mulVec
        (Dirichlet.poleVector (lower S x y H) (upper S x y H))) := by
  constructor
  · exact Dirichlet.integer_dirichlet_det_ne_zero _ _ (encoded_reachable hH hp hf hs ha)
  · exact Dirichlet.dirichlet_system_from_flux _ _ _ _ (encoded_flux hH hp hf hs ha)

/-- Unconditional determinant divisibility for a primitive integer tiling.
No nonsingularity or matrix-equation premise remains. -/
theorem geometric_primitive_bound {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hH : 0 < H) (hp : ∀ i ∈ S, 0 < i)
    (hf : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hs : separated S x y) (ha : (∑ i ∈ S, i^2) = W*H)
    (hprim : S.gcd id = 1) :
    H ∣ (laplacian S x y H).det.natAbs ∧
    H ≤ (laplacian S x y H).det.natAbs ∧
    ∀ i ∈ S, i ≤ (laplacian S x y H).det.natAbs := by
  have hsys := geometric_system hH hp hf hs ha
  let A := laplacian S x y H
  let z := heightVector S x y H
  let b := -(reducedIncidence S x y H).transpose.mulVec
        (Dirichlet.poleVector (lower S x y H) (upper S x y H))
  have hv : ∀ v : Interior S x y H ⊕ Bool, (H : ℤ) ∣ A.det * Dirichlet.potential z (H : ℤ) v := by
    intro v
    cases v with
    | inl j =>
      simpa [Dirichlet.potential,Dirichlet.zeroExtend,Dirichlet.topUnit] using
        Determinant.system_coordinate_dvd A z b (H : ℤ) hsys.2 j
    | inr p =>
      cases p
      · simp [Dirichlet.potential,Dirichlet.zeroExtend,Dirichlet.topUnit]
      · refine ⟨A.det, ?_⟩
        simp [Dirichlet.potential,Dirichlet.zeroExtend,Dirichlet.topUnit,mul_comm]
  have hd : ∀ i ∈ S, (H : ℤ) ∣ A.det * (i : ℤ) := by
    intro i hi
    let e : ↥S := ⟨i,hi⟩
    have he := encoded_drop hH hf e
    change Dirichlet.potential z (H : ℤ) (upper S x y H e) -
      Dirichlet.potential z (H : ℤ) (lower S x y H e) = (i : ℤ) at he
    rw [← he,mul_sub]
    exact dvd_sub (hv _) (hv _)
  have hdiv := Determinant.primitive_height_dvd hprim hd
  have hb := Nat.le_of_dvd (Int.natAbs_pos.mpr hsys.1) hdiv
  refine ⟨hdiv,hb,?_⟩
  intro i hi
  have hh := (hf i hi).2
  exact (show i ≤ H by omega).trans hb

/-- Real-coordinate primitive tilings admit the same unconditional bound. -/
theorem real_primitive_bound {S : Finset ℕ}
    (hp : ∀ i ∈ S, 0 < i) (hprim : S.gcd id = 1) (h : RealPacking S) :
    ∃ (W H : ℕ) (x y : ℕ → ℕ), 0 < W ∧ 0 < H ∧
      (∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H) ∧ separated S x y ∧
      (∑ i ∈ S, i^2) = W*H ∧
      H ∣ (laplacian S x y H).det.natAbs ∧
      H ≤ (laplacian S x y H).det.natAbs ∧
      ∀ i ∈ S, i ≤ (laplacian S x y H).det.natAbs := by
  obtain ⟨W,H,x,y,hW,hH,hfit,hsep,harea⟩ := real_packing_to_integer hp h
  have hf : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H := fun i hi => (hfit i hi).2
  exact ⟨W,H,x,y,hW,hH,hf,hsep,harea, geometric_primitive_bound hH hp hf hsep harea hprim⟩

#print axioms encode_interior_iff
#print axioms encoded_potential
#print axioms encode_reach
#print axioms encoded_reachable
#print axioms encoded_drop
#print axioms encoded_flux
#print axioms geometric_system
#print axioms geometric_primitive_bound
#print axioms real_primitive_bound
end Mo332294.NetworkDeterminant
