import NetworkDeterminant
import IncidenceMinors
import CauchyBinetCore

/-! Combine the independently verified geometric, determinant, incidence-minor
and Cauchy--Binet results. The central-binomial prefix bound does not require
planarity or a geometric count of maximal segments. -/
namespace Mo332294.BinomialBound
open scoped BigOperators Matrix
open Mo332294.Grid Mo332294.NetworkDeterminant

/-- Gram bound with columns indexed by Fin r. -/
theorem gram_fin_bound {E : Type*} [Fintype E] [LinearOrder E]
    {r : ℕ} (B : Matrix E (Fin r) ℤ) (hB : IncidenceMinors.RowCondition B) :
    0 ≤ (B.transpose * B).det ∧
      (B.transpose * B).det.natAbs ≤ (Fintype.card E).choose r := by
  classical
  let minor (T : Finset E) : ℤ :=
    if h : T.card = r then (B.submatrix (T.orderEmbOfFin h) id).det else 0
  apply IncidenceMinors.gram_bound_from_minor_expansion r _ minor
  · intro T hT
    have hc : T.card = r := (Finset.mem_powersetCard.mp hT).2
    simpa only [minor, dif_pos hc] using
      (IncidenceMinors.minor_det_bound hB r (T.orderEmbOfFin hc) id
        (Function.injective_id : Function.Injective (id : Fin r → Fin r)))
  · rw [CauchyBinet.gram_expansion]
    apply Finset.sum_congr rfl
    intro T hT
    have hc : T.card = r := (Finset.mem_powersetCard.mp hT).2
    simp only [minor, dif_pos hc]

/-- The same result for an arbitrary finite column type. -/
theorem gram_bound {E I : Type*} [Fintype E] [LinearOrder E]
    [Fintype I] [DecidableEq I] (B : Matrix E I ℤ)
    (hB : IncidenceMinors.RowCondition B) :
    0 ≤ (B.transpose * B).det ∧
      (B.transpose * B).det.natAbs ≤ (Fintype.card E).choose (Fintype.card I) := by
  classical
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let C : Matrix E (Fin (Fintype.card I)) ℤ := B.submatrix id e
  have hc : IncidenceMinors.RowCondition C :=
    IncidenceMinors.rowCondition_submatrix hB id e e.injective
  have hm : C.transpose * C = (B.transpose * B).submatrix e e := by
    ext i j
    rfl
  have hd : (C.transpose * C).det = (B.transpose * B).det := by
    rw [hm, Matrix.det_submatrix_equiv_self]
  simpa only [hd] using gram_fin_bound C hc

/-- The actual geometric Laplacian has the binomial bound. -/
theorem geometric_gram_bound (S : Finset ℕ) (x y : ℕ → ℕ) (H : ℕ) :
    0 ≤ (laplacian S x y H).det ∧
    (laplacian S x y H).det.natAbs ≤
      S.card.choose (interiorVertices S x y H).card := by
  classical
  let B := reducedIncidence S x y H
  have he : B = IncidenceMinors.reduced (lower S x y H) (upper S x y H)
      (Sum.inl : Interior S x y H → Interior S x y H ⊕ Bool) := rfl
  have hc : IncidenceMinors.RowCondition B := by
    rw [he]
    exact IncidenceMinors.reduced_rowCondition _ _ _ Sum.inl_injective
  simpa [laplacian, B] using gram_bound B hc

/-- Full determinant bound with the actual number of interior vertices. -/
theorem geometric_binomial_bound {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hH : 0 < H) (hp : ∀ i ∈ S, 0 < i)
    (hf : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hs : separated S x y) (ha : (∑ i ∈ S, i^2) = W*H)
    (hprim : S.gcd id = 1) :
    0 < (laplacian S x y H).det ∧
    H ∣ (laplacian S x y H).det.natAbs ∧
    H ≤ (laplacian S x y H).det.natAbs ∧
    (laplacian S x y H).det.natAbs ≤
      S.card.choose (interiorVertices S x y H).card ∧
    ∀ i ∈ S, i ≤ H := by
  have hg := geometric_gram_bound S x y H
  have hn := (geometric_system hH hp hf hs ha).1
  have hb := geometric_primitive_bound hH hp hf hs ha hprim
  refine ⟨lt_of_le_of_ne hg.1 (Ne.symm hn), hb.1, hb.2.1, hg.2, ?_⟩
  intro i hi
  have hh := (hf i hi).2
  omega

/-- A bound depending only on the number of tiles, without a segment count. -/
theorem real_central_binomial_bound {S : Finset ℕ}
    (hp : ∀ i ∈ S, 0 < i) (hprim : S.gcd id = 1) (h : RealPacking S) :
    ∀ i ∈ S, i ≤ S.card.choose (S.card / 2) := by
  obtain ⟨W,H,x,y,hW,hH,hfit,hsep,harea⟩ := real_packing_to_integer hp h
  have hf : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H := fun i hi => (hfit i hi).2
  have hb := geometric_binomial_bound hH hp hf hsep harea hprim
  intro i hi
  exact ((hb.2.2.2.2 i hi).trans (hb.2.2.1.trans hb.2.2.2.1)).trans
    (Nat.choose_le_middle (interiorVertices S x y H).card S.card)

/-- A nonsingleton inventory of positive sizes at most n containing a prime
above n/2 must itself be primitive. No catalogue or scaling is required. -/
theorem large_prime_inventory_primitive {S : Finset ℕ} {n p : ℕ}
    (hp : p.Prime) (hlarge : n < 2*p) (hmem : p ∈ S)
    (hcard : 2 ≤ S.card) (hfit : ∀ j ∈ S, 0 < j ∧ j ≤ n) :
    S.gcd id = 1 := by
  have hdvd : S.gcd id ∣ p := Finset.gcd_dvd hmem
  rcases hp.eq_one_or_self_of_dvd _ hdvd with hd | hd
  · exact hd
  · have hsub : S ⊆ ({p} : Finset ℕ) := by
      intro j hj
      have hdj : S.gcd id ∣ j := Finset.gcd_dvd hj
      rw [hd] at hdj
      obtain ⟨q,hq⟩ := hdj
      obtain ⟨hjpos,hjle⟩ := hfit j hj
      have hqpos : 0 < q := by
        by_contra hn
        have hz : q = 0 := by omega
        simp [hz] at hq
        omega
      have hqone : q = 1 := by
        by_contra hn
        have hqtwo : 2 ≤ q := by omega
        have hmul := Nat.mul_le_mul_left p hqtwo
        omega
      simpa [hq,hqone]
    have hc := Finset.card_le_card hsub
    simp at hc
    omega

/-- Unconditional central-binomial bound for any family of tiled inventories
whose union is the prefix. Disjointness and at least two blocks are not needed. -/
theorem prefix_central_binomial_bound {P : Finset (Finset ℕ)} {n K : ℕ}
    (hn : 2 ≤ n) (hu : P.sup id = Finset.Icc 1 n)
    (ht : ∀ S ∈ P, 2 ≤ S.card ∧ S.card ≤ K ∧ RealPacking S) :
    n ≤ 2 * K.choose (K / 2) := by
  have hhalf : n / 2 ≠ 0 := by omega
  obtain ⟨p,hp,hpgt,hple⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) hhalf
  have hpn : p ≤ n := by omega
  have hlarge : n < 2*p := by omega
  have hmem : p ∈ P.sup id := by
    rw [hu]
    exact Finset.mem_Icc.mpr ⟨hp.pos,hpn⟩
  obtain ⟨S,hS,hpS⟩ := Finset.mem_sup.mp hmem
  obtain ⟨hc,hK,htile⟩ := ht S hS
  have hf : ∀ j ∈ S, 0 < j ∧ j ≤ n := by
    intro j hj
    have hm : j ∈ P.sup id := Finset.mem_sup.mpr ⟨S,hS,hj⟩
    rw [hu] at hm
    exact Finset.mem_Icc.mp hm
  have hprim := large_prime_inventory_primitive hp hlarge hpS hc hf
  have hb := real_central_binomial_bound (fun j hj => (hf j hj).1) hprim htile p hpS
  have hk := (Nat.choose_le_choose (S.card / 2) hK).trans
    (Nat.choose_le_middle (S.card / 2) K)
  omega

#print axioms gram_fin_bound
#print axioms gram_bound
#print axioms geometric_gram_bound
#print axioms geometric_binomial_bound
#print axioms real_central_binomial_bound
#print axioms large_prime_inventory_primitive
#print axioms prefix_central_binomial_bound
end Mo332294.BinomialBound
