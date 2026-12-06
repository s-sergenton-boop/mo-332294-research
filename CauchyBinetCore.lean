import Mathlib

/-! Rectangular Cauchy--Binet by expanding rows, grouping choices by their
finite image, and applying the square determinant product theorem to each
fiber. Standalone candidate for local verification. -/
namespace Mo332294.CauchyBinet
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R]
variable {E : Type*} [Fintype E] [LinearOrder E]
variable {n : ℕ}

def selectedTerm (A : Matrix (Fin n) E R) (B : Matrix E (Fin n) R)
    (f : Fin n → E) : R :=
  (∏ i, A i (f i)) * (B.submatrix f id).det

def selectedImage (f : Fin n → E) : Finset E := Finset.univ.image f

/-- Expansion of the determinant by multilinearity of its rows. -/
theorem row_expansion (A : Matrix (Fin n) E R) (B : Matrix E (Fin n) R) :
    (A * B).det = ∑ f : Fin n → E, selectedTerm A B f := by
  classical
  let g : Fin n → E → Fin n → R := fun i e j => A i e * B e j
  have hm : A * B = (fun i => ∑ e : E, g i e) := by
    ext i j
    simp [Matrix.mul_apply, g, Finset.sum_apply]
  calc
    (A * B).det = Matrix.detRowAlternating (fun i => ∑ e : E, g i e) := by rw [hm] <;> rfl
    _ = ∑ f : Fin n → E, Matrix.detRowAlternating (fun i => g i (f i)) :=
      Matrix.detRowAlternating.toMultilinearMap.map_sum g
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      change (Matrix.of (fun i j => A i (f i) * B (f i) j)).det = _
      exact Matrix.det_mul_column (fun i => A i (f i)) (B.submatrix f id)

/-- Repeated chosen rows make the term zero. -/
theorem noninjective_term_zero (A : Matrix (Fin n) E R) (B : Matrix E (Fin n) R)
    (f : Fin n → E) (hf : ¬ Function.Injective f) : selectedTerm A B f = 0 := by
  classical
  have hdup : ∃ i j : Fin n, f i = f j ∧ i ≠ j := by
    by_contra hn
    apply hf
    intro i j hij
    by_contra he
    exact hn ⟨i,j,hij,he⟩
  obtain ⟨i,j,hij,he⟩ := hdup
  have hd : (B.submatrix f id).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := i) (j := j) he
    funext k
    change B (f i) k = B (f j) k
    rw [hij]
  simp [selectedTerm, hd]

theorem injective_image_card (f : Fin n → E) (hf : Function.Injective f) :
    (selectedImage f).card = n := by
  rw [selectedImage, Finset.card_image_of_injective _ hf]
  simp

noncomputable def subsetTerm (A : Matrix (Fin n) E R) (B : Matrix E (Fin n) R)
    (T : Finset E) : R :=
  if h : T.card = n then
    (A.submatrix id (T.orderEmbOfFin h)).det *
      (B.submatrix (T.orderEmbOfFin h) id).det
  else 0

/-- For a fixed n-element image, reindex choices by all endomaps of Fin n.
The non-surjective choices vanish because they repeat a row. -/
theorem fiber_expansion (A : Matrix (Fin n) E R) (B : Matrix E (Fin n) R)
    (T : Finset E) (hT : T.card = n) :
    (∑ f ∈ (Finset.univ : Finset (Fin n → E)).filter
      (fun f => selectedImage f = T), selectedTerm A B f) = subsetTerm A B T := by
  classical
  let e : Fin n → E := T.orderEmbOfFin hT
  let comp : (Fin n → Fin n) → (Fin n → E) := fun g => e ∘ g
  let A' : Matrix (Fin n) (Fin n) R := A.submatrix id e
  let B' : Matrix (Fin n) (Fin n) R := B.submatrix e id
  have he : Function.Injective e := (T.orderEmbOfFin hT).injective
  have hc : Function.Injective comp := by
    intro g h hgh
    funext i
    exact he (congrFun hgh i)
  have hmem : ∀ i, e i ∈ T := T.orderEmbOfFin_mem hT
  have hout : ∀ f ∉ Set.range comp,
      (if selectedImage f = T then selectedTerm A B f else 0) = 0 := by
    intro f hf
    by_cases h : selectedImage f = T
    · exfalso
      apply hf
      have hm : ∀ i, f i ∈ T := by
        intro i
        rw [← h]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      refine ⟨fun i => (T.orderIsoOfFin hT).symm ⟨f i, hm i⟩, ?_⟩
      funext i
      change e ((T.orderIsoOfFin hT).symm ⟨f i, hm i⟩) = f i
      exact congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨f i, hm i⟩)
    · simp [h]
  have hpoint : ∀ g : Fin n → Fin n,
      selectedTerm A' B' g =
        (if selectedImage (comp g) = T then selectedTerm A B (comp g) else 0) := by
    intro g
    have ht : selectedTerm A' B' g = selectedTerm A B (comp g) := rfl
    rw [ht]
    by_cases h : selectedImage (comp g) = T
    · simp [h]
    · rw [if_neg h]
      apply noninjective_term_zero
      intro hi
      apply h
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
        exact hmem (g i)
      · rw [hT, injective_image_card _ hi]
  have hreindex := Fintype.sum_of_injective comp hc
    (selectedTerm A' B')
    (fun f => if selectedImage f = T then selectedTerm A B f else 0)
    hout hpoint
  calc
    _ = ∑ f : Fin n → E, if selectedImage f = T then selectedTerm A B f else 0 := by
      rw [Finset.sum_filter]
    _ = ∑ g : Fin n → Fin n, selectedTerm A' B' g := hreindex.symm
    _ = (A' * B').det := (row_expansion A' B').symm
    _ = subsetTerm A B T := by
      rw [Matrix.det_mul]
      simp only [subsetTerm, dif_pos hT]
      <;> rfl

/-- Cauchy--Binet, including the case n > card E. -/
theorem cauchy_binet (A : Matrix (Fin n) E R) (B : Matrix E (Fin n) R) :
    (A * B).det = ∑ T ∈ (Finset.univ : Finset E).powersetCard n, subsetTerm A B T := by
  classical
  let U : Finset (Fin n → E) := Finset.univ.filter Function.Injective
  let P : Finset (Finset E) := (Finset.univ : Finset E).powersetCard n
  have hU : ∀ f ∈ U, selectedImage f ∈ P := by
    intro f hf
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      injective_image_card f (Finset.mem_filter.mp hf).2⟩
  rw [row_expansion]
  calc
    _ = ∑ f ∈ U, selectedTerm A B f := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro f _ hf
      exact noninjective_term_zero A B f (by simpa [U] using hf)
    _ = ∑ T ∈ P, ∑ f ∈ U.filter (fun f => selectedImage f = T), selectedTerm A B f :=
      (Finset.sum_fiberwise_of_maps_to hU (selectedTerm A B)).symm
    _ = ∑ T ∈ P, subsetTerm A B T := by
      apply Finset.sum_congr rfl
      intro T hT
      have hcard : T.card = n := (Finset.mem_powersetCard.mp hT).2
      rw [← fiber_expansion A B T hcard]
      apply Finset.sum_subset
      · intro f hf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩
      · intro f hf hnot
        have hI : ¬ Function.Injective f := by
          intro hI
          apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩,
            (Finset.mem_filter.mp hf).2⟩
        exact noninjective_term_zero A B f hI

/-- The Gram determinant is a sum of squares of maximal minors. -/
theorem gram_expansion (B : Matrix E (Fin n) R) :
    (B.transpose * B).det =
      ∑ T ∈ (Finset.univ : Finset E).powersetCard n,
        if h : T.card = n then (B.submatrix (T.orderEmbOfFin h) id).det ^ 2 else 0 := by
  classical
  rw [cauchy_binet]
  apply Finset.sum_congr rfl
  intro T hT
  have hcard : T.card = n := (Finset.mem_powersetCard.mp hT).2
  simp only [subsetTerm, dif_pos hcard, pow_two]
  have he : B.transpose.submatrix id (T.orderEmbOfFin hcard) =
      (B.submatrix (T.orderEmbOfFin hcard) id).transpose := rfl
  rw [he, Matrix.det_transpose]

#print axioms row_expansion
#print axioms noninjective_term_zero
#print axioms injective_image_card
#print axioms fiber_expansion
#print axioms cauchy_binet
#print axioms gram_expansion
end Mo332294.CauchyBinet
