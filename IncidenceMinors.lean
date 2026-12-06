import Mathlib

/-! Square minors of oriented incidence matrices are 0, 1 or -1.
The row condition below is inherited by deletion of rows and columns.
The Gram bound is stated conditional on the Cauchy--Binet identity,
which is not proved in this file. -/
namespace Mo332294.IncidenceMinors
open scoped BigOperators Matrix

/-- Entries are 0 or ±1; any two distinct nonzero entries in a row
are opposite. In particular each row has at most two nonzero entries. -/
def RowCondition {R C : Type*} (A : Matrix R C ℤ) : Prop :=
  (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) ∧
  ∀ i j k, j ≠ k → A i j ≠ 0 → A i k ≠ 0 → A i j = - A i k

theorem rowCondition_submatrix {R C R' C' : Type*}
    {A : Matrix R C ℤ} (h : RowCondition A)
    (f : R' → R) (g : C' → C) (hg : Function.Injective g) :
    RowCondition (A.submatrix f g) := by
  refine ⟨fun i j => h.1 (f i) (g j), ?_⟩
  intro i j k hjk hj hk
  exact h.2 (f i) (g j) (g k) (fun he => hjk (hg he)) hj hk

/-- Any matrix satisfying the row condition has determinant of absolute value
at most one. Induction uses a sparse row, or else the all-ones null vector. -/
theorem square_det_bound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : RowCondition A) : A.det.natAbs ≤ 1 := by
  classical
  induction n with
  | zero => simp [Matrix.det_fin_zero]
  | succ n ih =>
    by_cases hs : ∃ i j : Fin (n+1), ∀ k, k ≠ j → A i k = 0
    · obtain ⟨i,j,hj⟩ := hs
      let M := A.submatrix i.succAbove j.succAbove
      have hm : M.det.natAbs ≤ 1 :=
        ih M (rowCondition_submatrix h i.succAbove j.succAbove (Fin.succAbove_right_injective (p := j)))
      rw [Matrix.det_succ_row A i, Finset.sum_eq_single j]
      · change (((-1 : ℤ) ^ (i.val+j.val)) * A i j * M.det).natAbs ≤ 1
        have hab : (A i j).natAbs ≤ 1 := by
          obtain ⟨hl,hu⟩ := h.1 i j
          have hv : A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := by omega
          rcases hv with hv|hv|hv <;> norm_num [hv]
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
          Int.natAbs_one, one_pow, one_mul]
        calc
          _ ≤ 1 * M.det.natAbs := Nat.mul_le_mul_right _ hab
          _ ≤ 1 := by simpa using hm
      · intro k _ hkj
        rw [hj k hkj, mul_zero, zero_mul]
      · simp
    · push_neg at hs
      have hrow : ∀ i : Fin (n+1), (∑ j, A i j) = 0 := by
        intro i
        obtain ⟨j,_,hj⟩ := hs i 0
        obtain ⟨k,hkj,hk⟩ := hs i j
        have hjk : j ≠ k := Ne.symm hkj
        have hop := h.2 i j k hjk hj hk
        have hz : ∀ l, l ≠ j → l ≠ k → A i l = 0 := by
          intro l hlj hlk
          by_contra hln
          have h1 := h.2 i l j hlj hln hj
          have h2 := h.2 i l k hlk hln hk
          omega
        calc
          (∑ l, A i l) = ∑ l ∈ ({j,k} : Finset (Fin (n+1))), A i l := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            exact hz l hl.1 hl.2
          _ = 0 := by rw [Finset.sum_pair hjk]; omega
      have hker : A.mulVec (fun _ => (1 : ℤ)) = 0 := by
        funext i
        change (∑ j, A i j * 1) = 0
        simpa only [mul_one] using hrow i
      have hd : A.det = 0 := by
        by_contra hn
        have hv := Matrix.eq_zero_of_mulVec_eq_zero hn hker
        have he := congrFun hv (0 : Fin (n+1))
        norm_num at he
      simp [hd]

/-- In particular, every square submatrix with distinct columns has
absolute determinant at most one (distinct rows are not required). -/
theorem minor_det_bound {R C : Type*} {A : Matrix R C ℤ}
    (h : RowCondition A) (n : ℕ) (f : Fin n → R) (g : Fin n → C)
    (hg : Function.Injective g) : (A.submatrix f g).det.natAbs ≤ 1 :=
  square_det_bound n _ (rowCondition_submatrix h f g hg)

/-- Reduced oriented incidence, with an arbitrary set of omitted vertices. -/
def reduced {E V C : Type*} [DecidableEq V]
    (lo hi : E → V) (incl : C → V) : Matrix E C ℤ :=
  fun e j => (if incl j = hi e then 1 else 0) - (if incl j = lo e then 1 else 0)

theorem reduced_rowCondition {E V C : Type*} [DecidableEq V]
    (lo hi : E → V) (incl : C → V) (hincl : Function.Injective incl) :
    RowCondition (reduced lo hi incl) := by
  have hentry : ∀ e j, -1 ≤ reduced lo hi incl e j ∧ reduced lo hi incl e j ≤ 1 := by
    intro e j
    unfold reduced
    split_ifs <;> norm_num
  have hpos : ∀ e j, reduced lo hi incl e j = 1 → incl j = hi e := by
    intro e j h
    unfold reduced at h
    split_ifs at h <;> simp_all
  have hneg : ∀ e j, reduced lo hi incl e j = -1 → incl j = lo e := by
    intro e j h
    unfold reduced at h
    split_ifs at h <;> simp_all
  refine ⟨hentry, ?_⟩
  intro e j k hjk hj hk
  have h1 := hentry e j
  have h2 := hentry e k
  have hp : ¬ (reduced lo hi incl e j = 1 ∧ reduced lo hi incl e k = 1) := by
    rintro ⟨ha,hb⟩
    exact hjk (hincl ((hpos e j ha).trans (hpos e k hb).symm))
  have hn : ¬ (reduced lo hi incl e j = -1 ∧ reduced lo hi incl e k = -1) := by
    rintro ⟨ha,hb⟩
    exact hjk (hincl ((hneg e j ha).trans (hneg e k hb).symm))
  omega

theorem reduced_minor_bound {E V C : Type*} [DecidableEq V]
    (lo hi : E → V) (incl : C → V) (hincl : Function.Injective incl)
    (n : ℕ) (f : Fin n → E) (g : Fin n → C) (hg : Function.Injective g) :
    ((reduced lo hi incl).submatrix f g).det.natAbs ≤ 1 :=
  minor_det_bound (reduced_rowCondition lo hi incl hincl) n f g hg

/-- The arithmetic consequence of a sum-of-squares Cauchy--Binet formula.
The identity hformula must be established separately. -/
theorem gram_bound_from_minor_expansion {E : Type*} [Fintype E] [DecidableEq E]
    (r : ℕ) (D : ℤ) (minor : Finset E → ℤ)
    (hminor : ∀ T ∈ (Finset.univ : Finset E).powersetCard r,
      (minor T).natAbs ≤ 1)
    (hformula : D = ∑ T ∈ (Finset.univ : Finset E).powersetCard r, (minor T)^2) :
    0 ≤ D ∧ D.natAbs ≤ (Fintype.card E).choose r := by
  have hlo : 0 ≤ D := by
    rw [hformula]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hhi : D ≤ ((Fintype.card E).choose r : ℤ) := by
    rw [hformula]
    calc
      _ ≤ ∑ T ∈ (Finset.univ : Finset E).powersetCard r, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro T hT
        have h := hminor T hT
        have ht : minor T = -1 ∨ minor T = 0 ∨ minor T = 1 := by
          by_cases hsign : 0 ≤ minor T
          · have he := Int.natAbs_of_nonneg hsign
            omega
          · have he := Int.natAbs_of_nonneg (show 0 ≤ -(minor T) by omega)
            rw [Int.natAbs_neg] at he
            omega
        rcases ht with ht|ht|ht <;> simp [ht]
      _ = _ := by simp [Finset.card_powersetCard]
  refine ⟨hlo, ?_⟩
  have he := Int.natAbs_of_nonneg hlo
  omega

#print axioms rowCondition_submatrix
#print axioms square_det_bound
#print axioms minor_det_bound
#print axioms reduced_rowCondition
#print axioms reduced_minor_bound
#print axioms gram_bound_from_minor_expansion
end Mo332294.IncidenceMinors
