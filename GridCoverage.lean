import Mathlib

/-! From integer packing certificates to exact cell and row coverage.
The real-to-integer converse and the connected maximal segments are not
proved in this file. -/
namespace Mo332294.Grid
open scoped BigOperators

def cells (x y : ℕ → ℕ) (i : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico (x i) (x i+i)).product (Finset.Ico (y i) (y i+i))

def board (W H : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range W).product (Finset.range H)

def separated (S : Finset ℕ) (x y : ℕ → ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    x i+i ≤ x j ∨ x j+j ≤ x i ∨ y i+i ≤ y j ∨ y j+j ≤ y i

theorem cells_card (x y : ℕ → ℕ) (i : ℕ) : (cells x y i).card = i^2 := by
  simp [cells, Finset.card_product, pow_two]

theorem cells_disjoint {S : Finset ℕ} {x y : ℕ → ℕ}
    (hsep : separated S x y) : (↑S : Set ℕ).PairwiseDisjoint (cells x y) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  change p ∈ (Finset.Ico (x i) (x i+i)).product (Finset.Ico (y i) (y i+i)) at hpi
  change p ∈ (Finset.Ico (x j) (x j+j)).product (Finset.Ico (y j) (y j+j)) at hpj
  have hix := Finset.mem_Ico.mp (Finset.mem_product.mp hpi).1
  have hiy := Finset.mem_Ico.mp (Finset.mem_product.mp hpi).2
  have hjx := Finset.mem_Ico.mp (Finset.mem_product.mp hpj).1
  have hjy := Finset.mem_Ico.mp (Finset.mem_product.mp hpj).2
  rcases hix with ⟨hixl,hixr⟩
  rcases hiy with ⟨hiyl,hiyr⟩
  rcases hjx with ⟨hjxl,hjxr⟩
  rcases hjy with ⟨hjyl,hjyr⟩
  have h := hsep i (by simpa using hi) j (by simpa using hj) hij
  rcases h with h | h | h | h <;> omega

/-- Area equality plus containment and separation forces exact unit-cell coverage. -/
theorem exact_cells {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (harea : (∑ i ∈ S, i^2) = W*H) :
    S.biUnion (cells x y) = board W H := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨i,hi,hpi⟩ := Finset.mem_biUnion.mp hp
    have hf := hfit i hi
    change p ∈ (Finset.Ico (x i) (x i+i)).product (Finset.Ico (y i) (y i+i)) at hpi
    have hx := Finset.mem_Ico.mp (Finset.mem_product.mp hpi).1
    have hy := Finset.mem_Ico.mp (Finset.mem_product.mp hpi).2
    rcases hx with ⟨hxl,hxr⟩
    rcases hy with ⟨hyl,hyr⟩
    rcases hf with ⟨hfx,hfy⟩
    change p ∈ (Finset.range W).product (Finset.range H)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩
  · rw [Finset.card_biUnion (cells_disjoint hsep)]
    have hbcard : (board W H).card = W*H := by
      simp [board, Finset.card_product]
    rw [hbcard]
    simp only [cells_card]
    exact le_of_eq harea.symm

/-- Every board cell belongs to exactly one labelled square. -/
theorem unique_cell {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hcover : S.biUnion (cells x y) = board W H)
    (hsep : separated S x y) {a b : ℕ} (ha : a < W) (hb : b < H) :
    ∃! i : ℕ, i ∈ S ∧ (a,b) ∈ cells x y i := by
  have hp : (a,b) ∈ S.biUnion (cells x y) := by
    rw [hcover]
    simp [board,ha,hb]
  obtain ⟨i,hi,hpi⟩ := Finset.mem_biUnion.mp hp
  refine ⟨i,⟨hi,hpi⟩,?_⟩
  intro j hj
  by_contra hji
  have hd := cells_disjoint hsep (show j ∈ (↑S : Set ℕ) from hj.1)
    (show i ∈ (↑S : Set ℕ) from hi) hji
  exact Finset.disjoint_left.mp hd hj.2 hpi

def active (S : Finset ℕ) (y : ℕ → ℕ) (b : ℕ) : Finset ℕ :=
  S.filter (fun i => y i ≤ b ∧ b < y i+i)

def span (x : ℕ → ℕ) (i : ℕ) : Finset ℕ := Finset.Ico (x i) (x i+i)

theorem row_partition {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hcover : S.biUnion (cells x y) = board W H)
    {b : ℕ} (hb : b < H) : (active S y b).biUnion (span x) = Finset.range W := by
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp ha
    have hs := (Finset.mem_filter.mp hi).1
    have hf := hfit i hs
    simp only [span, Finset.mem_Ico] at hai
    exact Finset.mem_range.mpr (by omega)
  · intro ha
    have hp : (a,b) ∈ S.biUnion (cells x y) := by
      rw [hcover]
      simp [board,Finset.mem_range.mp ha,hb]
    obtain ⟨i,hi,hpi⟩ := Finset.mem_biUnion.mp hp
    change (a,b) ∈ (Finset.Ico (x i) (x i+i)).product (Finset.Ico (y i) (y i+i)) at hpi
    have hpairs := Finset.mem_product.mp hpi
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,Finset.mem_Ico.mp hpairs.2⟩,hpairs.1⟩

theorem row_disjoint {S : Finset ℕ} {x y : ℕ → ℕ} {b : ℕ}
    (hsep : separated S x y) : (↑(active S y b) : Set ℕ).PairwiseDisjoint (span x) := by
  intro i hi j hj hij
  have hi' : i ∈ active S y b := by simpa using hi
  have hj' : j ∈ active S y b := by simpa using hj
  obtain ⟨hiS,hib⟩ := Finset.mem_filter.mp hi'
  obtain ⟨hjS,hjb⟩ := Finset.mem_filter.mp hj'
  apply Finset.disjoint_left.mpr
  intro a hai haj
  simp only [span, Finset.mem_Ico] at hai haj
  have h := hsep i hiS j hjS hij
  rcases h with h | h | h | h <;> omega

/-- Every horizontal unit row has exactly width W in active square sizes. -/
theorem row_load {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (harea : (∑ i ∈ S, i^2) = W*H)
    {b : ℕ} (hb : b < H) : (∑ i ∈ active S y b, i) = W := by
  have he := congrArg Finset.card (row_partition hfit (exact_cells hfit hsep harea) hb)
  rw [Finset.card_biUnion (row_disjoint hsep)] at he
  simpa [span] using he

#print axioms cells_card
#print axioms cells_disjoint
#print axioms exact_cells
#print axioms unique_cell
#print axioms row_partition
#print axioms row_disjoint
#print axioms row_load
end Mo332294.Grid

/-! Local conservation on horizontal boundary components. The final theorem
assumes that the chosen column set does not split any incident tile span.
Constructing maximal components and proving planarity are separate tasks. -/
namespace Mo332294.Grid
open scoped BigOperators

def starts (S : Finset ℕ) (y : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  S.filter (fun i => y i = t)

def ends (S : Finset ℕ) (y : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  S.filter (fun i => y i+i = t)

theorem same_row_unique {S : Finset ℕ} {x y : ℕ → ℕ} {b a i j : ℕ}
    (hsep : separated S x y) (hi : i ∈ active S y b)
    (hj : j ∈ active S y b) (hai : a ∈ span x i) (haj : a ∈ span x j) : i = j := by
  by_contra hn
  have hd := row_disjoint hsep (show i ∈ (↑(active S y b) : Set ℕ) from hi)
    (show j ∈ (↑(active S y b) : Set ℕ) from hj) hn
  exact Finset.disjoint_left.mp hd hai haj

/-- At each internal level, the columns of starting squares are exactly
those of ending squares. This is a pointwise, not just numerical, identity. -/
theorem boundary_columns {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (hcover : S.biUnion (cells x y) = board W H)
    {t : ℕ} (ht : 0 < t) (htH : t < H) :
    (starts S y t).biUnion (span x) = (ends S y t).biUnion (span x) := by
  have hprev : t-1 < H := by omega
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hiS,hit⟩ := Finset.mem_filter.mp (show i ∈ S.filter (fun k => y k = t) from hi)
    have hip := hpos i hiS
    have hiact : i ∈ active S y t := Finset.mem_filter.mpr ⟨hiS, by omega⟩
    have har : a ∈ Finset.range W := by
      rw [← row_partition hfit hcover htH]
      exact Finset.mem_biUnion.mpr ⟨i,hiact,hai⟩
    have hau : a ∈ (active S y (t-1)).biUnion (span x) := by
      rw [row_partition hfit hcover hprev]
      exact har
    obtain ⟨j,hj,haj⟩ := Finset.mem_biUnion.mp hau
    obtain ⟨hjS,hjl,hjr⟩ := Finset.mem_filter.mp hj
    have hje : y j+j = t := by
      by_contra hn
      have hjact : j ∈ active S y t := Finset.mem_filter.mpr ⟨hjS, by omega⟩
      have he := same_row_unique hsep hiact hjact hai haj
      subst j
      omega
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨hjS,hje⟩,haj⟩
  · intro ha
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hiS,hit⟩ := Finset.mem_filter.mp (show i ∈ S.filter (fun k => y k+k = t) from hi)
    have hip := hpos i hiS
    have hiact : i ∈ active S y (t-1) := Finset.mem_filter.mpr ⟨hiS, by omega⟩
    have har : a ∈ Finset.range W := by
      rw [← row_partition hfit hcover hprev]
      exact Finset.mem_biUnion.mpr ⟨i,hiact,hai⟩
    have hau : a ∈ (active S y t).biUnion (span x) := by
      rw [row_partition hfit hcover htH]
      exact har
    obtain ⟨j,hj,haj⟩ := Finset.mem_biUnion.mp hau
    obtain ⟨hjS,hjl,hjr⟩ := Finset.mem_filter.mp hj
    have hjs : y j = t := by
      by_contra hn
      have hjact : j ∈ active S y (t-1) := Finset.mem_filter.mpr ⟨hjS, by omega⟩
      have he := same_row_unique hsep hiact hjact hai haj
      subst j
      omega
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨hjS,hjs⟩,haj⟩

def inside (F : Finset ℕ) (x : ℕ → ℕ) (A : Finset ℕ) : Finset ℕ :=
  F.filter (fun i => span x i ⊆ A)

/-- Restricting a family of intervals to a region which cuts none of them. -/
theorem restricted_union (F : Finset ℕ) (x : ℕ → ℕ) (A : Finset ℕ)
    (hsplit : ∀ i ∈ F, span x i ⊆ A ∨ Disjoint (span x i) A) :
    (inside F x A).biUnion (span x) = (F.biUnion (span x)) ∩ A := by
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hiF,hiA⟩ := Finset.mem_filter.mp (show i ∈ F.filter (fun k => span x k ⊆ A) from hi)
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,hiF,hai⟩,hiA hai⟩
  · intro ha
    obtain ⟨haF,haA⟩ := Finset.mem_inter.mp ha
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp haF
    rcases hsplit i hi with hs | hd
    · exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hs⟩,hai⟩
    · exact False.elim (Finset.disjoint_left.mp hd hai haA)

theorem row_subfamily_card {S F : Finset ℕ} {x y : ℕ → ℕ} {b : ℕ}
    (hsep : separated S x y) (hsub : F ⊆ active S y b) :
    (F.biUnion (span x)).card = ∑ i ∈ F, i := by
  have hd : (↑F : Set ℕ).PairwiseDisjoint (span x) := by
    intro i hi j hj hij
    exact row_disjoint hsep
      (show i ∈ (↑(active S y b) : Set ℕ) from hsub (show i ∈ F from hi))
      (show j ∈ (↑(active S y b) : Set ℕ) from hsub (show j ∈ F from hj)) hij
  rw [Finset.card_biUnion hd]
  simp [span]

/-- Local current conservation for any region A which does not split the
horizontal span of any incident square. A maximal connected horizontal
boundary component has precisely this property. That geometric construction
is not included here. -/
theorem local_conservation {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (harea : (∑ i ∈ S, i^2) = W*H)
    {t : ℕ} (ht : 0 < t) (htH : t < H) (A : Finset ℕ)
    (hstart : ∀ i ∈ starts S y t, span x i ⊆ A ∨ Disjoint (span x i) A)
    (hend : ∀ i ∈ ends S y t, span x i ⊆ A ∨ Disjoint (span x i) A) :
    (∑ i ∈ inside (starts S y t) x A, i) =
      ∑ i ∈ inside (ends S y t) x A, i := by
  have hs : inside (starts S y t) x A ⊆ active S y t := by
    intro i hi
    have hm := (Finset.mem_filter.mp (show i ∈ (starts S y t).filter (fun k => span x k ⊆ A) from hi)).1
    obtain ⟨hiS,hit⟩ := Finset.mem_filter.mp (show i ∈ S.filter (fun k => y k = t) from hm)
    have hp := hpos i hiS
    exact Finset.mem_filter.mpr ⟨hiS, by omega⟩
  have he : inside (ends S y t) x A ⊆ active S y (t-1) := by
    intro i hi
    have hm := (Finset.mem_filter.mp (show i ∈ (ends S y t).filter (fun k => span x k ⊆ A) from hi)).1
    obtain ⟨hiS,hit⟩ := Finset.mem_filter.mp (show i ∈ S.filter (fun k => y k+k = t) from hm)
    have hp := hpos i hiS
    exact Finset.mem_filter.mpr ⟨hiS, by omega⟩
  have hu := boundary_columns hpos hfit hsep (exact_cells hfit hsep harea) ht htH
  have hl : (inside (starts S y t) x A).biUnion (span x) =
      (inside (ends S y t) x A).biUnion (span x) := by
    rw [restricted_union _ _ _ hstart, restricted_union _ _ _ hend, hu]
  have hc := congrArg Finset.card hl
  rw [row_subfamily_card hsep hs, row_subfamily_card hsep he] at hc
  exact hc

#print axioms same_row_unique
#print axioms boundary_columns
#print axioms restricted_union
#print axioms row_subfamily_card
#print axioms local_conservation
end Mo332294.Grid

/-! Connected horizontal components of a finite set of unit columns.
No planarity or real-to-integer claim is made here. -/
namespace Mo332294.Grid
open scoped BigOperators

/-- Left endpoint of the consecutive run ending at column a, if a is present. -/
def leftRoot (U : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if n ∈ U then leftRoot U n else n+1

def component (U : Finset ℕ) (a : ℕ) : Finset ℕ :=
  U.filter (fun b => leftRoot U b = leftRoot U a)

theorem leftRoot_le (U : Finset ℕ) (a : ℕ) : leftRoot U a ≤ a := by
  induction a with
  | zero => simp [leftRoot]
  | succ a ih =>
    by_cases h : a ∈ U
    · rw [leftRoot, if_pos h]
      omega
    · rw [leftRoot, if_neg h]

theorem leftRoot_interval (U : Finset ℕ) (a z : ℕ)
    (hl : leftRoot U a ≤ z) (hr : z < a) : z ∈ U := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : a ∈ U
    · rw [leftRoot, if_pos h] at hl
      by_cases he : z = a
      · simpa [he] using h
      · exact ih hl (by omega)
    · rw [leftRoot, if_neg h] at hl
      omega

theorem leftRoot_constant (U : Finset ℕ) (a b : ℕ)
    (hab : a ≤ b) (hmem : ∀ z, a ≤ z → z < b → z ∈ U) :
    leftRoot U b = leftRoot U a := by
  induction b with
  | zero =>
    have he : a = 0 := by omega
    subst a
    rfl
  | succ b ih =>
    by_cases he : a = b+1
    · subst a
      rfl
    · have hle : a ≤ b := by omega
      have hb : b ∈ U := hmem b hle (by omega)
      rw [leftRoot, if_pos hb]
      exact ih hle (fun z hz hzb => hmem z hz (by omega))

theorem span_root_constant (U : Finset ℕ) (x : ℕ → ℕ) (i a b : ℕ)
    (hsub : span x i ⊆ U) (ha : a ∈ span x i) (hb : b ∈ span x i) :
    leftRoot U a = leftRoot U b := by
  have ha' := Finset.mem_Ico.mp (show a ∈ Finset.Ico (x i) (x i+i) from ha)
  have hb' := Finset.mem_Ico.mp (show b ∈ Finset.Ico (x i) (x i+i) from hb)
  rcases ha' with ⟨hal,har⟩
  rcases hb' with ⟨hbl,hbr⟩
  rcases le_total a b with h | h
  · symm
    apply leftRoot_constant U a b h
    intro z hzl hzr
    exact hsub (show z ∈ span x i from Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  · apply leftRoot_constant U b a h
    intro z hzl hzr
    exact hsub (show z ∈ span x i from Finset.mem_Ico.mpr ⟨by omega,by omega⟩)

theorem component_no_split (U : Finset ℕ) (x : ℕ → ℕ) (i a : ℕ)
    (hsub : span x i ⊆ U) :
    span x i ⊆ component U a ∨ Disjoint (span x i) (component U a) := by
  classical
  by_cases h : ∃ b ∈ span x i, b ∈ component U a
  · left
    obtain ⟨b,hb,hbc⟩ := h
    have hb' := (Finset.mem_filter.mp (show b ∈ U.filter
      (fun z => leftRoot U z = leftRoot U a) from hbc)).2
    intro z hz
    exact Finset.mem_filter.mpr ⟨hsub hz,(span_root_constant U x i z b hsub hz hb).trans hb'⟩
  · right
    apply Finset.disjoint_left.mpr
    intro z hz hza
    exact h ⟨z,hz,hza⟩

/-- The component contains its anchor when that anchor is present. -/
theorem component_self (U : Finset ℕ) {a : ℕ} (ha : a ∈ U) :
    a ∈ component U a := by
  exact Finset.mem_filter.mpr ⟨ha,rfl⟩

/-- Two points in a component contain every intervening column in that component. -/
theorem component_interval (U : Finset ℕ) (a b c z : ℕ)
    (hb : b ∈ component U a) (hc : c ∈ component U a)
    (hbz : b ≤ z) (hzc : z ≤ c) : z ∈ component U a := by
  obtain ⟨hbU,hbr⟩ := Finset.mem_filter.mp (show b ∈ U.filter
    (fun q => leftRoot U q = leftRoot U a) from hb)
  obtain ⟨hcU,hcr⟩ := Finset.mem_filter.mp (show c ∈ U.filter
    (fun q => leftRoot U q = leftRoot U a) from hc)
  have hroot : leftRoot U c ≤ b := by
    rw [hcr,← hbr]
    exact leftRoot_le U b
  have hzU : z ∈ U := by
    by_cases he : z = c
    · simpa [he] using hcU
    · exact leftRoot_interval U c z (by omega) (by omega)
  have hzroot : leftRoot U z = leftRoot U b := by
    apply leftRoot_constant U b z hbz
    intro q hq hqz
    exact leftRoot_interval U c q (by omega) (by omega)
  exact Finset.mem_filter.mpr ⟨hzU,hzroot.trans hbr⟩

/-- The blocks are maximal: adjacent present columns belong to the same block. -/
theorem component_adjacent (U : Finset ℕ) (a b : ℕ)
    (hb : b ∈ component U a) (hc : b+1 ∈ U) : b+1 ∈ component U a := by
  obtain ⟨hbU,hbr⟩ := Finset.mem_filter.mp (show b ∈ U.filter
    (fun q => leftRoot U q = leftRoot U a) from hb)
  apply Finset.mem_filter.mpr
  refine ⟨hc,?_⟩
  rw [leftRoot,if_pos hbU]
  exact hbr

/-- Unconditional local conservation on the explicitly constructed components. -/
theorem component_conservation {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (harea : (∑ i ∈ S, i^2) = W*H)
    {t : ℕ} (ht : 0 < t) (htH : t < H) (a : ℕ) :
    let A := component ((starts S y t).biUnion (span x)) a
    (∑ i ∈ inside (starts S y t) x A, i) =
      ∑ i ∈ inside (ends S y t) x A, i := by
  dsimp only
  have hu := boundary_columns hpos hfit hsep (exact_cells hfit hsep harea) ht htH
  apply local_conservation hpos hfit hsep harea ht htH
  · intro i hi
    apply component_no_split
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨i,hi,hz⟩
  · intro i hi
    apply component_no_split
    intro z hz
    rw [hu]
    exact Finset.mem_biUnion.mpr ⟨i,hi,hz⟩

#print axioms leftRoot_le
#print axioms leftRoot_interval
#print axioms leftRoot_constant
#print axioms span_root_constant
#print axioms component_no_split
#print axioms component_self
#print axioms component_interval
#print axioms component_adjacent
#print axioms component_conservation
end Mo332294.Grid

/-! Concrete endpoints of the horizontal electrical network on an integer
certificate. Vertices are pairs (height, left endpoint of boundary run).
The finite vertex set can be taken to be the image of the edge endpoints.
No claim about planarity or real-to-integer discretization is made. -/
namespace Mo332294.Grid
open scoped BigOperators

def levelColumns (S : Finset ℕ) (x y : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  ((starts S y t).biUnion (span x)) ∪ ((ends S y t).biUnion (span x))

def lowerVertex (S : Finset ℕ) (x y : ℕ → ℕ) (i : ℕ) : ℕ × ℕ :=
  (y i, leftRoot (levelColumns S x y (y i)) (x i))

def upperVertex (S : Finset ℕ) (x y : ℕ → ℕ) (i : ℕ) : ℕ × ℕ :=
  (y i+i, leftRoot (levelColumns S x y (y i+i)) (x i))

theorem span_subset_component_iff (U : Finset ℕ) (x : ℕ → ℕ) (i a : ℕ)
    (hp : 0 < i) (hs : span x i ⊆ U) :
    span x i ⊆ component U a ↔ leftRoot U (x i) = leftRoot U a := by
  have hx : x i ∈ span x i := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  constructor
  · intro h
    exact (Finset.mem_filter.mp (show x i ∈ U.filter
      (fun z => leftRoot U z = leftRoot U a) from h hx)).2
  · intro h z hz
    exact Finset.mem_filter.mpr ⟨hs hz,
      (span_root_constant U x i z (x i) hs hz hx).trans h⟩

theorem lower_edges (S : Finset ℕ) (x y : ℕ → ℕ) (t a : ℕ)
    (hpos : ∀ i ∈ S, 0 < i) :
    S.filter (fun i => lowerVertex S x y i = (t,leftRoot (levelColumns S x y t) a)) =
      inside (starts S y t) x (component (levelColumns S x y t) a) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hiS,he⟩ := Finset.mem_filter.mp hi
    have ht : y i = t := congrArg Prod.fst he
    have hr : leftRoot (levelColumns S x y t) (x i) =
        leftRoot (levelColumns S x y t) a := by
      have h := congrArg Prod.snd he
      simpa only [lowerVertex, ht] using h
    have hs : i ∈ starts S y t := Finset.mem_filter.mpr ⟨hiS,ht⟩
    have hsub : span x i ⊆ levelColumns S x y t := by
      intro z hz
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨i,hs,hz⟩))
    exact Finset.mem_filter.mpr ⟨hs,
      (span_subset_component_iff _ _ _ _ (hpos i hiS) hsub).mpr hr⟩
  · intro hi
    obtain ⟨hs,hsubc⟩ := Finset.mem_filter.mp (show i ∈ (starts S y t).filter
      (fun j => span x j ⊆ component (levelColumns S x y t) a) from hi)
    obtain ⟨hiS,ht⟩ := Finset.mem_filter.mp (show i ∈ S.filter (fun j => y j = t) from hs)
    have hsub : span x i ⊆ levelColumns S x y t := by
      intro z hz
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨i,hs,hz⟩))
    have hr := (span_subset_component_iff _ _ _ _ (hpos i hiS) hsub).mp hsubc
    exact Finset.mem_filter.mpr ⟨hiS, by simp only [lowerVertex,ht,hr]⟩

theorem upper_edges (S : Finset ℕ) (x y : ℕ → ℕ) (t a : ℕ)
    (hpos : ∀ i ∈ S, 0 < i) :
    S.filter (fun i => upperVertex S x y i = (t,leftRoot (levelColumns S x y t) a)) =
      inside (ends S y t) x (component (levelColumns S x y t) a) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hiS,he⟩ := Finset.mem_filter.mp hi
    have ht : y i+i = t := congrArg Prod.fst he
    have hr : leftRoot (levelColumns S x y t) (x i) =
        leftRoot (levelColumns S x y t) a := by
      have h := congrArg Prod.snd he
      simpa only [upperVertex, ht] using h
    have hs : i ∈ ends S y t := Finset.mem_filter.mpr ⟨hiS,ht⟩
    have hsub : span x i ⊆ levelColumns S x y t := by
      intro z hz
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i,hs,hz⟩))
    exact Finset.mem_filter.mpr ⟨hs,
      (span_subset_component_iff _ _ _ _ (hpos i hiS) hsub).mpr hr⟩
  · intro hi
    obtain ⟨hs,hsubc⟩ := Finset.mem_filter.mp (show i ∈ (ends S y t).filter
      (fun j => span x j ⊆ component (levelColumns S x y t) a) from hi)
    obtain ⟨hiS,ht⟩ := Finset.mem_filter.mp (show i ∈ S.filter (fun j => y j+j = t) from hs)
    have hsub : span x i ⊆ levelColumns S x y t := by
      intro z hz
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i,hs,hz⟩))
    have hr := (span_subset_component_iff _ _ _ _ (hpos i hiS) hsub).mp hsubc
    exact Finset.mem_filter.mpr ⟨hiS, by simp only [upperVertex,ht,hr]⟩

/-- The actual endpoint maps obey Kirchhoff conservation at internal vertices. -/
theorem endpoint_conservation {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (harea : (∑ i ∈ S, i^2) = W*H)
    {t : ℕ} (ht : 0 < t) (htH : t < H) (a : ℕ) :
    (∑ i ∈ S.filter (fun i => lowerVertex S x y i =
      (t,leftRoot (levelColumns S x y t) a)), i) =
    ∑ i ∈ S.filter (fun i => upperVertex S x y i =
      (t,leftRoot (levelColumns S x y t) a)), i := by
  rw [lower_edges S x y t a hpos, upper_edges S x y t a hpos]
  have he := boundary_columns hpos hfit hsep (exact_cells hfit hsep harea) ht htH
  have hu : levelColumns S x y t = (starts S y t).biUnion (span x) := by
    unfold levelColumns
    rw [← he, Finset.union_self]
  rw [hu]
  exact component_conservation hpos hfit hsep harea ht htH a

/-- The voltage drop is exactly the square side, so unit conductance suffices. -/
theorem endpoint_drop (S : Finset ℕ) (x y : ℕ → ℕ) (i : ℕ) :
    ((upperVertex S x y i).1 : ℚ) - ((lowerVertex S x y i).1 : ℚ) = (i : ℚ) := by
  simp [upperVertex,lowerVertex]

/-- Positive squares have no loop. -/
theorem endpoint_no_loop (S : Finset ℕ) (x y : ℕ → ℕ) (i : ℕ) (hp : 0 < i) :
    lowerVertex S x y i ≠ upperVertex S x y i := by
  intro h
  have he := congrArg Prod.fst h
  change y i = y i+i at he
  omega

/-- Distinct side lengths cannot define the same ordered pair of endpoints. -/
theorem endpoint_no_parallel (S : Finset ℕ) (x y : ℕ → ℕ) (i j : ℕ)
    (hl : lowerVertex S x y i = lowerVertex S x y j)
    (hh : upperVertex S x y i = upperVertex S x y j) : i = j := by
  have h1 := congrArg Prod.fst hl
  have h2 := congrArg Prod.fst hh
  change y i = y j at h1
  change y i+i = y j+j at h2
  omega

#print axioms span_subset_component_iff
#print axioms lower_edges
#print axioms upper_edges
#print axioms endpoint_conservation
#print axioms endpoint_drop
#print axioms endpoint_no_loop
#print axioms endpoint_no_parallel
end Mo332294.Grid

/-! Poles and directed connectivity of the concrete integer tiling network.
The reachability relation is the reflexive transitive closure of physical edges.
No embedding or planarity theorem is asserted. -/
namespace Mo332294.Grid
open scoped BigOperators

theorem bottom_active {S : Finset ℕ} {y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i) : starts S y 0 = active S y 0 := by
  ext i
  constructor
  · intro hi
    obtain ⟨hiS,hy⟩ := Finset.mem_filter.mp (show i ∈ S.filter (fun j => y j = 0) from hi)
    have hp := hpos i hiS
    exact Finset.mem_filter.mpr ⟨hiS,by omega⟩
  · intro hi
    obtain ⟨hiS,hl,hr⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiS,by omega⟩

theorem top_active {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H) (hH : 0 < H) :
    ends S y H = active S y (H-1) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hiS,hy⟩ := Finset.mem_filter.mp (show i ∈ S.filter (fun j => y j+j = H) from hi)
    have hp := hpos i hiS
    exact Finset.mem_filter.mpr ⟨hiS,by omega⟩
  · intro hi
    obtain ⟨hiS,hl,hr⟩ := Finset.mem_filter.mp hi
    have hf := (hfit i hiS).2
    exact Finset.mem_filter.mpr ⟨hiS,by omega⟩

theorem bottom_columns {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hcover : S.biUnion (cells x y) = board W H) (hH : 0 < H) :
    levelColumns S x y 0 = Finset.range W := by
  have he : ends S y 0 = ∅ := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiS,hy⟩ := Finset.mem_filter.mp (show i ∈ S.filter (fun j => y j+j = 0) from hi)
      have hp := hpos i hiS
      omega
    · intro hi
      simp at hi
  unfold levelColumns
  rw [bottom_active hpos, row_partition hfit hcover hH, he]
  simp

theorem top_columns {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hcover : S.biUnion (cells x y) = board W H) (hH : 0 < H) :
    levelColumns S x y H = Finset.range W := by
  have hs : starts S y H = ∅ := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiS,hy⟩ := Finset.mem_filter.mp (show i ∈ S.filter (fun j => y j = H) from hi)
      have hp := hpos i hiS
      have hf := (hfit i hiS).2
      omega
    · intro hi
      simp at hi
  have hprev : H-1 < H := by omega
  unfold levelColumns
  rw [top_active hpos hfit hH, row_partition hfit hcover hprev, hs]
  simp

theorem range_root_zero (W a : ℕ) (ha : a < W) :
    leftRoot (Finset.range W) a = 0 := by
  have h := leftRoot_constant (Finset.range W) 0 a (Nat.zero_le _) (fun z _ hz =>
    Finset.mem_range.mpr (by omega))
  simpa only [leftRoot] using h

theorem lower_pole {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hcover : S.biUnion (cells x y) = board W H) {i : ℕ} (hi : i ∈ S)
    (hy : y i = 0) : lowerVertex S x y i = (0,0) := by
  have hp := hpos i hi
  obtain ⟨hf,hh⟩ := hfit i hi
  have hH : 0 < H := by omega
  have hx : x i < W := by omega
  unfold lowerVertex
  rw [hy, bottom_columns hpos hfit hcover hH, range_root_zero W (x i) hx]

theorem upper_pole {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hcover : S.biUnion (cells x y) = board W H) {i : ℕ} (hi : i ∈ S)
    (hy : y i+i = H) : upperVertex S x y i = (H,0) := by
  have hp := hpos i hi
  obtain ⟨hf,hh⟩ := hfit i hi
  have hH : 0 < H := by omega
  have hx : x i < W := by omega
  unfold upperVertex
  rw [hy, top_columns hpos hfit hcover hH, range_root_zero W (x i) hx]

/-- The two poles carry exactly the width of the rectangle. -/
theorem pole_loads {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (harea : (∑ i ∈ S, i^2) = W*H)
    (hH : 0 < H) :
    (∑ i ∈ S.filter (fun i => lowerVertex S x y i = (0,0)), i) = W ∧
    (∑ i ∈ S.filter (fun i => upperVertex S x y i = (H,0)), i) = W := by
  have hc := exact_cells hfit hsep harea
  have hl : S.filter (fun i => lowerVertex S x y i = (0,0)) = starts S y 0 := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiS,he⟩ := Finset.mem_filter.mp hi
      have hy : y i = 0 := congrArg Prod.fst he
      exact Finset.mem_filter.mpr ⟨hiS,hy⟩
    · intro hi
      obtain ⟨hiS,hy⟩ := Finset.mem_filter.mp (show i ∈ S.filter (fun j => y j = 0) from hi)
      exact Finset.mem_filter.mpr ⟨hiS,lower_pole hpos hfit hc hiS hy⟩
  have hu : S.filter (fun i => upperVertex S x y i = (H,0)) = ends S y H := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiS,he⟩ := Finset.mem_filter.mp hi
      have hy : y i+i = H := congrArg Prod.fst he
      exact Finset.mem_filter.mpr ⟨hiS,hy⟩
    · intro hi
      obtain ⟨hiS,hy⟩ := Finset.mem_filter.mp (show i ∈ S.filter (fun j => y j+j = H) from hi)
      exact Finset.mem_filter.mpr ⟨hiS,upper_pole hpos hfit hc hiS hy⟩
  rw [hl,hu,bottom_active hpos,top_active hpos hfit hH]
  exact ⟨row_load hfit hsep harea hH,row_load hfit hsep harea (show H-1 < H by omega)⟩

/-- Every non-bottom lower endpoint has an incoming physical edge. -/
theorem incoming_edge {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (hcover : S.biUnion (cells x y) = board W H)
    {i : ℕ} (hi : i ∈ S) (hy : 0 < y i) :
    ∃ j ∈ S, upperVertex S x y j = lowerVertex S x y i := by
  have hp := hpos i hi
  have hH : y i < H := by have hf := (hfit i hi).2; omega
  have hx : x i ∈ span x i := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hu : x i ∈ (starts S y (y i)).biUnion (span x) :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩,hx⟩
  rw [boundary_columns hpos hfit hsep hcover hy hH] at hu
  obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hjS,hjt⟩ := Finset.mem_filter.mp (show j ∈ S.filter (fun k => y k+k = y i) from hj)
  have hjp := hpos j hjS
  have hjx : x j ∈ span x j := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hs : span x j ⊆ levelColumns S x y (y i) := by
    intro z hz
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j,hj,hz⟩))
  have hr := span_root_constant _ x j (x j) (x i) hs hjx hxj
  exact ⟨j,hjS,by simp only [upperVertex,lowerVertex,hjt,hr]⟩

/-- Every non-top upper endpoint has an outgoing physical edge. -/
theorem outgoing_edge {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (hcover : S.biUnion (cells x y) = board W H)
    {i : ℕ} (hi : i ∈ S) (hy : y i+i < H) :
    ∃ j ∈ S, lowerVertex S x y j = upperVertex S x y i := by
  have hp := hpos i hi
  have ht : 0 < y i+i := by omega
  have hx : x i ∈ span x i := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hu : x i ∈ (ends S y (y i+i)).biUnion (span x) :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩,hx⟩
  rw [← boundary_columns hpos hfit hsep hcover ht hy] at hu
  obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨hjS,hjt⟩ := Finset.mem_filter.mp (show j ∈ S.filter (fun k => y k = y i+i) from hj)
  have hjp := hpos j hjS
  have hjx : x j ∈ span x j := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hs : span x j ⊆ levelColumns S x y (y i+i) := by
    intro z hz
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨j,hj,hz⟩))
  have hr := span_root_constant _ x j (x j) (x i) hs hjx hxj
  exact ⟨j,hjS,by simp only [upperVertex,lowerVertex,hjt,hr]⟩

inductive DirectedReach (S : Finset ℕ) (x y : ℕ → ℕ) :
    (ℕ × ℕ) → (ℕ × ℕ) → Prop where
  | refl (v : ℕ × ℕ) : DirectedReach S x y v v
  | edge (i : ℕ) (hi : i ∈ S) : DirectedReach S x y (lowerVertex S x y i) (upperVertex S x y i)
  | trans {u v w : ℕ × ℕ} : DirectedReach S x y u v → DirectedReach S x y v w → DirectedReach S x y u w

theorem reachable_from_bottom {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (hcover : S.biUnion (cells x y) = board W H)
    {i : ℕ} (hi : i ∈ S) : DirectedReach S x y (0,0) (lowerVertex S x y i) := by
  have aux : ∀ n : ℕ, ∀ j ∈ S, y j ≤ n → DirectedReach S x y (0,0) (lowerVertex S x y j) := by
    intro n
    induction n with
    | zero =>
      intro j hj hn
      rw [lower_pole hpos hfit hcover hj (by omega)]
      exact DirectedReach.refl _
    | succ n ih =>
      intro j hj hn
      by_cases hz : y j = 0
      · rw [lower_pole hpos hfit hcover hj hz]
        exact DirectedReach.refl _
      · obtain ⟨k,hk,he⟩ := incoming_edge hpos hfit hsep hcover hj (by omega)
        have ht : y k+k = y j := congrArg Prod.fst he
        have hp := hpos k hk
        rw [← he]
        exact DirectedReach.trans (ih k hk (by omega)) (DirectedReach.edge k hk)
  exact aux (y i) i hi le_rfl

theorem reachable_to_top {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (hcover : S.biUnion (cells x y) = board W H)
    {i : ℕ} (hi : i ∈ S) : DirectedReach S x y (upperVertex S x y i) (H,0) := by
  have aux : ∀ n : ℕ, ∀ j ∈ S, H-(y j+j) ≤ n → DirectedReach S x y (upperVertex S x y j) (H,0) := by
    intro n
    induction n with
    | zero =>
      intro j hj hn
      have hf := (hfit j hj).2
      rw [upper_pole hpos hfit hcover hj (by omega)]
      exact DirectedReach.refl _
    | succ n ih =>
      intro j hj hn
      have hf := (hfit j hj).2
      by_cases hz : y j+j = H
      · rw [upper_pole hpos hfit hcover hj hz]
        exact DirectedReach.refl _
      · obtain ⟨k,hk,he⟩ := outgoing_edge hpos hfit hsep hcover hj (by omega)
        have ht : y k = y j+j := congrArg Prod.fst he
        have hp := hpos k hk
        have hf' := (hfit k hk).2
        rw [← he]
        exact DirectedReach.trans (DirectedReach.edge k hk) (ih k hk (by omega))
  exact aux (H-(y i+i)) i hi le_rfl

/-- Every physical edge is on a directed bottom-to-top walk. -/
theorem edge_on_pole_walk {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (harea : (∑ i ∈ S, i^2) = W*H)
    {i : ℕ} (hi : i ∈ S) :
    DirectedReach S x y (0,0) (lowerVertex S x y i) ∧
      DirectedReach S x y (lowerVertex S x y i) (upperVertex S x y i) ∧
      DirectedReach S x y (upperVertex S x y i) (H,0) := by
  have hc := exact_cells hfit hsep harea
  exact ⟨reachable_from_bottom hpos hfit hsep hc hi,DirectedReach.edge i hi,
    reachable_to_top hpos hfit hsep hc hi⟩

#print axioms bottom_active
#print axioms top_active
#print axioms bottom_columns
#print axioms top_columns
#print axioms range_root_zero
#print axioms lower_pole
#print axioms upper_pole
#print axioms pole_loads
#print axioms incoming_edge
#print axioms outgoing_edge
#print axioms reachable_from_bottom
#print axioms reachable_to_top
#print axioms edge_on_pole_walk
end Mo332294.Grid

namespace Mo332294.Grid
open scoped BigOperators

/-- The finite vertex set consists exactly of physical edge endpoints. -/
def networkVertices (S : Finset ℕ) (x y : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  S.image (lowerVertex S x y) ∪ S.image (upperVertex S x y)

theorem network_vertex_bounds {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    {v : ℕ × ℕ} (hv : v ∈ networkVertices S x y) : v.1 ≤ H := by
  rcases Finset.mem_union.mp hv with hl | hu
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hl
    rw [← he]
    change y i ≤ H
    have hf := (hfit i hi).2
    omega
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hu
    rw [← he]
    exact (hfit i hi).2

theorem network_kirchhoff {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (harea : (∑ i ∈ S, i^2) = W*H)
    {v : ℕ × ℕ} (hv : v ∈ networkVertices S x y)
    (h0 : 0 < v.1) (hH : v.1 < H) :
    (∑ i ∈ S.filter (fun i => lowerVertex S x y i = v), i) =
    ∑ i ∈ S.filter (fun i => upperVertex S x y i = v), i := by
  rcases Finset.mem_union.mp hv with hl | hu
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hl
    subst v
    exact endpoint_conservation hpos hfit hsep harea h0 hH (x i)
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hu
    subst v
    exact endpoint_conservation hpos hfit hsep harea h0 hH (x i)

theorem network_boundary_unique {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (harea : (∑ i ∈ S, i^2) = W*H)
    {v : ℕ × ℕ} (hv : v ∈ networkVertices S x y) :
    (v.1 = 0 → v = (0,0)) ∧ (v.1 = H → v = (H,0)) := by
  have hc := exact_cells hfit hsep harea
  constructor
  · intro hz
    rcases Finset.mem_union.mp hv with hl | hu
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hl
      subst v
      exact lower_pole hpos hfit hc hi hz
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hu
      subst v
      change y i+i = 0 at hz
      have hp := hpos i hi
      omega
  · intro hz
    rcases Finset.mem_union.mp hv with hl | hu
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hl
      subst v
      change y i = H at hz
      have hp := hpos i hi
      have hf := (hfit i hi).2
      omega
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hu
      subst v
      exact upper_pole hpos hfit hc hi hz

theorem network_poles_mem {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (harea : (∑ i ∈ S, i^2) = W*H)
    (hW : 0 < W) (hH : 0 < H) :
    (0,0) ∈ networkVertices S x y ∧ (H,0) ∈ networkVertices S x y := by
  have hp := pole_loads hpos hfit hsep harea hH
  constructor
  · by_contra hn
    have he : S.filter (fun i => lowerVertex S x y i = (0,0)) = ∅ := by
      ext i
      constructor
      · intro hi
        obtain ⟨hiS,hiV⟩ := Finset.mem_filter.mp hi
        exact False.elim (hn (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,hiS,hiV⟩))))
      · intro hi
        simp at hi
    have hz := hp.1
    rw [he, Finset.sum_empty] at hz
    omega
  · by_contra hn
    have he : S.filter (fun i => upperVertex S x y i = (H,0)) = ∅ := by
      ext i
      constructor
      · intro hi
        obtain ⟨hiS,hiV⟩ := Finset.mem_filter.mp hi
        exact False.elim (hn (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,hiS,hiV⟩))))
      · intro hi
        simp at hi
    have hz := hp.2
    rw [he, Finset.sum_empty] at hz
    omega

theorem network_vertex_reach {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (harea : (∑ i ∈ S, i^2) = W*H)
    {v : ℕ × ℕ} (hv : v ∈ networkVertices S x y) :
    DirectedReach S x y (0,0) v ∧ DirectedReach S x y v (H,0) := by
  rcases Finset.mem_union.mp hv with hl | hu
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hl
    subst v
    have hr := edge_on_pole_walk hpos hfit hsep harea hi
    exact ⟨hr.1,DirectedReach.trans hr.2.1 hr.2.2⟩
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hu
    subst v
    have hr := edge_on_pole_walk hpos hfit hsep harea hi
    exact ⟨DirectedReach.trans hr.1 hr.2.1,hr.2.2⟩

/-- Integer tiling to a finite unit-conductance network, with explicit vertex
and edge labels, Kirchhoff conservation and pole reachability. Planarity
and the real-to-integer implication are not asserted here. -/
theorem integer_network_summary {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (hW : 0 < W) (hH : 0 < H) (hpos : ∀ i ∈ S, 0 < i)
    (hfit : ∀ i ∈ S, x i+i ≤ W ∧ y i+i ≤ H)
    (hsep : separated S x y) (harea : (∑ i ∈ S, i^2) = W*H) :
    let V := networkVertices S x y
    (0,0) ∈ V ∧ (H,0) ∈ V ∧
    (∀ i ∈ S, lowerVertex S x y i ∈ V ∧ upperVertex S x y i ∈ V ∧
      ((upperVertex S x y i).1 : ℚ) - ((lowerVertex S x y i).1 : ℚ) = (i : ℚ) ∧
      lowerVertex S x y i ≠ upperVertex S x y i) ∧
    (∀ i ∈ S, ∀ j ∈ S, lowerVertex S x y i = lowerVertex S x y j →
      upperVertex S x y i = upperVertex S x y j → i = j) ∧
    (∀ v ∈ V, v.1 ≤ H ∧ (v.1 = 0 → v = (0,0)) ∧ (v.1 = H → v = (H,0)) ∧
      DirectedReach S x y (0,0) v ∧ DirectedReach S x y v (H,0)) ∧
    (∀ v ∈ V, 0 < v.1 → v.1 < H →
      (∑ i ∈ S.filter (fun i => lowerVertex S x y i = v), i) =
      ∑ i ∈ S.filter (fun i => upperVertex S x y i = v), i) ∧
    (∑ i ∈ S.filter (fun i => lowerVertex S x y i = (0,0)), i) = W ∧
    (∑ i ∈ S.filter (fun i => upperVertex S x y i = (H,0)), i) = W := by
  dsimp only
  have hp := network_poles_mem hpos hfit hsep harea hW hH
  have hl := pole_loads hpos hfit hsep harea hH
  refine ⟨hp.1,hp.2,?_,?_,?_,?_,hl.1,hl.2⟩
  · intro i hi
    exact ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,hi,rfl⟩)),
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,hi,rfl⟩)),
      endpoint_drop S x y i,endpoint_no_loop S x y i (hpos i hi)⟩
  · intro i hi j hj he hf
    exact endpoint_no_parallel S x y i j he hf
  · intro v hv
    have hb := network_boundary_unique hpos hfit hsep harea hv
    have hr := network_vertex_reach hpos hfit hsep harea hv
    exact ⟨network_vertex_bounds hfit hv,hb.1,hb.2,hr.1,hr.2⟩
  · intro v hv h0 h1
    exact network_kirchhoff hpos hfit hsep harea hv h0 h1

#print axioms network_vertex_bounds
#print axioms network_kirchhoff
#print axioms network_boundary_unique
#print axioms network_poles_mem
#print axioms network_vertex_reach
#print axioms integer_network_summary
end Mo332294.Grid
