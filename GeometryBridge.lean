import Mathlib

/-! Integer certificates and the real-coordinate predicate of mo-332294.
`RealTiles` reproduces the body of OMA.S_mo_332294.Tiles, independently
of the official repository. No claim about the converse is made. -/
namespace Mo332294.Geometry
open scoped BigOperators

def RealTiles (S : Finset ℕ) : Prop :=
  ∃ (a b : ℝ) (x y : ℕ → ℝ), 0 < a ∧ 0 < b ∧
    (∀ i ∈ S, 0 ≤ x i ∧ x i + (i : ℝ) ≤ a ∧ 0 ≤ y i ∧ y i + (i : ℝ) ≤ b) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (x i + (i : ℝ) ≤ x j ∨ x j + (j : ℝ) ≤ x i ∨
       y i + (i : ℝ) ≤ y j ∨ y j + (j : ℝ) ≤ y i)) ∧
    (∑ i ∈ S, ((i : ℝ) ^ 2)) = a * b

def IntegerCertificate (S : Finset ℕ) (W H : ℕ) (x y : ℕ → ℕ) : Prop :=
  0 < W ∧ 0 < H ∧
  (∀ i ∈ S, 0 < i ∧ x i + i ≤ W ∧ y i + i ≤ H) ∧
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i) ∧
  (∑ i ∈ S, i^2) = W*H

/-- The area, containment, and separation conditions survive the embedding
of natural numbers into the reals. -/
theorem integer_to_real {S : Finset ℕ} {W H : ℕ} {x y : ℕ → ℕ}
    (h : IntegerCertificate S W H x y) : RealTiles S := by
  obtain ⟨hW,hH,hfit,hsep,harea⟩ := h
  refine ⟨(W : ℝ), (H : ℝ), (fun i => (x i : ℝ)), (fun i => (y i : ℝ)),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hW
  · exact_mod_cast hH
  · intro i hi
    obtain ⟨_,hx,hy⟩ := hfit i hi
    change 0 ≤ (x i : ℝ) ∧ (x i : ℝ) + (i : ℝ) ≤ (W : ℝ) ∧
      0 ≤ (y i : ℝ) ∧ (y i : ℝ) + (i : ℝ) ≤ (H : ℝ)
    exact ⟨by positivity, by exact_mod_cast hx, by positivity, by exact_mod_cast hy⟩
  · intro i hi j hj hij
    change (x i : ℝ) + (i : ℝ) ≤ (x j : ℝ) ∨
      (x j : ℝ) + (j : ℝ) ≤ (x i : ℝ) ∨
      (y i : ℝ) + (i : ℝ) ≤ (y j : ℝ) ∨
      (y j : ℝ) + (j : ℝ) ≤ (y i : ℝ)
    rcases hsep i hi j hj hij with h | h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))
  · have hh := congrArg (fun t : ℕ => (t : ℝ)) harea
    push_cast at hh
    exact hh

def oddSizes : Finset ℕ := {1,4,16,28,32,36,40,56,60,72,129,130,131}
def xCoord : ℕ → ℕ
  | 1 => 130 | 4 => 219 | 16 => 203 | 28 => 191 | 32 => 191
  | 36 => 223 | 40 => 219 | 56 => 203 | 60 => 131 | 72 => 131
  | 129 => 130 | 130 => 0 | 131 => 0 | _ => 0

def yCoord : ℕ → ℕ
  | 1 => 131 | 4 => 96 | 16 => 56 | 28 => 72 | 32 => 100
  | 36 => 96 | 40 => 56 | 56 => 0 | 60 => 72 | 72 => 0
  | 129 => 132 | 130 => 131 | 131 => 0 | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem three_odd_integer : IntegerCertificate oddSizes 259 261 xCoord yCoord := by
  unfold IntegerCertificate oddSizes
  decide

/-- Counterexample stated using the real-coordinate tiling predicate. -/
theorem three_odd_real : RealTiles oddSizes := integer_to_real three_odd_integer

set_option maxRecDepth 10000 in
theorem oddSizes_count : oddSizes.card = 13 ∧
    (oddSizes.filter (fun i => i % 2 = 1)).card = 3 := by
  unfold oddSizes
  decide

theorem exists_three_odd_real : ∃ S : Finset ℕ,
    S.card = 13 ∧ (S.filter (fun i => i % 2 = 1)).card = 3 ∧ RealTiles S :=
  ⟨oddSizes, oddSizes_count.1, oddSizes_count.2, three_odd_real⟩

#print axioms integer_to_real
#print axioms three_odd_integer
#print axioms three_odd_real
#print axioms oddSizes_count
#print axioms exists_three_odd_real
end Mo332294.Geometry
