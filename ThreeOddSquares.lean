import Mathlib

/-! M01.7: an explicit perfect squared rectangle with exactly three odd sides.
The integer certificate uses the same containment, separation and area
conditions as the geometric problem, indexed by a finite type. -/
namespace Mo332294

def side : Fin 13 → ℕ := ![1,4,16,28,32,36,40,56,60,72,129,130,131]
def xpos : Fin 13 → ℕ := ![130,219,203,191,191,223,219,203,131,131,130,0,0]
def ypos : Fin 13 → ℕ := ![131,96,56,72,100,96,56,0,72,0,132,131,0]

/-- Finite integer certificate; equal area and pairwise disjoint interiors
with containment give a tiling in the geometric interpretation. -/
def ValidCertificate (W H : ℕ) (s x y : Fin 13 → ℕ) : Prop :=
  0 < W ∧ 0 < H ∧
  (∀ i, 0 < s i ∧ x i + s i ≤ W ∧ y i + s i ≤ H) ∧
  (∀ i j, i ≠ j → s i ≠ s j) ∧
  (∀ i j, i ≠ j → x i + s i ≤ x j ∨ x j + s j ≤ x i ∨
    y i + s i ≤ y j ∨ y j + s j ≤ y i) ∧
  (∑ i, (s i)^2) = W * H

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem three_odd_certificate : ValidCertificate 259 261 side xpos ypos := by
  unfold ValidCertificate
  decide

set_option maxRecDepth 10000 in
theorem three_odd_count : (Finset.univ.filter (fun i : Fin 13 => side i % 2 = 1)).card = 3 := by
  decide

/-- Explicit existential statement, not dependent on a reported Python run. -/
theorem exists_three_odd_certificate :
    ∃ W H : ℕ, ∃ s x y : Fin 13 → ℕ,
      ValidCertificate W H s x y ∧
      (Finset.univ.filter (fun i : Fin 13 => s i % 2 = 1)).card = 3 := by
  exact ⟨259, 261, side, xpos, ypos, three_odd_certificate, three_odd_count⟩

#print axioms three_odd_certificate
#print axioms three_odd_count
#print axioms exists_three_odd_certificate
end Mo332294
