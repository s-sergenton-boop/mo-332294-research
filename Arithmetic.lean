import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-! Arithmetic reductions for mo-332294.
The catalogue hypothesis is explicit: this file does not establish that
any particular finite catalogue contains every geometrically possible tile set.
-/
namespace Mo332294

/-- Every size in the prefix is contained in an integral scaling of a catalogue
inventory, with the entire scaled inventory still inside the prefix.
This is weaker than a partition into such inventories. -/
def CoveredByScalings (F : Set (Finset ℕ)) (n : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → p ≤ n →
    ∃ S : Finset ℕ, S ∈ F ∧ ∃ d k : ℕ,
      0 < d ∧ k ∈ S ∧ d * k = p ∧
      ∀ j ∈ S, 0 < j ∧ d * j ≤ n

/-- A non-singleton scaled inventory containing a prime above n/2 has scale 1. -/
theorem large_prime_scale_one {S : Finset ℕ} {d k p n : ℕ}
    (hp : p.Prime) (hlarge : n < 2 * p) (hcard : 2 ≤ S.card)
    (hk : k ∈ S) (hdk : d * k = p)
    (hfit : ∀ j ∈ S, 0 < j ∧ d * j ≤ n) : d = 1 := by
  have hdvd : d ∣ p := ⟨k, hdk.symm⟩
  rcases hp.eq_one_or_self_of_dvd d hdvd with hd | hd
  · exact hd
  · have hsub : S ⊆ ({1} : Finset ℕ) := by
      intro j hj
      obtain ⟨hjpos, hjfit⟩ := hfit j hj
      have hjone : j = 1 := by
        by_contra hne
        have hjtwo : 2 ≤ j := by omega
        have hm := Nat.mul_le_mul_left p hjtwo
        rw [hd] at hjfit
        omega
      simpa only [Finset.mem_singleton] using hjone
    have hc := Finset.card_le_card hsub
    simp at hc
    omega

/-- Bertrand reduction. No geometric or catalogue-completeness assumption
is hidden: the hypotheses specify the covering property and the size bound. -/
theorem prefix_le_twice_bound {F : Set (Finset ℕ)} {n M : ℕ}
    (hn : 2 ≤ n)
    (hcover : CoveredByScalings F n)
    (hcard : ∀ S ∈ F, 2 ≤ S.card)
    (hmax : ∀ S ∈ F, ∀ k ∈ S, k ≤ M) : n ≤ 2 * M := by
  have hhalf : n / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hpgt, hple⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) hhalf
  have hpn : p ≤ n := by omega
  have hlarge : n < 2 * p := by omega
  obtain ⟨S, hS, d, k, hdpos, hk, hdk, hfit⟩ := hcover p hp.pos hpn
  have hd := large_prime_scale_one hp hlarge (hcard S hS) hk hdk hfit
  have hkp : k = p := by simpa [hd] using hdk
  have hpm := hmax S hS k hk
  omega

/-- An absent prime reduces any already established upper bound. -/
theorem prefix_lt_absent_prime {F : Set (Finset ℕ)} {n B p A : ℕ}
    (hp : p.Prime) (hnB : n ≤ B)
    (hcover : CoveredByScalings F n)
    (habs : ∀ S ∈ F, p ∉ S)
    (hone : ∀ S ∈ F, 1 ∈ S → ∃ j ∈ S, A ≤ j)
    (hgap : B < p * A) : n < p := by
  by_contra hnot
  have hpn : p ≤ n := by omega
  obtain ⟨S, hS, d, k, hdpos, hk, hdk, hfit⟩ := hcover p hp.pos hpn
  have hdvd : d ∣ p := ⟨k, hdk.symm⟩
  rcases hp.eq_one_or_self_of_dvd d hdvd with hd | hd
  · have hkp : k = p := by simpa [hd] using hdk
    exact habs S hS (hkp ▸ hk)
  · have hkpos := (hfit k hk).1
    have hkone : k = 1 := by
      by_contra hne
      have hktwo : 2 ≤ k := by omega
      have hm := Nat.mul_le_mul_left p hktwo
      rw [hd] at hdk
      have hpp := hp.pos
      omega
    obtain ⟨j, hj, hAj⟩ := hone S hS (hkone ▸ hk)
    have hm := Nat.mul_le_mul_left p hAj
    have hjfit := (hfit j hj).2
    rw [hd] at hjfit
    omega

/-- A useful specialization, conditional on the catalogue properties M08. -/
theorem order14_prefix_bound {F : Set (Finset ℕ)} {n : ℕ}
    (hn : 2 ≤ n) (hcover : CoveredByScalings F n)
    (hcard : ∀ S ∈ F, 2 ≤ S.card)
    (hmax : ∀ S ∈ F, ∀ k ∈ S, k ≤ 663)
    (habs : ∀ S ∈ F, 541 ∉ S)
    (hone : ∀ S ∈ F, 1 ∈ S → ∃ j ∈ S, 18 ≤ j) : n ≤ 540 := by
  have hb := prefix_le_twice_bound hn hcover hcard hmax
  have hp : Nat.Prime 541 := by norm_num
  have hg : 2 * 663 < 541 * 18 := by decide
  have h := prefix_lt_absent_prime hp hb hcover habs hone hg
  omega

/-- Analogous arithmetic specialization for the order-15 candidate superset. -/
theorem order15_prefix_bound {F : Set (Finset ℕ)} {n : ℕ}
    (hn : 2 ≤ n) (hcover : CoveredByScalings F n)
    (hcard : ∀ S ∈ F, 2 ≤ S.card)
    (hmax : ∀ S ∈ F, ∀ k ∈ S, k ≤ 1166)
    (habs : ∀ S ∈ F, 947 ∉ S)
    (hone : ∀ S ∈ F, 1 ∈ S → ∃ j ∈ S, 18 ≤ j) : n ≤ 946 := by
  have hb := prefix_le_twice_bound hn hcover hcard hmax
  have hp : Nat.Prime 947 := by norm_num
  have hg : 2 * 1166 < 947 * 18 := by decide
  have h := prefix_lt_absent_prime hp hb hcover habs hone hg
  omega

/-- Monotonicity in the lower half of a row of Pascal's triangle. -/
theorem choose_le_within_half (n r s : ℕ) (hrs : r ≤ s)
    (hhalf : s ≤ n / 2) : n.choose r ≤ n.choose s := by
  revert hrs hhalf
  induction s with
  | zero =>
    intro hrs _
    have he : r = 0 := by omega
    simp [he]
  | succ s ih =>
    intro hrs hhalf
    by_cases he : r = s + 1
    · simp [he]
    · have h1 : r ≤ s := by omega
      have h2 : s ≤ n / 2 := by omega
      have h3 : s < n / 2 := by omega
      exact (ih h1 h2).trans (Nat.choose_le_succ_of_lt_half_left h3)

/-- The arithmetic part of M08.7. The graph-theoretic estimate for each
individual primitive inventory is an explicit hypothesis, not a proved
geometric fact in this file. -/
theorem prefix_le_binomial_bound {F : Set (Finset ℕ)} {n K : ℕ}
    (hn : 2 ≤ n) (hcover : CoveredByScalings F n)
    (hcard : ∀ S ∈ F, 2 ≤ S.card)
    (horder : ∀ S ∈ F, S.card ≤ K)
    (hminor : ∀ S ∈ F, ∀ j ∈ S, ∃ r : ℕ,
      r ≤ (S.card - 1) / 2 ∧ j ≤ S.card.choose r) :
    n ≤ 2 * K.choose ((K - 1) / 2) := by
  apply prefix_le_twice_bound hn hcover hcard
  intro S hS j hj
  obtain ⟨r, hr, hjr⟩ := hminor S hS j hj
  have hK := horder S hS
  have hrK : r ≤ (K - 1) / 2 := by omega
  have hhalf : (K - 1) / 2 ≤ K / 2 := by omega
  exact hjr.trans ((Nat.choose_le_choose r hK).trans
    (choose_le_within_half K r ((K - 1) / 2) hrK hhalf))

#print axioms large_prime_scale_one
#print axioms prefix_le_twice_bound
#print axioms prefix_lt_absent_prime
#print axioms order14_prefix_bound
#print axioms order15_prefix_bound
#print axioms choose_le_within_half
#print axioms prefix_le_binomial_bound
end Mo332294
