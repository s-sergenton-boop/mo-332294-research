# mo-332294 — bounded-order exclusions and partial results

Research on Bernardo Recamán Santos's question: can the distinct squares of sides 1,...,n be partitioned into at least two nonsingleton inventories, each tiling a rectangle?

- Original question: https://mathoverflow.net/questions/332294
- Left to Solve: https://lefttosolve.com/p/mo-332294

**Status (2026-12-06): the original existential problem is open in this work.** Both Lean files were successfully checked on 2026-12-06 using the qualified local Lean 4.33.1 / Mathlib environment (identifier 0df444a360ea). All ten declarations passed. The axiom audits report only propext, Classical.choice and Quot.sound. The geometric catalogue exclusions themselves are not fully Lean-certified.

## Mathematical scope

The approach uses classical squared-rectangle electrical networks (unit conductances). For a perfect rectangle with no spanning square, add a polar edge to the network. The augmented plane graph and its dual are simple, with minimum degree 3, 3-edge-connectivity and biconnectivity. Euler duality bounds the number of vertices to floor((k+3)/2) for k tiles, up to rotating the rectangle. Exact rational solutions give candidate inventories. Spanning squares are handled by end attachments below order 19: an interior spanning square would split off two nontrivial perfect rectangles, each of order at least 9. These reductions, and the geometric interpretation, remain mathematical arguments outside the present Lean files.

The order-14 standalone program enumerates the candidates using degree-sorted adjacency matrices, degree-preserving permutation orbits, safe rejection of explicit forbidden minors, and exact rational electrical calculations. It includes a closure under end attachments and an exhaustive exact-cover check. No third-party library is required. The catalogue has 1957 primitive inventories, M=663, and the missing prime 541 gives n<=540. The 523 prefixes from 18 to 540 are all rejected (309 missing sizes, 214 exact covers).

The order-15 extension uses NetworkX for planarity and saved degree-sequence stages, and treats the electrical candidates as a superset, not as individually reconstructed tilings. It has 6738 primitive candidate inventories, M=1166, and the missing prime 947 gives n<=946. The 929 prefixes from 18 to 946 are all rejected (150 missing sizes, 779 exact covers). This has less independent graph-enumeration validation than order 14. The saved-stage verifier checks metadata, arithmetic properties, closure, scaled candidates and exact cover, but **does not independently certify graph enumeration completeness**.

These are computer-assisted bounded-order exclusions conditional on the mathematical reduction and correctness of the enumerations. In particular, they are not Lean-certified proofs of the geometric order-14 or order-15 exclusion, nor a solution of mo-332294. No claim of scientific novelty has been established.

## Verified Lean sources

- `Arithmetic.lean`: arithmetic of scaled inventories, large primes, Bertrand's postulate, the absent-prime bound, the specializations 540 and 946, and the binomial upper bound under an explicit per-inventory graph-theoretic hypothesis. The definition `CoveredByScalings` is weaker than an exact partition. The graph-to-inventory reduction and catalogue completeness are not assumed as axioms: they are explicit theorem hypotheses and are not proved here.
- `ThreeOddSquares.lean`: integer containment, separation, distinctness, area and parity certificate for a 259 x 261 perfect squared rectangle with exactly three odd sides. The witness was independently checked with exact Python arithmetic. It is an indexed integer certificate, not an implementation of the official OMA statement.

The source candidates contain no `sorry`, `admit`, `axiom` declarations or `native_decide`. Compilation and axiom audits succeeded; see verification/. `#print axioms` statements are included.

## Reproduction

Run in the corresponding directories (without Python's `-O` flag, which disables assertions).

```
cd python/order14
python3 -S mo-332294_M08_standalone.py
```

This regenerates the JSON result. `replay.log` is a fresh run for this package.

```
cd python/order15
python3 -S verify_saved_catalogue.py
```

This is a fresh check of the saved catalogue and all 779 surviving prefixes, with no practical time or node limit. See `verify_saved_catalogue.log`. To regenerate the graph stages rather than reuse saved files, use a separate working copy, with NetworkX available, and remove the saved stage JSON files only in that copy before running:

```
python3 mo-332294_M09_stages.py 15 8 all
python3 mo-332294_M09_stages.py 15 9 all
python3 -S verify_saved_catalogue.py
```

The original stage and cover scripts are preserved. Their practical budgets can yield incomplete runs; compare the results with the summaries and require every stage to finish. No installation or modification of the qualified Lean environment is necessary for the standard-library Python replays.

`SHA256SUMS` records the contents of this repository at initial publication. No official Left to Solve proof, token, lease, or private credentials are included.

## References and attribution

- Brooks, Smith, Stone, Tutte, *The dissection of rectangles into squares*, Duke Mathematical Journal 7 (1940), 312–340.
- Sadeghi-Bigham et al., *Tiling Rectangles and the Plane Using Squares of Integral Sides*, Mathematics 12 (2024), 1027, https://doi.org/10.3390/math12071027. The explicit three-odd-square certificate concerns the paper's Lemma 6, as discussed in Left to Solve note #1603487; the source statement and hypotheses should be checked when describing the correction publicly.
- Brinkmann and McKay, *Fast generation of planar graphs*, MATCH 58 (2007), 323–357.
- OEIS A219766, https://oeis.org/A219766 (comparison with historical simple perfect squared-rectangle counts; comparison does not alone establish completeness).


## Left to Solve contributions

- Note #1603487: three-odd-square counterexample.
- Note #1617153: bounded-order exclusion through order 14.

The original existential problem remains open.

## Second formalization campaign (2026-12-06)

Three additional Lean files were successfully checked:

- ElectricalCore.lean: eight declarations, including energy,
  uniqueness of potential drops and coordinate-level conservation.
- CutCore.lean: six declarations concerning cut identities
  and small-cut exclusions.
- GeometryBridge.lean: five declarations, including the
  integer-to-real tiling implication and the existence of
  a real-coordinate tiling with exactly three odd square sizes.

All 29 audited theorem declarations in the repository
have now passed local Lean verification.
Only standard Lean axioms were reported.

The full geometric reduction to planar electrical networks
and the completeness of the computational catalogue remain
to be formally established.

Left to Solve note #1619494 reports the first verified
theorems and the computational exclusion through order 15.

## Third formalization campaign (2026-12-06)

GridCoverage.lean contains 47 verified theorem declarations.

The main theorem, integer_network_summary, constructs a finite
unit-conductance electrical network from an integer squared
rectangle certificate, with explicit maximal horizontal segments,
edge endpoints, potential drops, Kirchhoff conservation,
pole uniqueness, pole currents and directed pole reachability.

All 76 audited theorem declarations in the repository
have passed local Lean verification with standard axioms only.

Real-to-integer discretization, planarity, the determinant bound
and full certification of the computational catalogue remain
separate formalization objectives.

## Fourth formalization campaign (2026-12-06)

117 audited theorem declarations have now passed Lean verification.

The main additions are:

- Real-to-integer discretization by flooring all coordinates.
- Direct construction of electrical networks from real tilings.
- The augmented three-edge cut bound under the stated
  no-spanning-square assumption.
- Construction and nonsingularity of the Dirichlet Laplacian.
- Determinant divisibility for primitive squared rectangles.

The theorem real_primitive_bound establishes that a primitive
real-coordinate squared rectangle admits an integer realization
whose height H divides the absolute determinant of its explicitly
constructed Dirichlet Laplacian. Every square size is bounded
by that determinant.

No planarity, nonsingularity or matrix-equation premise is
required in the final geometric determinant bound.

The 88 declarations in the four network-related files were
checked together in an assembled Lean source. The remaining
29 declarations were checked in earlier campaigns.

To reproduce the combined verification, run
bash assemble-network.sh and check CombinedNetwork.lean
using the documented Lean/Mathlib environment.

The rectangular Cauchy-Binet formula, the geometric segment
count, planarity and complete catalogue certification remain
outstanding. The original existential problem remains open.

## Fifth formalization campaign (2026-12-06)

136 audited theorem declarations have now passed Lean
verification with standard axioms only.

The main additions are:

- Total unimodularity of reduced incidence matrices.
- The rectangular Cauchy-Binet formula over commutative rings.
- The geometric binomial determinant bound.
- The unconditional central-binomial prefix bound.

Main theorem:
Mo332294.BinomialBound.prefix_central_binomial_bound

Let n >= 2. If a finite family of inventories has union
{1,...,n}, every inventory tiles a rectangle and contains
between 2 and K distinct square sizes, then

    n <= 2 * choose(K, floor(K/2)).

Pairwise disjointness of inventories is not required.

For a primitive squared rectangle with k tiles and r
interior electrical vertices, its Dirichlet Laplacian L
satisfies

    0 < det(L),
    H divides det(L),
    H <= det(L) <= choose(k,r).

These results are independent of planarity, computational
catalogues and Python enumeration.

The 107 declarations in the seven assembled source files
were checked together. The remaining 29 declarations
were verified in earlier campaigns.

Reproduction:
    bash assemble-binomial.sh

Then check CombinedBinomial.lean in the documented
Lean 4.33.1 / Mathlib environment.

The sharper even-order bound, geometric segment count,
planarity and full catalogue certification remain open
formalization objectives.

The original existential problem mo-332294 remains open.
