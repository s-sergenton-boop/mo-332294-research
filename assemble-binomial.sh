#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

{
    echo "import Mathlib"
    for f in GridCoverage.lean \
             DeterminantCore.lean \
             DirichletCore.lean \
             NetworkDeterminant.lean \
             IncidenceMinors.lean \
             CauchyBinetCore.lean \
             BinomialBound.lean
    do
        echo
        sed '/^import /d' "$f"
        echo
    done
} > CombinedBinomial.lean
