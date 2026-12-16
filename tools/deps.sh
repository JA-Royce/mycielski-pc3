#!/bin/sh
# Only request the imported mathlib modules and their dependencies.
set -eu
cd "$(dirname "$0")/.."
lake exe cache get \
    Mathlib.Algebra.Field.ZMod \
    Mathlib.Algebra.MvPolynomial.CommRing \
    Mathlib.Algebra.MvPolynomial.Degrees \
    Mathlib.Combinatorics.SimpleGraph.Basic \
    Mathlib.Data.ZMod.Basic \
    Mathlib.LinearAlgebra.Dual.Lemmas \
    Mathlib.LinearAlgebra.Finsupp.LinearCombination \
    Mathlib.Tactic.LinearCombination \
    Mathlib.Tactic.Ring
