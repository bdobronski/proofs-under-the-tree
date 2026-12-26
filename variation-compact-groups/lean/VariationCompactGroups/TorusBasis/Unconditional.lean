import VariationCompactGroups.TorusBasis.CharacterBasis
import VariationCompactGroups.TorusBasis.Burkholder
import VariationCompactGroups.TorusBasis.Riesz

/-!
# Theorems 1.1 and 1.2 without assumptions from the literature

This file only combines three earlier files. Proved here:

* `TorusBasis.theorem_1_2_unconditional : TorusBasis.Theorem_1_2` (`thm:sets`): there are constants
  `C_p`, depending only on `p`, such that for all `n, N ≥ 1` there is a finite set `A` with
  `[-N,N]^n ∩ ℤ^n ⊂ A ⊂ ℤ^n` and `‖T_A‖_{L^p(𝕋^n) → L^p(𝕋^n)} ≤ C_p` for every `1 < p < ∞`;
* `TorusBasis.theorem_1_1_unconditional : TorusBasis.Theorem_1_1` (`thm:basis`): there is one
  enumeration of all characters of `𝕋^∞` which is a Schauder basis of `L^p(𝕋^∞)` for every
  `1 < p < ∞`;
* `TorusBasis.theorem_1_1_explicit`: the same as above, with the content of `Theorem_1_1` written
  out.

The definitions (`Theorem_1_1`, `Theorem_1_2`, `IsSchauderBasis`, `charInfLp`, `haarInf`, `T`, ...)
are in `TorusBasis/CharacterBasis.lean` and are not repeated here.

## No assumptions from the literature remain

In `TorusBasis/CharacterBasis.lean` the theorems `TorusBasis.theorem_1_1` and
`TorusBasis.theorem_1_2` are conditional: they have the explicit hypotheses
`TorusBasis.RieszTheorem` and `TorusBasis.BurkholderTheorem`. Both hypotheses are proved in separate
files, so they disappear here. The three facts cited in the paper have Lean proofs in the following
places:

* M. Riesz's theorem: `TorusBasis.rieszTheorem` in `TorusBasis/Riesz.lean`;
* Burkholder's inequality (constant signs): `TorusBasis.burkholderTheorem` in
  `TorusBasis/Burkholder.lean`;
* the Kahane–Khintchine inequality: `TorusBasis.khintchineTheorem` in
  `TorusBasis/CharacterBasis.lean` (already used inside `theorem_1_1` and `theorem_1_2`).

No `axiom`, `native_decide` or `sorry`; `#print axioms` for the three theorems is at the end of the
file.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace TorusBasis

/-- **Theorem 1.2** (`thm:sets`), without assumptions from the literature. -/
theorem theorem_1_2_unconditional : Theorem_1_2 := theorem_1_2 rieszTheorem burkholderTheorem

/-- **Theorem 1.1** (`thm:basis`), without assumptions from the literature. -/
theorem theorem_1_1_unconditional : Theorem_1_1 := theorem_1_1 rieszTheorem burkholderTheorem

/-- **Theorem 1.1** with its content written out: there is a bijection `e` from `ℕ` onto the dual
group `ℤ^(∞)` of the torus `𝕋^∞` (integer sequences with finite support) such that for every
`1 < p < ∞` the sequence of characters `χ_{e 0}, χ_{e 1}, …` is a Schauder basis of `L^p(𝕋^∞)`.
(`e` is chosen before `p`.) -/
theorem theorem_1_1_explicit :
    ∃ e : ℕ ≃ (ℕ →₀ ℤ), ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
      IsSchauderBasis fun l => charInfLp p (e l) :=
  theorem_1_1_unconditional

end TorusBasis

#print axioms TorusBasis.theorem_1_2_unconditional
#print axioms TorusBasis.theorem_1_1_unconditional
#print axioms TorusBasis.theorem_1_1_explicit
