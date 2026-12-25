import CharacterBasis.Basis
import CharacterBasis.Burkholder
import CharacterBasis.Riesz

/-!
# The main theorems

* `theorem_1_1`: the characters of `𝕋^∞` can be enumerated so that they form a Schauder basis of
  `L^p(𝕋^∞)` for every `1 < p < ∞`; the enumeration does not depend on `p`.
* `theorem_1_2`: every box `[-N,N]^n` lies in a finite set `A ⊂ ℤ^n` whose Fourier multiplier is
  bounded on `L^p(𝕋^n)` by a constant depending only on `p`.

Neither theorem has hypotheses: the classical theorems of M. Riesz and Burkholder and the
Kahane–Khintchine inequality are proved in this project. In `theorem_1_1` the characters are indexed
by finitely supported integer sequences; `CharacterBasis.Characters` proves that these are all
continuous characters.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-- **Theorem 1.2** (`thm:sets`). -/
theorem theorem_1_2 : Theorem_1_2 := theorem_1_2_of_classical rieszTheorem burkholderTheorem

/-- **Theorem 1.1** (`thm:basis`). -/
theorem theorem_1_1 : Theorem_1_1 := theorem_1_1_of_classical rieszTheorem burkholderTheorem

/-- **Theorem 1.1** with its statement written out: there is a bijection `e` of `ℕ` with the group
`ℤ^(∞)` of finitely supported integer sequences such that for every `1 < p < ∞` the characters
`χ_{e 0}, χ_{e 1}, …` form a Schauder basis of `L^p(𝕋^∞)`. (`e` is chosen before `p`.) -/
theorem theorem_1_1_explicit :
    ∃ e : ℕ ≃ (ℕ →₀ ℤ), ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
      IsSchauderBasis fun l => charInfLp p (e l) :=
  theorem_1_1

end CharacterBasis
