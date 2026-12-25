import CharacterBasis.RieszLex
import CharacterBasis.SquareFunction

/-!
# Statements of the classical theorems

`RieszTheorem`, `BurkholderTheorem` and `KhintchineTheorem` say that for every `1 < p < ∞` a finite
constant exists in the corresponding inequality. All three are proved in this project, in the form
stated here: `rieszTheorem` (`CharacterBasis.Riesz`), `burkholderTheorem`
(`CharacterBasis.Burkholder`) and `khintchineTheorem` (below).
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

section ClassicalTheorems

/-- **The theorem of M. Riesz**, proved as `rieszTheorem`: for every
`1 < p < ∞` the Riesz projection onto the frequencies `≥ 0` is bounded on trigonometric polynomials
in the norm of `L^p(𝕋)`. In the paper:
the theorem of Hollenbeck–Verbitsky, cited after Fu–Li, with the sharp constant
`ρ_p = 1/sin(π/p)`; here only finiteness. -/
def RieszTheorem : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ → ∃ ρ : ℝ, RieszBound p ρ

/-- **Burkholder's theorem** for constant signs, proved as `burkholderTheorem`: for every
`1 < p < ∞` the transforms of real martingales by constant signs are bounded in `L^p`, with a
constant depending only on `p`. Cited in the paper after Bañuelos, Theorem 1.1.1. Probability spaces
in `Type`. -/
def BurkholderTheorem : Prop :=
  ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∃ c : ℝ, BurkholderBound.{0} p c

/-- **The Kahane–Khintchine inequality for `ℓ²`**: for every `1 < p < ∞` there is a constant `A`
in `KhintchineBound p A`. Cited in the paper after van Neerven, Proposition 2.7; proved here,
see `khintchineTheorem`. -/
def KhintchineTheorem : Prop :=
  ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∃ A : ℝ, KhintchineBound.{0} p A

/-- `KhintchineTheorem` holds, by `exists_khintchineBound`. -/
theorem khintchineTheorem : KhintchineTheorem := fun _ hp1 hp =>
  exists_khintchineBound (zero_lt_one.trans hp1).ne' hp.ne

end ClassicalTheorems

end CharacterBasis
