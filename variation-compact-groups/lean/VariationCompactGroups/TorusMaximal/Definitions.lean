import VariationCompactGroups.TorusBasis.Unconditional

/-!
# Statements for `maximal-inequality`

This file contains ONLY definitions: partial sums in a fixed enumeration, the fact from the
literature `TorusMaximal.CarlesonHunt` and the statement `TorusMaximal.Theorem_1_1`. The torus
`𝕋^ℕ`, its Haar measure `TorusBasis.haarInf` and the characters `TorusBasis.charInf` come from
`TorusBasis.CharacterBasis`.

A remark on `eLpNorm`: in this version of Mathlib `eLpNorm f p μ = ∞` when `f` is not almost
everywhere strongly measurable. So an estimate `eLpNorm f p μ ≤ C` with finite `C` includes
measurability of `f`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusMaximal

/-! ## Assumption from the literature -/

/-- The symmetric partial sum of a Fourier series on the circle `𝕋 = ℝ/ℤ`:
`S_n f(x) = ∑_{k=-n}^{n} \hat f(k) e^{2πikx}`. -/
def circleSum (f : UnitAddCircle → ℂ) (n : ℕ) (x : UnitAddCircle) : ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, AddCircle.fourierCoeff f k * AddCircle.fourier k x

/-- **The Carleson–Hunt theorem on the circle**, the STATEMENT only. The paper cites it; here it is
used as a hypothesis. A Lean proof is in the `maximal-inequality` folder of the repository
(`MaximalInequality/CarlesonHunt.lean`). For every `1 < p < ∞` there is `C` such that for every
`f ∈ L^p(𝕋)` `‖sup_n |S_n f|‖_{L^p(𝕋)} ≤ C ‖f‖_{L^p(𝕋)}`. Source: Oberlin, Seeger, Tao, Thiele,
Wright, arXiv:0910.1555v2, formula (2) (cited there as a result of Carleson and Hunt). -/
def CarlesonHunt : Prop :=
  ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∃ C : ℝ, ∀ f : UnitAddCircle → ℂ,
    MemLp f p AddCircle.haarAddCircle →
      eLpNorm (fun x => ⨆ n : ℕ, ‖circleSum f n x‖ₑ) p AddCircle.haarAddCircle ≤
        ENNReal.ofReal C * eLpNorm f p AddCircle.haarAddCircle

/-! ## Partial sums on `𝕋^ℕ` -/

/-- The Fourier coefficient `\hat f(y) = ∫ f \overline{χ_y}`, `y ∈ Γ = ℤ^(ℕ)`. -/
def fcoeff (f : (ℕ → UnitAddCircle) → ℂ) (y : ℕ →₀ ℤ) : ℂ :=
  ∫ x, f x * conj (TorusBasis.charInf y x) ∂TorusBasis.haarInf

/-- The sum of the first `N` terms of the Fourier series of `f` in the enumeration `e`:
`S_N f = ∑_{l < N} \hat f(e_l) χ_{e_l}`. The enumeration starts at `0`, so `y_j` of the paper is
`e (j - 1)`; `S_0 f = 0`. This is a concrete pointwise function (not a class in `L^p`). -/
def S (e : ℕ ≃ (ℕ →₀ ℤ)) (N : ℕ) (f : (ℕ → UnitAddCircle) → ℂ) (θ : ℕ → UnitAddCircle) : ℂ :=
  ∑ l ∈ Finset.range N, fcoeff f (e l) * TorusBasis.charInf (e l) θ

/-- **Theorem 1.1** (`thm:main`), the STATEMENT only. There exist one bijection `e` from `ℕ` onto
the whole dual group `Γ = ℤ^(ℕ)` of the torus `𝕋^ℕ` and constants `C_p` depending only on `p` such
that for every `1 < p < ∞` and every `f ∈ L^p(𝕋^ℕ)`:
* `‖sup_N |S_N f|‖_p ≤ C_p ‖f‖_p`;
* `S_N f → f` almost everywhere;
* `S_N f → f` in `L^p`.
(`e` is chosen before `p`.) -/
def Theorem_1_1 : Prop :=
  ∃ (e : ℕ ≃ (ℕ →₀ ℤ)) (C : ℝ≥0∞ → ℝ), ∀ p : ℝ≥0∞, 1 < p → p < ∞ →
    ∀ f : (ℕ → UnitAddCircle) → ℂ, MemLp f p TorusBasis.haarInf →
      eLpNorm (fun θ => ⨆ N : ℕ, ‖S e N f θ‖ₑ) p TorusBasis.haarInf ≤
          ENNReal.ofReal (C p) * eLpNorm f p TorusBasis.haarInf ∧
        (∀ᵐ θ ∂TorusBasis.haarInf, Tendsto (fun N => S e N f θ) atTop (𝓝 (f θ))) ∧
        Tendsto (fun N => eLpNorm (fun θ => S e N f θ - f θ) p TorusBasis.haarInf) atTop (𝓝 0)

end TorusMaximal
