import VariationCompactGroups.TorusMaximal.Definitions

/-!
# Statements for `variation-bounds`

This file contains ONLY definitions: the strong `r`-variation, the assumptions from the literature,
the estimate (1.1) and the statements of both parts of Theorem 1.1. The partial sums
`TorusMaximal.S` are shared with `maximal-inequality`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusVariation

/-- **The strong `r`-variation** of a sequence `z` on a linearly ordered set `I`:
`V^r(z; I) = sup_{t_0 < … < t_J} (∑_{j=1}^J |z_{t_j} - z_{t_{j-1}}|^r)^{1/r}`,
the supremum over all finite strictly increasing lists (`J ≥ 0`; for `J = 0` the sum is empty).
The value is in `[0, ∞]`. -/
def rVar {I E : Type*} [Preorder I] [SeminormedAddCommGroup E] (r : ℝ) (z : I → E) : ℝ≥0∞ :=
  ⨆ (J : ℕ) (t : Fin (J + 1) → I) (_ : StrictMono t),
    (∑ j : Fin J, ‖z (t j.succ) - z (t j.castSucc)‖ₑ ^ r) ^ (1 / r)

/-- The conjugate exponent `p' = p/(p-1)` as a real number (for `1 < p < ∞`). -/
def conjExp (p : ℝ≥0∞) : ℝ := p.toReal / (p.toReal - 1)

/-! ## Facts from the literature -/

/-- **Assumption from the literature, NOT proved here: the variational Carleson theorem on the
circle.** For `r > 2` and `r' < p < ∞`, `r' = r/(r-1)`, there is `C` such that for every
`f ∈ L^p(𝕋)` `‖V^r(S_n f : n ≥ 0)‖_{L^p(𝕋)} ≤ C ‖f‖_{L^p(𝕋)}`, where `S_n f` are the symmetric
partial sums. Source: Oberlin, Seeger, Tao, Thiele, Wright, arXiv:0910.1555v2, Theorem 1.1 (strong
type, `r < ∞`). -/
def VariationalCarleson : Prop :=
  ∀ (p : ℝ≥0∞) (r : ℝ), 2 < r → ENNReal.ofReal (r / (r - 1)) < p → p < ∞ →
    ∃ C : ℝ, ∀ f : UnitAddCircle → ℂ, MemLp f p AddCircle.haarAddCircle →
      eLpNorm (fun x => rVar r fun n : ℕ => TorusMaximal.circleSum f n x) p AddCircle.haarAddCircle ≤
        ENNReal.ofReal C * eLpNorm f p AddCircle.haarAddCircle

/-- **Lépingle's inequality** (unweighted, finite real martingale `X_0, …, X_n`), the STATEMENT
only; the paper cites it, here it is PROVED (`TorusVariation.lepingleTheorem`): for `1 < p < ∞`,
`r > 2` there is `C` independent of the probability space, the filtration, the martingale and `n`
such that `‖V^r(X_j : j ≤ n)‖_p ≤ C ‖X_n‖_p`.
Source: Zorin-Kranich, arXiv:1908.05937, Theorem 1.1
with weight `1`. -/
def LepingleTheorem : Prop :=
  ∀ (p : ℝ≥0∞) (r : ℝ), 1 < p → p < ∞ → 2 < r →
    ∃ C : ℝ, ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ), Martingale X ℱ μ → (∀ j, MemLp (X j) p μ) →
      ∀ n : ℕ, eLpNorm (fun ω => rVar r fun j : Fin (n + 1) => X j ω) p μ ≤
        ENNReal.ofReal C * eLpNorm (X n) p μ

/-! ## The estimate (1.1) and Theorem 1.1 -/

/-- The estimate (1.1) (`eq:goal`) HOLDS for the enumeration `e` and the exponents `p, r`: there is
a finite `C` with `‖V^r(S_N f : N ≥ 0)‖_{L^p(𝕋^ℕ)} ≤ C ‖f‖_{L^p(𝕋^ℕ)}` for every `f ∈ L^p(𝕋^ℕ)`. The
sequence starts with `S_0 f = 0`. -/
def Holds (e : ℕ ≃ (ℕ →₀ ℤ)) (p : ℝ≥0∞) (r : ℝ) : Prop :=
  ∃ C : ℝ, ∀ f : (ℕ → UnitAddCircle) → ℂ, MemLp f p TorusBasis.haarInf →
    eLpNorm (fun θ => rVar r fun N : ℕ => TorusMaximal.S e N f θ) p TorusBasis.haarInf ≤
      ENNReal.ofReal C * eLpNorm f p TorusBasis.haarInf

/-- **Theorem 1.1 (i)**, the STATEMENT only: there is one enumeration of the whole dual, independent
of `p` and `r`, for which, when `1 < p < ∞`, `1 ≤ r < ∞`, the estimate (1.1) holds if and only if
`r > max(2, p')`. -/
def Theorem_1_1_i : Prop :=
  ∃ e : ℕ ≃ (ℕ →₀ ℤ), ∀ (p : ℝ≥0∞) (r : ℝ), 1 < p → p < ∞ → 1 ≤ r →
    (Holds e p r ↔ max 2 (conjExp p) < r)

/-- **Theorem 1.1 (ii)**, the STATEMENT only: for EVERY enumeration and all `1 < p < ∞`, `1 ≤ r < ∞`
the estimate (1.1) fails when `r ≤ 2` or `r < p'`. (This part says nothing about `r = p' > 2`.) -/
def Theorem_1_1_ii : Prop :=
  ∀ (e : ℕ ≃ (ℕ →₀ ℤ)) (p : ℝ≥0∞) (r : ℝ), 1 < p → p < ∞ → 1 ≤ r →
    (r ≤ 2 ∨ r < conjExp p) → ¬ Holds e p r

end TorusVariation
