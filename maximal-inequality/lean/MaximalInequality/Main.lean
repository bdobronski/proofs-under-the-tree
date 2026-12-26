import MaximalInequality.CarlesonHunt
import MaximalInequality.Checks

/-!
# Theorem 1.1

* `theorem_1_1 : Theorem_1_1`;
* `theorem_1_1_explicit`: the same with its content written out.

Neither has hypotheses. The only hypothesis of the conditional theorem `theorem_1_1_of_carlesonHunt`,
the Carleson–Hunt theorem on the circle, is proved in `CarlesonHunt.lean`. That proof uses the theorem
`two_sided_metric_carleson` of the project fpvandoorn/carleson (`Carleson/ORIGIN.md`), which does not
depend on `sorry`; this is confirmed by the output of `#print axioms` below.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace MaximalInequality

open CharacterBasis

/-- **Theorem 1.1**, without hypotheses. -/
theorem theorem_1_1 : Theorem_1_1 := theorem_1_1_of_carlesonHunt carlesonHunt

/-- **Theorem 1.1** with its content written out: one enumeration `e` of all characters of `𝕋^ℕ` for
which the maximal partial sum operator is bounded on `L^p` for every `1 < p < ∞`, and the partial sums
converge almost everywhere and in `L^p`. -/
theorem theorem_1_1_explicit :
    ∃ (e : ℕ ≃ (ℕ →₀ ℤ)) (C : ℝ≥0∞ → ℝ), ∀ p : ℝ≥0∞, 1 < p → p < ∞ →
      ∀ f : (ℕ → UnitAddCircle) → ℂ, MemLp f p haarInf →
        eLpNorm (fun θ => ⨆ N : ℕ, ‖∑ l ∈ Finset.range N,
            (∫ x, f x * conj (charInf (e l) x) ∂haarInf) * charInf (e l) θ‖ₑ) p haarInf ≤
          ENNReal.ofReal (C p) * eLpNorm f p haarInf ∧
        (∀ᵐ θ ∂haarInf, Tendsto (fun N => ∑ l ∈ Finset.range N,
            (∫ x, f x * conj (charInf (e l) x) ∂haarInf) * charInf (e l) θ) atTop (𝓝 (f θ))) ∧
        Tendsto (fun N => eLpNorm (fun θ => ∑ l ∈ Finset.range N,
            (∫ x, f x * conj (charInf (e l) x) ∂haarInf) * charInf (e l) θ - f θ) p haarInf)
          atTop (𝓝 0) :=
  theorem_1_1_unfolded carlesonHunt

end MaximalInequality

#print axioms MaximalInequality.theorem_1_1
#print axioms MaximalInequality.theorem_1_1_explicit
