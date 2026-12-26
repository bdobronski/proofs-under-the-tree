import VariationCompactGroups.TorusVariation.Definitions
import Mathlib.Topology.Algebra.PontryaginDual

/-!
# Statements of Theorems A and B

Paper: `variation-compact-groups.tex`, section "Theorems and plan of the proof".

This file contains ONLY definitions and statements, without proofs. The strong `r`-variation
`TorusVariation.rVar`, the conjugate exponent `TorusVariation.conjExp` and the only hypothesis from
the literature used in the positive parts, `TorusVariation.VariationalCarleson`, are shared with
`TorusVariation`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CompactVariation

universe u

/-- An admissible pair: `1 < p < ∞` and `max(2, p') < r`. The exponent `r` is a real number, so
`r < ∞` is built in. -/
def Admissible (p : ℝ≥0∞) (r : ℝ) : Prop :=
  1 < p ∧ p < ∞ ∧ max 2 (TorusVariation.conjExp p) < r

section Sums

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- The Fourier coefficient `∫ f · conj χ`. -/
def coeff (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) : ℂ :=
  ∫ x, f x * conj (χ x : ℂ) ∂μ

/-- The partial sum for an enumeration of an infinite dual: `S_N f` is the sum over the first `N`
characters, so `S_0 f = 0`. -/
def S (μ : Measure G) (e : ℕ ≃ PontryaginDual G) (N : ℕ) (f : G → ℂ) (x : G) : ℂ :=
  ∑ j ∈ Finset.range N, coeff μ f (e j) * (e j x : ℂ)

/-- The partial sum for an enumeration of a finite dual with `n` elements, `0 ≤ N ≤ n`. -/
def Sfin (μ : Measure G) {n : ℕ} (e : Fin n ≃ PontryaginDual G) (N : ℕ) (f : G → ℂ) (x : G) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < N), coeff μ f (e j) * (e j x : ℂ)

/-- The estimate `(∗)` with constant `C` for an enumeration of an infinite dual. -/
def Bound (μ : Measure G) (e : ℕ ≃ PontryaginDual G) (p : ℝ≥0∞) (r C : ℝ) : Prop :=
  ∀ f : G → ℂ, MemLp f p μ →
    eLpNorm (fun x => TorusVariation.rVar r fun N : ℕ => S μ e N f x) p μ ≤
      ENNReal.ofReal C * eLpNorm f p μ

/-- The estimate `(∗)` with constant `C` for an enumeration of a finite dual. -/
def BoundFin (μ : Measure G) {n : ℕ} (e : Fin n ≃ PontryaginDual G) (p : ℝ≥0∞) (r C : ℝ) : Prop :=
  ∀ f : G → ℂ, MemLp f p μ →
    eLpNorm (fun x => TorusVariation.rVar r fun N : Fin (n + 1) => Sfin μ e N f x) p μ ≤
      ENNReal.ofReal C * eLpNorm f p μ

end Sums

/-- **Theorem A(i)**, the STATEMENT only. The constant `C p r` is chosen before the group. For every
infinite compact metrizable abelian group there is one enumeration of the dual which is good for
all admissible pairs; for it the partial sums converge almost everywhere and in `L^p`. -/
def Theorem_A_i : Prop :=
  ∃ C : ℝ≥0∞ → ℝ → ℝ,
    ∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G] [Infinite G]
      (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
      ∃ e : ℕ ≃ PontryaginDual G,
        (∀ (p : ℝ≥0∞) (r : ℝ), Admissible p r → Bound μ e p r (C p r)) ∧
        (∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∀ f : G → ℂ, MemLp f p μ →
          (∀ᵐ x ∂μ, Tendsto (fun N => S μ e N f x) atTop (𝓝 (f x))) ∧
          Tendsto (fun N => eLpNorm (fun x => S μ e N f x - f x) p μ) atTop (𝓝 0))

/-- **Theorem A(ii)**, the STATEMENT only: for `r ≤ max(2, p')` no enumeration of the dual of an
infinite group satisfies `(∗)` with any constant. -/
def Theorem_A_ii : Prop :=
  ∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G] [Infinite G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (e : ℕ ≃ PontryaginDual G) (p : ℝ≥0∞) (r : ℝ),
    1 < p → p < ∞ → 1 ≤ r → r ≤ max 2 (TorusVariation.conjExp p) → ∀ C : ℝ, ¬ Bound μ e p r C

/-- **Theorem B(i)**, the STATEMENT only: on finite groups there is one enumeration and a constant
independent of the group. -/
def Theorem_B_i : Prop :=
  ∃ C : ℝ≥0∞ → ℝ → ℝ,
    ∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G] [Finite G]
      (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
      ∃ e : Fin (Nat.card (PontryaginDual G)) ≃ PontryaginDual G,
        ∀ (p : ℝ≥0∞) (r : ℝ), Admissible p r → BoundFin μ e p r (C p r)

/-- **Theorem B(ii)**, the STATEMENT only: for a sequence of finite groups whose orders tend to
infinity and ARBITRARY enumerations, every constant `C` eventually stops being sufficient, that is,
the smallest constants tend to infinity. -/
def Theorem_B_ii : Prop :=
  ∀ (G : ℕ → Type u) [∀ k, CommGroup (G k)] [∀ k, TopologicalSpace (G k)]
    [∀ k, IsTopologicalGroup (G k)] [∀ k, CompactSpace (G k)]
    [∀ k, TopologicalSpace.MetrizableSpace (G k)] [∀ k, MeasurableSpace (G k)]
    [∀ k, BorelSpace (G k)] [∀ k, Finite (G k)]
    (μ : ∀ k, Measure (G k)) [∀ k, (μ k).IsHaarMeasure] [∀ k, IsProbabilityMeasure (μ k)]
    (n : ℕ → ℕ) (e : ∀ k, Fin (n k) ≃ PontryaginDual (G k)) (p : ℝ≥0∞) (r : ℝ),
    Tendsto (fun k => Nat.card (G k)) atTop atTop →
    1 < p → p < ∞ → 1 ≤ r → r ≤ max 2 (TorusVariation.conjExp p) →
    ∀ C : ℝ, ∀ᶠ k in atTop, ¬ BoundFin (μ k) (e k) p r C

end CompactVariation
