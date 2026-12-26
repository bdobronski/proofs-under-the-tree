import VariationCompactGroups.TorusBasis.CharacterBasis
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Definitions and statements

Paper: `character-basis-groups`. The goal is `GroupBasis.Theorem_7_1` (Theorem 1.1 of the paper,
`thm:main`): a common Schauder basis of characters in `L^p(G)`, `1 < p < ∞`, for every compact
metrizable abelian group `G`, with a constant depending only on `p`.

This file contains only definitions and statements (`Prop`); the proofs are in the other files of
`GroupBasis/`.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

namespace GroupBasis

/-! ## General character systems and the multiplier norm on polynomials -/

section General

variable {I X : Type*} [MeasurableSpace X]

/-- `MultBound μ χ p E C`: truncating a polynomial `∑_{k ∈ S} a_k χ_k` to the frequencies in `E`
increases the `L^p(μ)` norm by a factor of at most `C`. This is `‖E‖_p ≤ C` of the paper, written on
polynomials; `E` may be infinite. -/
def MultBound (μ : Measure X) (χ : I → X → ℂ) (p : ℝ≥0∞) (E : Set I) (C : ℝ≥0∞) : Prop :=
  ∀ (S : Finset I) (a : I → ℂ),
    eLpNorm (fun x => ∑ k ∈ S, E.indicator a k * χ k x) p μ ≤
      C * eLpNorm (fun x => ∑ k ∈ S, a k * χ k x) p μ

/-- Measurable unitary characters indexed by a group `I`, with mean zero except at `0`. -/
structure CharSystem [AddCommGroup I] (μ : Measure X) (χ : I → X → ℂ) : Prop where
  measurable : ∀ i, Measurable (χ i)
  norm_eq_one : ∀ i x, ‖χ i x‖ = 1
  map_add : ∀ i j x, χ (i + j) x = χ i x * χ j x
  integral_eq_zero : ∀ i, i ≠ 0 → ∫ x, χ i x ∂μ = 0

end General

/-! ## The finite part: the group `Φ = ⨁_j ℤ/m_j` and its dual group -/

instance (m : ℕ) : MeasurableSpace (ZMod m) := ⊤

instance (m : ℕ) : DiscreteMeasurableSpace (ZMod m) := ⟨fun _ => trivial⟩

/-- The normalized counting measure on `ℤ/m` (points of the group dual to `ℤ/m`). -/
def unif (m : ℕ) : Measure (ZMod m) := (m : ℝ≥0∞)⁻¹ • Measure.count

instance (m : ℕ) [NeZero m] : IsProbabilityMeasure (unif m) := by
  refine ⟨?_⟩
  have hm : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [unif, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, ZMod.card,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel hm (ENNReal.natCast_ne_top m)

/-- The character `x ↦ e^{2πi φx/m}`. -/
def charZ (m : ℕ) [NeZero m] (φ x : ZMod m) : ℂ := (ZMod.toCircle (φ * x) : ℂ)

section Finite

variable {r : ℕ} (m : Fin r → ℕ) [∀ j, NeZero (m j)]

/-- The product probability measure on `∏_j ℤ/m_j`. -/
def unifPi : Measure (∀ j, ZMod (m j)) := Measure.pi fun j => unif (m j)

instance : IsProbabilityMeasure (unifPi m) := by unfold unifPi; infer_instance

/-- The character `x ↦ ∏_j e^{2πi φ_j x_j / m_j}`. -/
def charF (φ x : ∀ j, ZMod (m j)) : ℂ := ∏ j, charZ (m j) (φ j) (x j)

end Finite

/-- The order `φ ≼ b` of the paper: the LAST differing digit decides, the smaller digit comes
first. -/
def LastLE {r : ℕ} {m : Fin r → ℕ} (φ b : ∀ j, ZMod (m j)) : Prop :=
  φ = b ∨ ∃ j, (φ j).val < (b j).val ∧ ∀ i, j < i → φ i = b i

/-! ## The model `ℤ^n ⊕ Φ`, group `𝕋^n × Φ̂` -/

section Model

variable (n : ℕ) {r : ℕ} (m : Fin r → ℕ) [∀ j, NeZero (m j)]

def muM : Measure ((Fin n → UnitAddCircle) × (∀ j, ZMod (m j))) := (TorusBasis.haarN n).prod (unifPi m)

instance : IsProbabilityMeasure (muM n m) := by unfold muM; infer_instance

def charM (y : (Fin n → ℤ) × (∀ j, ZMod (m j)))
    (x : (Fin n → UnitAddCircle) × (∀ j, ZMod (m j))) : ℂ :=
  TorusBasis.charN y.1 x.1 * charF m y.2 x.2

end Model

/-! ## The group `G` -/

section Group

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- A continuous character as a complex-valued continuous function. -/
def charG (γ : PontryaginDual G) : C(G, ℂ) :=
  ⟨fun x => (γ x : ℂ), continuous_subtypeVal.comp (map_continuous γ)⟩

/-- A character as an element of `L^p(μ)`. -/
def charGLp [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : PontryaginDual G) : Lp ℂ p μ :=
  ContinuousMap.toLp p μ ℂ (charG γ)

end Group

/-- **Theorem 1.1** of the paper (`thm:main`), the statement only. There are constants `K_p`
depending only on `p` such that for every compact metrizable abelian group `G` with its Haar
probability measure `μ`:
* if `G` is infinite, there is one enumeration `e : ℕ ≃ Ĝ` of ALL continuous characters which, for
  every `1 < p < ∞`, is a Schauder basis of the complex space `L^p(μ)`, with all partial sum
  operators of norm `≤ K_p`;
* if `G` is finite, the same for a finite enumeration `e : Fin d ≃ Ĝ` (a linear basis).
`K` is chosen before `G`, and `e` before `p`. -/
def Theorem_7_1.{u} : Prop :=
  ∃ K : ℝ≥0∞ → ℝ, ∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
    (Infinite G → ∃ e : ℕ ≃ PontryaginDual G, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
      TorusBasis.IsSchauderBasis (fun l => charGLp μ p (e l)) ∧
      ∀ k : ℕ, ‖TorusBasis.multiplier μ p charG ((Finset.range k).map e.toEmbedding)‖ ≤ K p) ∧
    (Finite G → ∃ (d : ℕ) (e : Fin d ≃ PontryaginDual G),
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
      (∀ f : Lp ℂ p μ, ∃! a : Fin d → ℂ, ∑ l, a l • charGLp μ p (e l) = f) ∧
      ∀ k : ℕ, ‖TorusBasis.multiplier μ p charG
        ((Finset.univ.filter fun l : Fin d => (l : ℕ) < k).map e.toEmbedding)‖ ≤ K p)

/-! ## Intermediate statements, each proved in a separate file -/

/-- Lemma 3.1 (`lem:cyclic`): the interval `{-b, …, -1}` in `ℤ/m`, `0 ≤ b < m`.
File `GroupBasis/Cyclic.lean`. -/
def Cykliczne : Prop :=
  ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∃ κ : ℝ≥0∞, κ ≠ ∞ ∧ ∀ (m : ℕ) [NeZero m] (b : ℕ), b < m →
    MultBound (unif m) (charZ m) p {φ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ b ∧ φ = -(k : ZMod m)} κ

/-- Lemma 4.2 (`lem:torsion`): initial segments of the order `≼`. File `GroupBasis/Finite.lean`. -/
def Skonczone : Prop :=
  ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∃ Y : ℝ≥0∞, Y ≠ ∞ ∧
    ∀ (r : ℕ) (m : Fin r → ℕ) [∀ j, NeZero (m j)] (b : ∀ j, ZMod (m j)),
      MultBound (unifPi m) (charF m) p {φ | LastLE φ b} Y

/-- The characters of the model form a character system. File `GroupBasis/Model.lean`. -/
def ModelSystem : Prop :=
  ∀ (n r : ℕ) (m : Fin r → ℕ) [∀ j, NeZero (m j)], CharSystem (muM n m) (charM n m)

/-- Cuts of the order on `ℤ^n ⊕ Φ` (first `ℤ^n` lexicographically, then `≼`), with one constant.
File `GroupBasis/Model.lean`. -/
def CieciaModelu : Prop :=
  ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∃ s : ℝ≥0∞, s ≠ ∞ ∧
    ∀ (n r : ℕ) (m : Fin r → ℕ) [∀ j, NeZero (m j)] (a : Fin n → ℤ) (b : ∀ j, ZMod (m j)),
      MultBound (muM n m) (charM n m) p
        {y | toLex y.1 < toLex a ∨ (y.1 = a ∧ LastLE y.2 b)} s

/-- The sets `A × Φ` built from the sets `A` of Theorem 1.2 (`thm:sets`), also for `n = 0`.
File `GroupBasis/Model.lean`. -/
def PudelkaModelu : Prop :=
  ∃ C : ℝ≥0∞ → ℝ≥0∞, (∀ p, 1 < p → p < ∞ → C p ≠ ∞) ∧ ∀ n N : ℕ, ∃ A : Finset (Fin n → ℤ),
    (∀ y : Fin n → ℤ, (∀ i, |y i| ≤ (N : ℤ)) → y ∈ A) ∧
    ∀ (r : ℕ) (m : Fin r → ℕ) [∀ j, NeZero (m j)] (p : ℝ≥0∞), 1 < p → p < ∞ →
      MultBound (muM n m) (charM n m) p {y | y.1 ∈ A} (C p)

/-- Transfer of the norm between character systems along an embedding of frequency groups
(Lemma 5.1, `lem:transfer`). File `GroupBasis/Transference.lean`. -/
def Przenoszenie.{u, v, w, z} : Prop :=
  ∀ (I : Type u) (J : Type v) (X : Type w) (Y : Type z) [AddCommGroup I] [AddCommGroup J]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (χ : I → X → ℂ) (ψ : J → Y → ℂ),
    CharSystem μ χ → CharSystem ν ψ → ∀ f : J →+ I, Function.Injective f →
    ∀ (p C : ℝ≥0∞) (E : Set J), 1 < p → p < ∞ → MultBound ν ψ p E C → MultBound μ χ p (f '' E) C

/-- Facts about the characters of the group `G`: character system, countability, density of
polynomials, infinitude of the dual group. File `GroupBasis/Characters.lean`. -/
def Charaktery.{u} : Prop :=
  ∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
    CharSystem μ (fun (γ : Additive (PontryaginDual G)) (x : G) => charG γ.toMul x) ∧
    Countable (PontryaginDual G) ∧ (Infinite G → Infinite (PontryaginDual G)) ∧
    (Finite G → Finite (PontryaginDual G)) ∧
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
      (Submodule.span ℂ (Set.range (charGLp μ p : PontryaginDual G → _))).topologicalClosure = ⊤

end GroupBasis
