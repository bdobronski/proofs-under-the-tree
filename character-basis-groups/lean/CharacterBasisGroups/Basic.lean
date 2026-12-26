import CharacterBasis.Basic
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Definitions and statements

`Theorem_1_1` states the main theorem: a common Schauder basis of characters in `L^p(G)`,
`1 < p < ∞`, for every compact metrizable abelian group `G`, with partial sums bounded by a constant
that depends only on `p`. It is proved in `CharacterBasisGroups.Main`.

This file contains only definitions and statements. Besides `Theorem_1_1` these are the seven
propositions into which the proof is divided; the modules in which they are proved are named below.
`CharacterBasis.IsSchauderBasis` and `CharacterBasis.multiplier` come from the project
`character-basis`.

"The paper" is `character-basis-groups.tex` in the parent directory of this Lean project.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasisGroups

/-! ## Character systems and multiplier norms on polynomials -/

section General

variable {I X : Type*} [MeasurableSpace X]

/-- `MultBound μ χ p E C`: restricting a polynomial `∑_{k ∈ S} a_k χ_k` to the frequencies in `E`
increases its `L^p(μ)` norm at most `C` times. This is `‖E‖_p ≤ C` in the paper (Section 2); `E` may
be infinite. -/
def MultBound (μ : Measure X) (χ : I → X → ℂ) (p : ℝ≥0∞) (E : Set I) (C : ℝ≥0∞) : Prop :=
  ∀ (S : Finset I) (a : I → ℂ),
    eLpNorm (fun x => ∑ k ∈ S, E.indicator a k * χ k x) p μ ≤
      C * eLpNorm (fun x => ∑ k ∈ S, a k * χ k x) p μ

/-- Character system (Section 2 of the paper): measurable functions of absolute value one, indexed
by an additive group `I`, multiplicative in the index, with mean zero for every index except `0`. -/
structure CharSystem [AddCommGroup I] (μ : Measure X) (χ : I → X → ℂ) : Prop where
  measurable : ∀ i, Measurable (χ i)
  norm_eq_one : ∀ i x, ‖χ i x‖ = 1
  map_add : ∀ i j x, χ (i + j) x = χ i x * χ j x
  integral_eq_zero : ∀ i, i ≠ 0 → ∫ x, χ i x ∂μ = 0

end General

/-! ## The finite part: `Φ = ⨁_j ℤ/m_j` and its dual group -/

instance (m : ℕ) : MeasurableSpace (ZMod m) := ⊤

instance (m : ℕ) : DiscreteMeasurableSpace (ZMod m) := ⟨fun _ => trivial⟩

/-- The uniform probability measure on `ℤ/m`. The point `x` stands for the point `x/m` of the set
`X_m` in the paper. -/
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

/-- The uniform probability measure on `∏_j ℤ/m_j`. -/
def unifPi : Measure (∀ j, ZMod (m j)) := Measure.pi fun j => unif (m j)

instance : IsProbabilityMeasure (unifPi m) := by unfold unifPi; infer_instance

/-- The character `x ↦ ∏_j e^{2πi φ_j x_j / m_j}`. -/
def charF (φ x : ∀ j, ZMod (m j)) : ℂ := ∏ j, charZ (m j) (φ j) (x j)

end Finite

/-- The order `φ ≼ b` of the paper (Section 4): the LAST digit at which `φ` and `b` differ decides,
and the smaller digit comes first. -/
def LastLE {r : ℕ} {m : Fin r → ℕ} (φ b : ∀ j, ZMod (m j)) : Prop :=
  φ = b ∨ ∃ j, (φ j).val < (b j).val ∧ ∀ i, j < i → φ i = b i

/-! ## The model `ℤ^n ⊕ Φ`, on the group `𝕋^n × Φ̂` -/

section Model

variable (n : ℕ) {r : ℕ} (m : Fin r → ℕ) [∀ j, NeZero (m j)]

/-- The product probability measure on `𝕋^n × ∏_j ℤ/m_j`. -/
def muM : Measure ((Fin n → UnitAddCircle) × (∀ j, ZMod (m j))) := (CharacterBasis.haarN n).prod (unifPi m)

instance : IsProbabilityMeasure (muM n m) := by unfold muM; infer_instance

/-- The character of `𝕋^n × ∏_j ℤ/m_j` with frequency `y = (y.1, y.2)` in `ℤ^n ⊕ Φ`. -/
def charM (y : (Fin n → ℤ) × (∀ j, ZMod (m j)))
    (x : (Fin n → UnitAddCircle) × (∀ j, ZMod (m j))) : ℂ :=
  CharacterBasis.charN y.1 x.1 * charF m y.2 x.2

end Model

/-! ## The group `G` -/

section Group

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- A continuous character as a continuous complex-valued function. -/
def charG (γ : PontryaginDual G) : C(G, ℂ) :=
  ⟨fun x => (γ x : ℂ), continuous_subtypeVal.comp (map_continuous γ)⟩

/-- A character as an element of `L^p(μ)`. -/
def charGLp [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : PontryaginDual G) : Lp ℂ p μ :=
  ContinuousMap.toLp p μ ℂ (charG γ)

end Group

/-- **Theorem 1.1** (`thm:main`), the statement. There are constants `K_p`, depending only on `p`,
such that for every compact metrizable abelian group `G` with Haar probability measure `μ`:
* if `G` is infinite, there is one enumeration `e : ℕ ≃ Ĝ` of ALL continuous characters which for
  every `1 < p < ∞` is a Schauder basis of complex `L^p(μ)`, and all partial sum operators have norm
  at most `K_p`;
* if `G` is finite, the same holds for a finite enumeration `e : Fin d ≃ Ĝ`, which gives a linear
  basis.
`K` is chosen before `G`, and `e` before `p`. The universe `u` of `G` is arbitrary. -/
def Theorem_1_1.{u} : Prop :=
  ∃ K : ℝ≥0∞ → ℝ, ∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
    (Infinite G → ∃ e : ℕ ≃ PontryaginDual G, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
      CharacterBasis.IsSchauderBasis (fun l => charGLp μ p (e l)) ∧
      ∀ k : ℕ, ‖CharacterBasis.multiplier μ p charG ((Finset.range k).map e.toEmbedding)‖ ≤ K p) ∧
    (Finite G → ∃ (d : ℕ) (e : Fin d ≃ PontryaginDual G),
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
      (∀ f : Lp ℂ p μ, ∃! a : Fin d → ℂ, ∑ l, a l • charGLp μ p (e l) = f) ∧
      ∀ k : ℕ, ‖CharacterBasis.multiplier μ p charG
        ((Finset.univ.filter fun l : Fin d => (l : ℕ) < k).map e.toEmbedding)‖ ≤ K p)

/-! ## The intermediate statements, proved in other modules -/

/-- Lemma 3.1 (`lem:cyclic`): the interval `{-b, …, -1}` in `ℤ/m`, `0 ≤ b < m`.
Proved in `CharacterBasisGroups.Cyclic`. -/
def CyclicBound : Prop :=
  ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∃ κ : ℝ≥0∞, κ ≠ ∞ ∧ ∀ (m : ℕ) [NeZero m] (b : ℕ), b < m →
    MultBound (unif m) (charZ m) p {φ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ b ∧ φ = -(k : ZMod m)} κ

/-- Lemma 4.2 (`lem:torsion`): initial segments of the order `≼`.
Proved in `CharacterBasisGroups.FiniteGroups`. -/
def FiniteGroupBound : Prop :=
  ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∃ Y : ℝ≥0∞, Y ≠ ∞ ∧
    ∀ (r : ℕ) (m : Fin r → ℕ) [∀ j, NeZero (m j)] (b : ∀ j, ZMod (m j)),
      MultBound (unifPi m) (charF m) p {φ | LastLE φ b} Y

/-- The characters of the model form a character system (Section 6).
Proved in `CharacterBasisGroups.Model`. -/
def ModelSystem : Prop :=
  ∀ (n r : ℕ) (m : Fin r → ℕ) [∀ j, NeZero (m j)], CharSystem (muM n m) (charM n m)

/-- Cuts of the order on `ℤ^n ⊕ Φ` (first `ℤ^n` lexicographically, then `≼`), with one constant: the
first inequality in (6.1). Proved in `CharacterBasisGroups.Model`. -/
def ModelCuts : Prop :=
  ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∃ s : ℝ≥0∞, s ≠ ∞ ∧
    ∀ (n r : ℕ) (m : Fin r → ℕ) [∀ j, NeZero (m j)] (a : Fin n → ℤ) (b : ∀ j, ZMod (m j)),
      MultBound (muM n m) (charM n m) p
        {y | toLex y.1 < toLex a ∨ (y.1 = a ∧ LastLE y.2 b)} s

/-- The sets `A × Φ` with `A` from Theorem 1.2 (`thm:sets`), also for `n = 0`.
Proved in `CharacterBasisGroups.Model`. -/
def ModelBoxes : Prop :=
  ∃ C : ℝ≥0∞ → ℝ≥0∞, (∀ p, 1 < p → p < ∞ → C p ≠ ∞) ∧ ∀ n N : ℕ, ∃ A : Finset (Fin n → ℤ),
    (∀ y : Fin n → ℤ, (∀ i, |y i| ≤ (N : ℤ)) → y ∈ A) ∧
    ∀ (r : ℕ) (m : Fin r → ℕ) [∀ j, NeZero (m j)] (p : ℝ≥0∞), 1 < p → p < ∞ →
      MultBound (muM n m) (charM n m) p {y | y.1 ∈ A} (C p)

/-- Lemma 5.1 (`lem:transfer`): transfer of multiplier norms between character systems along an
injective homomorphism of the index groups. Proved in `CharacterBasisGroups.Transfer`. -/
def TransferStatement.{u, v, w, z} : Prop :=
  ∀ (I : Type u) (J : Type v) (X : Type w) (Y : Type z) [AddCommGroup I] [AddCommGroup J]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (χ : I → X → ℂ) (ψ : J → Y → ℂ),
    CharSystem μ χ → CharSystem ν ψ → ∀ f : J →+ I, Function.Injective f →
    ∀ (p C : ℝ≥0∞) (E : Set J), 1 < p → p < ∞ → MultBound ν ψ p E C → MultBound μ χ p (f '' E) C

/-- The facts about characters of `G` used in Section 6: they form a character system, there are
countably many of them, infinitely many if and only if `G` is infinite, and polynomials are dense in
`L^p(μ)`. Proved in `CharacterBasisGroups.Characters`. -/
def CharacterFacts.{u} : Prop :=
  ∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
    CharSystem μ (fun (γ : Additive (PontryaginDual G)) (x : G) => charG γ.toMul x) ∧
    Countable (PontryaginDual G) ∧ (Infinite G → Infinite (PontryaginDual G)) ∧
    (Finite G → Finite (PontryaginDual G)) ∧
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
      (Submodule.span ℂ (Set.range (charGLp μ p : PontryaginDual G → _))).topologicalClosure = ⊤

end CharacterBasisGroups
