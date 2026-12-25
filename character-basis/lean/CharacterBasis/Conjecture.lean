import Mathlib.Algebra.Group.AddChar
import CharacterBasis.Characters

/-!
# The conjecture attributed to Pełczyński

`PelczynskiConjecture` is the statement "for `1 < p < 2` and for `2 < p < ∞` the space `L^p(𝕋^∞)`
has no Schauder basis consisting of characters", and `not_pelczynskiConjecture` is its negation.
The basis in this statement is any Schauder basis in the sense of Mathlib all of whose vectors are
characters; it is not assumed that every character occurs.

Lean checks the negation of the statement written here. It cannot check that this is the wording of
Problem 5.1 in Pełczyński's 2006 paper, which we have not seen. The conjecture is quoted in the
last example of arXiv:2401.00612, for enumerations of all characters; that version is refuted by
`full_basis` and `refute_no_order`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-- `IsCharacter` is the standard notion: `g` is a character exactly when it comes from a
continuous homomorphism of the additive group `𝕋^∞` into the unit circle (Mathlib's `AddChar`). -/
theorem isCharacter_iff_addChar (g : C(TorusInf, ℂ)) :
    IsCharacter g ↔ ∃ ψ : AddChar TorusInf Circle, Continuous ψ ∧ ∀ t, g t = ψ t := by
  constructor
  · rintro ⟨h1, h2⟩
    have hmem : ∀ t, g t ∈ Submonoid.unitSphere ℂ := fun t => mem_sphere_zero_iff_norm.2 (h1 t)
    have h0 : g 0 = 1 := by
      have hne : g 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [h1 0]; exact one_ne_zero)
      have h := h2 0 0
      rw [add_zero] at h
      exact mul_left_cancel₀ hne (by rw [← h, mul_one])
    refine ⟨⟨fun t => ⟨g t, hmem t⟩, Subtype.ext h0, fun a b => Subtype.ext (h2 a b)⟩, ?_,
      fun t => rfl⟩
    exact Continuous.subtype_mk g.continuous hmem
  · rintro ⟨ψ, -, hψ⟩
    refine ⟨fun t => by rw [hψ, Circle.norm_coe], fun t x => ?_⟩
    rw [hψ, hψ, hψ, AddChar.map_add_eq_mul, Circle.coe_mul]

/-- `L^p(𝕋^∞)` has a Schauder basis (Mathlib) each of whose vectors is a continuous character. -/
def HasCharacterBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ b : SchauderBasis ℂ (Lp ℂ p haarInf),
    ∀ j, ∃ g : C(TorusInf, ℂ), IsCharacter g ∧ b.basis j = ContinuousMap.toLp p haarInf ℂ g

/-- The conjecture: for `1 < p < 2` and for `2 < p < ∞` the space `L^p(𝕋^∞)` has no Schauder basis
consisting of characters. -/
def PelczynskiConjecture : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], (1 < p ∧ p < 2) ∨ (2 < p ∧ p < ∞) → ¬ HasCharacterBasis p

theorem hasCharacterBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] (h1 : 1 < p) (h2 : p < ∞) :
    HasCharacterBasis p := by
  obtain ⟨e, he⟩ := full_basis
  obtain ⟨b, hb⟩ := he p h1 h2
  exact ⟨b, fun j => ⟨(e j).val, (e j).property, congrFun hb j⟩⟩

/-- For EVERY exponent covered by the conjecture, a Schauder basis of characters exists. -/
theorem hasCharacterBasis_of_conjecture_range (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : (1 < p ∧ p < 2) ∨ (2 < p ∧ p < ∞)) : HasCharacterBasis p := by
  rcases hp with h | h
  · exact hasCharacterBasis p h.1 (h.2.trans ENNReal.ofNat_lt_top)
  · exact hasCharacterBasis p (ENNReal.one_lt_two.trans h.1) h.2

/-- Formal negation of the conjecture. -/
theorem not_pelczynskiConjecture : ¬ PelczynskiConjecture := by
  intro h
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h3 : (1 < (3 : ℝ≥0∞) ∧ (3 : ℝ≥0∞) < 2) ∨ (2 < (3 : ℝ≥0∞) ∧ (3 : ℝ≥0∞) < ∞) :=
    .inr ⟨by norm_num, ENNReal.ofNat_lt_top⟩
  exact h 3 h3 (hasCharacterBasis_of_conjecture_range 3 h3)

end CharacterBasis
