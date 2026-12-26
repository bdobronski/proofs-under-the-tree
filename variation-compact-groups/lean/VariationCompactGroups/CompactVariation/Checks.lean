import VariationCompactGroups.CompactVariation.Sufficiency
import VariationCompactGroups.CompactVariation.Necessity

/-!
# Sanity lemmas for the positive part

* `aestronglyMeasurable_var`, `aestronglyMeasurable_varFin`: the function under the norm in `(∗)`
  is measurable, so `Bound` and `BoundFin` speak about the true `L^p` norm, not about the
  convention of `eLpNorm` for non-measurable functions;
* `klasyfikacja_A`: `Theorem_A_i` together with the unconditionally proved `theorem_A_ii` gives the
  equivalence `(∗) ⟺ max(2, p') < r`; so the two parts of the statements fit together;
* `theorem_A_i_okrag`, `theorem_B_i_Z5`: the assumptions on the group are not vacuous (the circle
  and `ℤ/5`, with Haar measure).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace CompactVariation

universe u

section Mierzalnosc

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G)

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
private theorem continuous_char (γ : PontryaginDual G) : Continuous fun x => (γ x : ℂ) :=
  continuous_subtypeVal.comp (map_continuous γ)

theorem aestronglyMeasurable_var (e : ℕ ≃ PontryaginDual G) (r : ℝ) (f : G → ℂ) :
    AEStronglyMeasurable (fun x => TorusVariation.rVar r fun N : ℕ => S μ e N f x) μ :=
  (TorusVariation.measurable_rVar r fun _ => (continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_char (e j))).measurable).aestronglyMeasurable

theorem aestronglyMeasurable_varFin {n : ℕ} (e : Fin n ≃ PontryaginDual G) (r : ℝ) (f : G → ℂ) :
    AEStronglyMeasurable (fun x => TorusVariation.rVar r fun N : Fin (n + 1) => Sfin μ e N f x) μ :=
  (TorusVariation.measurable_rVar r fun _ => (continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_char (e j))).measurable).aestronglyMeasurable

end Mierzalnosc

/-- The two parts of Theorem A together: on an infinite group some enumeration satisfies `(∗)` if
and only if `max(2, p') < r`. -/
theorem klasyfikacja_A (h : Theorem_A_i.{u}) (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G] [Infinite G] (μ : Measure G) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (p : ℝ≥0∞) (r : ℝ) (hp1 : 1 < p) (hp : p < ∞) (hr : 1 ≤ r) :
    (∃ (e : ℕ ≃ PontryaginDual G) (C : ℝ), Bound μ e p r C) ↔ max 2 (TorusVariation.conjExp p) < r := by
  constructor
  · rintro ⟨e, C, hB⟩
    by_contra hle
    exact theorem_A_ii.{u} G μ e p r hp1 hp hr (not_lt.1 hle) C hB
  · intro hr'
    obtain ⟨C, hC⟩ := h
    obtain ⟨e, he, -⟩ := hC G μ
    exact ⟨e, C p r, he p r ⟨hp1, hp, hr'⟩⟩

theorem admissible_2_3 : Admissible 2 3 := by
  refine ⟨by norm_num, ENNReal.ofNat_lt_top, max_lt (by norm_num) ?_⟩
  unfold TorusVariation.conjExp
  norm_num [ENNReal.toReal_ofNat]

/-! ## Examples of groups -/

theorem infinite_circle : Infinite Circle :=
  Infinite.of_injective _ (AddCircle.injective_toCircle (T := 1) one_ne_zero)

/-- The circle `S¹` as a multiplicative group. -/
theorem theorem_A_i_okrag (h : Theorem_A_i.{0}) :
    ∃ μ : Measure Circle, ∃ _ : IsProbabilityMeasure μ, μ.IsHaarMeasure ∧
      ∃ (C : ℝ) (e : ℕ ≃ PontryaginDual Circle), Bound μ e 2 3 C := by
  have := infinite_circle
  have hμ : IsProbabilityMeasure
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) :=
    ⟨by simpa using
      Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle))⟩
  obtain ⟨C, hC⟩ := h
  obtain ⟨e, he, -⟩ := hC Circle (Measure.haarMeasure ⊤)
  exact ⟨_, hμ, inferInstance, C 2 3, e, he 2 3 admissible_2_3⟩

/-- `ℤ/5` written multiplicatively, with the discrete topology. -/
def C5 : Type := Multiplicative (ZMod 5)

instance : CommGroup C5 := inferInstanceAs (CommGroup (Multiplicative (ZMod 5)))
instance : Finite C5 := inferInstanceAs (Finite (ZMod 5))
instance : TopologicalSpace C5 := ⊥
instance : DiscreteTopology C5 := ⟨rfl⟩
instance : MeasurableSpace C5 := borel _
instance : BorelSpace C5 := ⟨rfl⟩

theorem theorem_B_i_Z5 (h : Theorem_B_i.{0}) :
    ∃ μ : Measure C5, ∃ _ : IsProbabilityMeasure μ, μ.IsHaarMeasure ∧
      ∃ (C : ℝ) (e : Fin (Nat.card (PontryaginDual C5)) ≃ PontryaginDual C5),
        BoundFin μ e 2 3 C := by
  have hμ : IsProbabilityMeasure
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts C5)) :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts C5))⟩
  obtain ⟨C, hC⟩ := h
  obtain ⟨e, he⟩ := hC C5 (Measure.haarMeasure ⊤)
  exact ⟨_, hμ, inferInstance, C 2 3, e, he 2 3 admissible_2_3⟩

end CompactVariation

#check @CompactVariation.theorem_A_i_of
#check @CompactVariation.theorem_B_i_of
#print axioms CompactVariation.theorem_A_i_of
#print axioms CompactVariation.theorem_B_i_of
#print axioms CompactVariation.klasyfikacja_A
#print axioms CompactVariation.infinite_circle
#print axioms CompactVariation.theorem_A_i_okrag
#print axioms CompactVariation.theorem_B_i_Z5
#print axioms CompactVariation.aestronglyMeasurable_var
#print axioms CompactVariation.aestronglyMeasurable_varFin
