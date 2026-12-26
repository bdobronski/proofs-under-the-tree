import CharacterBasisGroups.Assembly

/-!
# Checks of the statement of Theorem 1.1

* `partialSum_eq_multiplier`: the partial sums of the expansion in the basis are given by the
  operator `CharacterBasis.multiplier`, whose norm is bounded in `Theorem_1_1`.
* `theorem_1_1_torus`: the assumptions on the group are satisfied by `𝕋^∞`, written
  multiplicatively; here `Theorem_1_1` is a hypothesis.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace CharacterBasisGroups

section

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The coefficients of an expansion which converges in `L^p` are the Fourier coefficients. -/
theorem coeff_of_tendsto (hs : CharSystem μ (chi : Additive (PontryaginDual G) → G → ℂ))
    (e : ℕ ≃ PontryaginDual G) (f : Lp ℂ p μ) (a : ℕ → ℂ)
    (ha : Tendsto (fun k => ∑ l ∈ Finset.range k, a l • charGLp μ p (e l)) atTop (𝓝 f)) (l : ℕ) :
    a l = CharacterBasis.coeff μ p (charG (e l)) f := by
  classical
  have h1 := ((CharacterBasis.coeff μ p (charG (e l))).continuous.tendsto f).comp ha
  refine (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [eventually_gt_atTop l] with k hk
  simp [coeff_charGLp p hs, hk]

/-- The partial sum operator of the basis `(χ_{e 0}, χ_{e 1}, …)` is `CharacterBasis.multiplier` for
the set `{e 0, …, e (k-1)}`. -/
theorem partialSum_eq_multiplier
    (hs : CharSystem μ (chi : Additive (PontryaginDual G) → G → ℂ))
    (e : ℕ ≃ PontryaginDual G) (f : Lp ℂ p μ) (a : ℕ → ℂ)
    (ha : Tendsto (fun k => ∑ l ∈ Finset.range k, a l • charGLp μ p (e l)) atTop (𝓝 f)) (k : ℕ) :
    ∑ l ∈ Finset.range k, a l • charGLp μ p (e l) =
      CharacterBasis.multiplier μ p charG ((Finset.range k).map e.toEmbedding) f := by
  rw [CharacterBasis.multiplier_apply, Finset.sum_map]
  exact Finset.sum_congr rfl fun l _ => by
    rw [coeff_of_tendsto p hs e f a ha l]
    rfl

end

/-- `𝕋^∞ = (ℝ/ℤ)^ℕ`, written multiplicatively. -/
def TorusInf : Type := Multiplicative (ℕ → UnitAddCircle)

namespace TorusInf

instance : CommGroup TorusInf := inferInstanceAs (CommGroup (Multiplicative (ℕ → UnitAddCircle)))
instance : TopologicalSpace TorusInf := inferInstanceAs (TopologicalSpace (ℕ → UnitAddCircle))
instance : IsTopologicalGroup TorusInf :=
  inferInstanceAs (IsTopologicalGroup (Multiplicative (ℕ → UnitAddCircle)))
instance : CompactSpace TorusInf := inferInstanceAs (CompactSpace (ℕ → UnitAddCircle))
instance : TopologicalSpace.MetrizableSpace TorusInf :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (ℕ → UnitAddCircle))
instance : Infinite TorusInf := inferInstanceAs (Infinite (ℕ → UnitAddCircle))
instance : MeasurableSpace TorusInf := borel _
instance : BorelSpace TorusInf := ⟨rfl⟩

/-- A Haar probability measure on `𝕋^∞` exists. -/
theorem exists_haar : ∃ μ : Measure TorusInf, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ :=
  ⟨Measure.haarMeasure ⊤, inferInstance, ⟨by
    simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts TorusInf))⟩⟩

end TorusInf

/-- The statement is not vacuous: Theorem 1.1 applies to `𝕋^∞` with its Haar probability measure. -/
theorem theorem_1_1_torus (h : Theorem_1_1.{0}) : ∃ μ : Measure TorusInf,
    ∃ _ : IsProbabilityMeasure μ, μ.IsHaarMeasure ∧ ∃ (K : ℝ≥0∞ → ℝ) (e : ℕ ≃ PontryaginDual TorusInf),
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
        CharacterBasis.IsSchauderBasis (fun l => charGLp μ p (e l)) ∧
        ∀ k : ℕ, ‖CharacterBasis.multiplier μ p charG ((Finset.range k).map e.toEmbedding)‖ ≤ K p := by
  obtain ⟨μ, h1, h2⟩ := TorusInf.exists_haar
  obtain ⟨K, hK⟩ := h
  obtain ⟨e, he⟩ := (hK TorusInf μ).1 inferInstance
  exact ⟨μ, h2, h1, K, e, he⟩

end CharacterBasisGroups
