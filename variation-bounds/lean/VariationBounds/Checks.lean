import MaximalInequality.Checks
import VariationBounds.Main
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Checks of the statements

* `rVar_one_eq`: for `r = 1` the variation `rVar` is Mathlib's `eVariationOn` on the whole set;
* `inv_add_inv_conjExp`: `1/p + 1/p' = 1`;
* `aestronglyMeasurable_var`: the function under the norm in (1.1) is measurable, so `¬ Holds` does not
  come from the convention `eLpNorm = ∞` for nonmeasurable functions;
* `carlesonHunt_of_variational`: the hypothesis of part (i) implies the Carleson–Hunt theorem;
* `theorem_1_1_ii_unfolded`: part (ii) written out.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace VariationBounds

open CharacterBasis MaximalInequality

/-- For `r = 1` this is the total variation from Mathlib. -/
theorem rVar_one_eq {I : Type*} [LinearOrder I] (z : I → ℂ) :
    rVar 1 z = eVariationOn z Set.univ := by
  have he : ∀ x y : ℂ, ‖x - y‖ₑ = edist x y := fun x y => by
    rw [edist_dist, dist_eq_norm, ofReal_norm]
  refine le_antisymm (rVar_le_of fun u hu n => ?_) ?_
  · simp only [ENNReal.rpow_one, div_one, he]
    exact eVariationOn.sum_le hu fun _ => Set.mem_univ _
  · refine iSup_le fun q => ?_
    have h := sum_le_rVar one_pos z q.2.2.1 q.1
    simp only [ENNReal.rpow_one, div_one, he] at h
    exact h

/-- `p' = p/(p-1)` is the conjugate exponent. -/
theorem inv_add_inv_conjExp {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) :
    1 / p.toReal + 1 / conjExp p = 1 := by
  have h := Burkholder.one_lt_toReal hp1 hp.ne
  rw [conjExp]
  field_simp
  ring

/-- The function `θ ↦ V^r(S_N f(θ))` is measurable for all `f`, `e`, `r`. -/
theorem aestronglyMeasurable_var (e : ℕ ≃ (ℕ →₀ ℤ)) (r : ℝ) (f : (ℕ → UnitAddCircle) → ℂ) :
    AEStronglyMeasurable (fun θ => rVar r fun N : ℕ => S e N f θ) haarInf :=
  (measurable_rVar r fun N => (continuous_S e N f).measurable).aestronglyMeasurable

/-- The variational Carleson theorem implies the Carleson–Hunt theorem:
`sup_n |S_n f| ≤ |\hat f(0)| + V^r`. -/
theorem carlesonHunt_of_variational (h : VariationalCarleson) : CarlesonHunt := by
  intro p hp1 hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 < p.toReal := Burkholder.one_lt_toReal hp1 hp.ne
  have hP0 : 0 < p.toReal := by linarith
  -- `r` larger than `2` and than `p'`
  obtain ⟨r, hr⟩ : ∃ r, r = max 2 (conjExp p) + 1 := ⟨_, rfl⟩
  have hr2 : 2 < r := by rw [hr]; linarith [le_max_left 2 (conjExp p)]
  have hrp : conjExp p < r := by rw [hr]; linarith [le_max_right 2 (conjExp p)]
  have hr0 : 0 < r := by linarith
  have hpr : ENNReal.ofReal (r / (r - 1)) < p := by
    rw [← ENNReal.ofReal_toReal hp.ne]
    refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ?_
    rw [conjExp, div_lt_iff₀ (by linarith)] at hrp
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨C, hC⟩ := h p r hr2 hpr hp
  refine ⟨1 + max C 0, fun f hf => ?_⟩
  have hsm : Measurable fun x => ⨆ n : ℕ, ‖circleSum f n x‖ₑ :=
    .iSup fun n => (continuous_circleSum f n).measurable.eNorm
  have hvm : Measurable fun x => rVar r fun n : ℕ => circleSum f n x :=
    measurable_rVar r fun n => (continuous_circleSum f n).measurable
  have h1 := hC f hf
  rw [eLpNorm_eq_nrm hp0 hp.ne hvm.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne hf.aestronglyMeasurable] at h1
  rw [eLpNorm_eq_nrm hp0 hp.ne hsm.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne hf.aestronglyMeasurable]
  simp only [eNorm_eq_self] at h1 ⊢
  obtain ⟨N, hN⟩ : ∃ N, N = nrm p.toReal AddCircle.haarAddCircle fun x => ‖f x‖ₑ := ⟨_, rfl⟩
  rw [← hN] at h1 ⊢
  -- `|S_0 f| ≤ ‖f‖_p`
  have h0 : ∀ x, ‖circleSum f 0 x‖ₑ ≤ N := by
    intro x
    have e1 : circleSum f 0 x = AddCircle.fourierCoeff f 0 := by simp [circleSum]
    have h2 : ‖AddCircle.fourierCoeff f 0‖ₑ ≤ ∫⁻ t, ‖f t‖ₑ ∂AddCircle.haarAddCircle := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
      simp
    have h3 := eLpNorm'_le_eLpNorm'_of_exponent_le (f := f) one_pos hP1.le
      AddCircle.haarAddCircle hf.aestronglyMeasurable
    simp only [eLpNorm'_eq_lintegral_eNorm, ENNReal.rpow_one, one_div, inv_one] at h3
    rw [e1, hN, nrm, one_div]
    exact h2.trans h3
  have hconst : nrm p.toReal (AddCircle.haarAddCircle : Measure UnitAddCircle) (fun _ => N) = N := by
    rw [nrm, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
      mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
  calc _ ≤ nrm p.toReal AddCircle.haarAddCircle
        (fun x => N + rVar r fun n : ℕ => circleSum f n x) := by
        refine nrm_mono hP0.le (.of_forall fun x => iSup_le fun n => ?_)
        have e2 : circleSum f n x = circleSum f 0 x + (circleSum f n x - circleSum f 0 x) := by ring
        rw [e2]
        exact (eNorm_add_le _ _).trans (add_le_add (h0 x)
          (enorm_sub_le_rVar hr0 (fun n : ℕ => circleSum f n x) (Nat.zero_le n)))
    _ ≤ _ := nrm_add_le hP1.le aemeasurable_const hvm.aemeasurable
    _ ≤ N + ENNReal.ofReal (max C 0) * N := by
        rw [hconst]
        exact add_le_add le_rfl (h1.trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C 0)) le_rfl))
    _ = _ := by
        rw [ENNReal.ofReal_add zero_le_one (le_max_right _ _), ENNReal.ofReal_one, add_mul, one_mul]

/-- Part (ii) written out: for every enumeration and every constant `C` there is `f ∈ L^p` violating
the estimate. -/
theorem theorem_1_1_ii_unfolded (e : ℕ ≃ (ℕ →₀ ℤ)) (p : ℝ≥0∞) (r : ℝ) (hp1 : 1 < p) (hp : p < ∞)
    (hr : 1 ≤ r) (h : r ≤ 2 ∨ r < p.toReal / (p.toReal - 1)) (C : ℝ) :
    ∃ f : (ℕ → UnitAddCircle) → ℂ, MemLp f p haarInf ∧
      ENNReal.ofReal C * eLpNorm f p haarInf <
        eLpNorm (fun θ => rVar r fun N : ℕ => S e N f θ) p haarInf := by
  by_contra hno
  push Not at hno
  exact theorem_1_1_ii e p r hp1 hp hr h ⟨C, hno⟩

end VariationBounds

#print VariationBounds.VariationalCarleson
#print VariationBounds.rVar
#print VariationBounds.Holds
#print VariationBounds.Theorem_1_1_i
#print VariationBounds.Theorem_1_1_ii
#check @VariationBounds.theorem_1_1_i
#check @VariationBounds.theorem_1_1_ii
#check @VariationBounds.lepingleTheorem
#print axioms VariationBounds.rVar_one_eq
#print axioms VariationBounds.inv_add_inv_conjExp
#print axioms VariationBounds.aestronglyMeasurable_var
#print axioms VariationBounds.carlesonHunt_of_variational
#print axioms VariationBounds.theorem_1_1_ii_unfolded
#print axioms VariationBounds.theorem_1_1_i
#print axioms VariationBounds.theorem_1_1_ii
