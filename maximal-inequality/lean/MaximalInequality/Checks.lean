import CharacterBasis.Characters
import MaximalInequality.Conditional

/-!
# Checks of the statement

* `partialSum_ae_eq`: `S` is almost everywhere the partial sum operator `CharacterBasis.partialSum`;
* `circleSum_fourier`: `circleSum` truncates to the frequencies `|k| ≤ n`;
* `every_character`: the enumeration `enum0` runs through all continuous characters of `𝕋^ℕ`;
* `theorem_1_1_unfolded`: the content of Theorem 1.1 written out.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace MaximalInequality

open CharacterBasis

/-- The partial sum `S_N f` is almost everywhere equal to the operator from `character-basis`. -/
theorem partialSum_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (e : ℕ ≃ (ℕ →₀ ℤ)) (N : ℕ)
    {f : (ℕ → UnitAddCircle) → ℂ} (hf : MemLp f p haarInf) :
    partialSum p e N (hf.toLp f) =ᵐ[haarInf] S e N f := by
  have hc : ∀ y, coeff haarInf p (charInf y) (hf.toLp f) = fcoeff f y := fun y => by
    rw [coeff_apply, fcoeff]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have e1 : partialSum p e N (hf.toLp f) = ContinuousMap.toLp p haarInf ℂ
      (∑ l ∈ Finset.range N, fcoeff f (e l) • charInf (e l)) := by
    rw [partialSum_apply]
    simp only [hc, charInfLp, map_sum, map_smul]
  rw [e1]
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) haarInf
    (∑ l ∈ Finset.range N, fcoeff f (e l) • charInf (e l))] with θ hθ
  rw [hθ, S]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- `S_n` on a character of the circle: truncation to `|k| ≤ n`. -/
theorem circleSum_fourier (k : ℤ) (n : ℕ) (x : UnitAddCircle) :
    circleSum (AddCircle.fourier k) n x = if |k| ≤ n then AddCircle.fourier k x else 0 := by
  have h : ∀ j : ℤ, AddCircle.fourierCoeff (AddCircle.fourier k : UnitAddCircle → ℂ) j =
      if k = j then 1 else 0 := by
    intro j
    have h1 := orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := 1)) j k
    rw [ContinuousMap.inner_toLp] at h1
    rw [AddCircle.fourierCoeff]
    refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) (h1.trans ?_)
    · simp only [AddCircle.fourier_neg, smul_eq_mul, mul_comm]
    · simp only [eq_comm]
  simp only [circleSum, h, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  refine if_congr ?_ rfl rfl
  rw [Finset.mem_Icc, abs_le]

/-- The enumeration `enum0` lists all continuous characters of `𝕋^ℕ`, each exactly once. -/
theorem every_character (g : C(ℕ → UnitAddCircle, ℂ)) (hg : CharacterBasis.IsCharacter g) :
    ∃! l : ℕ, charInf (enum0 l) = g := by
  obtain ⟨y, hy, huniq⟩ := CharacterBasis.character_existsUnique g hg
  refine ⟨enum0.symm y, by simp only [Equiv.apply_symm_apply, hy], fun l hl => ?_⟩
  rw [← huniq _ hl, Equiv.symm_apply_apply]

/-- Theorem 1.1 with its content written out, assuming `CarlesonHunt`. -/
theorem theorem_1_1_unfolded (hCH : CarlesonHunt) :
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
  theorem_1_1_of_carlesonHunt hCH

end MaximalInequality

#print MaximalInequality.CarlesonHunt
#print MaximalInequality.Theorem_1_1
#check @MaximalInequality.theorem_1_1_of_carlesonHunt
#print axioms MaximalInequality.partialSum_ae_eq
#print axioms MaximalInequality.circleSum_fourier
#print axioms MaximalInequality.every_character
#print axioms MaximalInequality.theorem_1_1_unfolded
