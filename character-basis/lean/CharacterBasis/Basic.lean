import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Module.Bases
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Finsupp.Lex
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Definitions and statements

The definitions behind the main theorems: Fourier coefficients (`coeff`), finite Fourier multipliers
(`multiplier`, `T`, `TInf`), Haar measure (`haarN`, `haarInf`), the characters (`charN`, `charInf`)
and `IsSchauderBasis`. The statements of the two main theorems are the propositions `Theorem_1_1`
and `Theorem_1_2`; they are proved in `CharacterBasis.Main`. The second half of the file checks
that the definitions mean what they should; in particular `isSchauderBasis_iff_mathlib` compares
`IsSchauderBasis` with Mathlib's `SchauderBasis`.

"The paper" is `character-basis.tex` in the parent directory of this Lean project.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-! ## General definitions: Fourier coefficient and finite multiplier -/

section General

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [IsProbabilityMeasure μ] in
private lemma integrable_mul_conj [IsFiniteMeasure μ] (χ : C(X, ℂ)) (f : Lp ℂ p μ) :
    Integrable (fun x => f x * conj (χ x)) μ :=
  ((Lp.memLp f).integrable Fact.out).mul_bdd (c := ‖χ‖)
    (by fun_prop) (.of_forall fun x => by simpa using χ.norm_coe_le_norm x)

omit [BorelSpace X] in
private lemma norm_integral_mul_conj_le (χ : C(X, ℂ)) (f : Lp ℂ p μ) :
    ‖∫ x, f x * conj (χ x) ∂μ‖ ≤ ‖χ‖ * ‖f‖ := by
  have hf : Integrable f μ := (Lp.memLp f).integrable Fact.out
  have h1 : ∫ x, ‖f x‖ ∂μ ≤ ‖f‖ := by
    rw [Lp.norm_def, integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le Fact.out
  calc ‖∫ x, f x * conj (χ x) ∂μ‖ ≤ ∫ x, ‖χ‖ * ‖f x‖ ∂μ := by
        refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (.of_forall fun x => ?_)
        rw [norm_mul, RCLike.norm_conj, mul_comm]
        gcongr
        exact χ.norm_coe_le_norm x
    _ = ‖χ‖ * ∫ x, ‖f x‖ ∂μ := integral_const_mul _ _
    _ ≤ ‖χ‖ * ‖f‖ := by gcongr

/-- Fourier coefficient with respect to the character `χ`: the bounded functional
`f ↦ ∫ f · conj χ dμ` on complex `L^p(μ)`. In the paper (Conventions):
`\hat f(y) = ∫ f \overline{χ_y}`. -/
def coeff (χ : C(X, ℂ)) : Lp ℂ p μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x * conj (χ x) ∂μ
      map_add' := fun f g => by
        rw [← integral_add (integrable_mul_conj μ p χ f) (integrable_mul_conj μ p χ g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    ‖χ‖ (norm_integral_mul_conj_le μ p χ)

variable {I : Type*} (χ : I → C(X, ℂ))

/-- The Fourier multiplier `T_A` with symbol `𝟏_A` for a FINITE set of frequencies `A`:
`T_A f = ∑_{y ∈ A} \hat f(y) χ_y`, as a bounded operator on all of `L^p(μ)`.
In the paper: `T_B` before Thm. 1.2 and the formula `T_F f = ∑_{y∈F} \hat f(y) χ_y` in the proof
of Thm. 1.1. -/
def multiplier (A : Finset I) : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  ∑ y ∈ A, (coeff μ p (χ y)).smulRight (ContinuousMap.toLp p μ ℂ (χ y))

end General

/-- The sequence `v₀, v₁, …` is a Schauder basis of the normed space `E`: every vector `f` has
exactly one expansion `f = ∑ aₗ vₗ`, convergent in norm IN THE FIXED ORDER, i.e.
`a₀ v₀ + … + a_{m-1} v_{m-1} → f` as `m → ∞` (unconditional convergence is not required). -/
def IsSchauderBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : ℕ → E) : Prop :=
  ∀ f : E, ∃! a : ℕ → ℂ, Tendsto (fun m => ∑ l ∈ Finset.range m, a l • v l) atTop (𝓝 f)

/-! ## The finite-dimensional torus and Theorem 1.2 -/

/-- Haar (probability) measure on `𝕋^n = (ℝ/ℤ)^n`: the product of `n` Lebesgue measures on
`ℝ/ℤ`. -/
def haarN (n : ℕ) : Measure (Fin n → UnitAddCircle) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

instance (n : ℕ) : IsProbabilityMeasure (haarN n) := by unfold haarN; infer_instance

/-- The character `χ_y(θ) = e^{2πi y·θ}` of the torus `𝕋^n`, `y ∈ ℤ^n` (see `charN_apply`). -/
def charN {n : ℕ} (y : Fin n → ℤ) : C(Fin n → UnitAddCircle, ℂ) := UnitAddTorus.mFourier y

/-- `T_A` on `L^p(𝕋^n)` for a finite `A ⊂ ℤ^n`. Its operator norm is `‖A‖_p` from the paper. -/
def T {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Finset (Fin n → ℤ)) :
    Lp ℂ p (haarN n) →L[ℂ] Lp ℂ p (haarN n) :=
  multiplier (haarN n) p charN A

/-- **Theorem 1.2** (`thm:sets`), the statement only. There exist constants `C_p`, depending only
on `p`, such that for all `n, N ≥ 1` there is a finite set `A` with
`[-N,N]^n ∩ ℤ^n ⊂ A ⊂ ℤ^n` and `‖A‖_p ≤ C_p` for every `1 < p < ∞`.
(`C` is chosen before `n, N`; `A` is chosen before `p`.) -/
def Theorem_1_2 : Prop :=
  ∃ C : ℝ≥0∞ → ℝ, ∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
    ∃ A : Finset (Fin n → ℤ),
      (∀ y : Fin n → ℤ, (∀ i, |y i| ≤ (N : ℤ)) → y ∈ A) ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ → ‖T p A‖ ≤ C p

/-! ## The infinite-dimensional torus and Theorem 1.1 -/

/-- Haar (probability) measure on `𝕋^∞ = (ℝ/ℤ)^ℕ`: the countable product of Lebesgue
measures. -/
def haarInf : Measure (ℕ → UnitAddCircle) :=
  Measure.infinitePi fun _ => AddCircle.haarAddCircle

instance : IsProbabilityMeasure haarInf := by unfold haarInf; infer_instance

/-- The character `χ_y(θ) = e^{2πi ∑_j y_j θ_j}` of the torus `𝕋^∞` for `y ∈ ℤ^(∞)`, i.e. for an
integer sequence with finite support (see `charInf_apply`). -/
def charInf (y : ℕ →₀ ℤ) : C(ℕ → UnitAddCircle, ℂ) where
  toFun x := ∏ j ∈ y.support, AddCircle.fourier (y j) (x j)
  continuous_toFun := by fun_prop

/-- The character `χ_y` as an element of `L^p(𝕋^∞)`. -/
def charInfLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (y : ℕ →₀ ℤ) : Lp ℂ p haarInf :=
  ContinuousMap.toLp p haarInf ℂ (charInf y)

/-- **Theorem 1.1** (`thm:basis`), the statement only. There is a single enumeration `e` of all
characters of `𝕋^∞` (a bijection of `ℕ` onto the whole dual group `ℤ^(∞)`) which is a Schauder
basis of `L^p(𝕋^∞)` for every `1 < p < ∞`. (`e` is chosen before `p`.) -/
def Theorem_1_1 : Prop :=
  ∃ e : ℕ ≃ (ℕ →₀ ℤ), ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
    IsSchauderBasis fun l => charInfLp p (e l)

/-! ## Sanity-check lemmas (proved): the definitions mean what they should -/

section Controls

/-- Sanity check: `coeff` is literally the integral `∫ f · conj χ`. -/
theorem coeff_apply {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (χ : C(X, ℂ)) (f : Lp ℂ p μ) : coeff μ p χ f = ∫ x, f x * conj (χ x) ∂μ := rfl

/-- Sanity check: `χ_y(θ) = exp(2πi ∑_j y_j θ_j)` on `𝕋^n`, `θ ∈ ℝ^n` modulo `ℤ^n`. -/
theorem charN_apply {n : ℕ} (y : Fin n → ℤ) (θ : Fin n → ℝ) :
    charN y (fun j => (θ j : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j, (y j : ℂ) * (θ j : ℂ)) := by
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

/-- Sanity check: `χ_y(θ) = exp(2πi ∑_j y_j θ_j)` on `𝕋^∞` (sum over the finite support
of `y`). -/
theorem charInf_apply (y : ℕ →₀ ℤ) (θ : ℕ → ℝ) :
    charInf y (fun j => (θ j : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j ∈ y.support, (y j : ℂ) * (θ j : ℂ)) := by
  simp only [charInf, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

/-- Sanity check: the measure `haarInf` is translation invariant; together with
`IsProbabilityMeasure haarInf` this determines the probability Haar measure on `𝕋^∞`. -/
theorem haarInf_map_add (t : ℕ → UnitAddCircle) : haarInf.map (fun x => t + x) = haarInf := by
  have h := Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (f := fun j x => t j + x) (fun j => measurable_const_add (t j))
  simp only [map_add_left_eq_self] at h
  exact h

lemma integral_fourier_mul_conj (m k : ℤ) :
    ∫ x : UnitAddCircle, AddCircle.fourier m x * conj (AddCircle.fourier k x)
      ∂AddCircle.haarAddCircle = if m = k then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := 1)) k m
  rw [ContinuousMap.inner_toLp] at h
  simpa only [eq_comm (a := k)] using h

/-- Sanity check: the characters of `𝕋^n` are orthonormal with respect to `haarN n`. -/
theorem integral_charN_mul_conj {n : ℕ} (y z : Fin n → ℤ) :
    ∫ x, charN y x * conj (charN z x) ∂haarN n = if y = z then 1 else 0 := by
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, map_prod,
    ← Finset.prod_mul_distrib, haarN]
  rw [integral_fintype_prod_eq_prod
    (fun i (x : UnitAddCircle) => AddCircle.fourier (y i) x * conj (AddCircle.fourier (z i) x))]
  simp only [integral_fourier_mul_conj, Finset.prod_ite_zero, funext_iff, Finset.mem_univ,
    true_imp_iff, Finset.prod_const_one]

lemma charInf_eq_prod (y : ℕ →₀ ℤ) {s : Finset ℕ} (hs : y.support ⊆ s)
    (x : ℕ → UnitAddCircle) : charInf y x = ∏ j ∈ s, AddCircle.fourier (y j) (x j) := by
  refine Finset.prod_subset hs fun j _ hj => ?_
  rw [Finsupp.notMem_support_iff.mp hj, AddCircle.fourier_zero]

/-- Sanity check: the characters of `𝕋^∞` are orthonormal with respect to `haarInf`. -/
theorem integral_charInf_mul_conj (y z : ℕ →₀ ℤ) :
    ∫ x, charInf y x * conj (charInf z x) ∂haarInf = if y = z then 1 else 0 := by
  classical
  set s := y.support ∪ z.support with hs
  let F : (s → UnitAddCircle) → ℂ := fun w => ∏ j : s,
    (AddCircle.fourier (y j) (w j) * conj (AddCircle.fourier (z j) (w j)))
  have h1 : ∀ x : ℕ → UnitAddCircle,
      charInf y x * conj (charInf z x) = F (s.restrict x) := by
    intro x
    rw [charInf_eq_prod y Finset.subset_union_left, charInf_eq_prod z Finset.subset_union_right,
      map_prod, ← Finset.prod_mul_distrib, ← hs, ← Finset.prod_coe_sort]
    rfl
  have hF : Continuous F := by fun_prop
  rw [haarInf, integral_congr_ae (.of_forall h1)]
  refine (integral_restrict_infinitePi _ hF.aestronglyMeasurable).trans ?_
  rw [integral_fintype_prod_eq_prod (fun (j : s) (x : UnitAddCircle) =>
    AddCircle.fourier (y j) x * conj (AddCircle.fourier (z j) x))]
  simp only [integral_fourier_mul_conj, Finset.prod_ite_zero, Finset.mem_univ,
    true_imp_iff, Finset.prod_const_one]
  congr 1
  refine propext ⟨fun h => Finsupp.ext fun j => ?_, fun h j => by rw [h]⟩
  by_cases hj : j ∈ s
  · exact h ⟨j, hj⟩
  · simp only [hs, Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hj
    rw [hj.1, hj.2]

/-- Sanity check: distinct `y ∈ ℤ^(∞)` give distinct characters. -/
theorem charInf_injective : Function.Injective charInf := by
  intro y z h
  by_contra hne
  have h1 := integral_charInf_mul_conj y z
  rw [h, integral_charInf_mul_conj z z, ite_eq_left rfl, ite_eq_right hne] at h1
  exact one_ne_zero h1

section GeneralControls

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] {I : Type*} (χ : I → C(X, ℂ))

lemma coeff_toLp (g h : C(X, ℂ)) :
    coeff μ p g (ContinuousMap.toLp p μ ℂ h) = ∫ x, h x * conj (g x) ∂μ := by
  rw [coeff_apply]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ h] with x hx
  rw [hx]

/-- Sanity check: `T_A f = ∑_{y∈A} \hat f(y) χ_y`. -/
theorem multiplier_apply (A : Finset I) (f : Lp ℂ p μ) :
    multiplier μ p χ A f = ∑ y ∈ A, coeff μ p (χ y) f • ContinuousMap.toLp p μ ℂ (χ y) := by
  simp [multiplier]

end GeneralControls

/-- Sanity check: on a character, `T_A χ_y = χ_y` for `y ∈ A` and `T_A χ_y = 0` for `y ∉ A`,
i.e. `T_A` has symbol `𝟏_A`. -/
theorem T_char {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Finset (Fin n → ℤ)) (y : Fin n → ℤ) :
    T p A (ContinuousMap.toLp p (haarN n) ℂ (charN y)) =
      if y ∈ A then ContinuousMap.toLp p (haarN n) ℂ (charN y) else 0 := by
  classical
  simp [T, multiplier_apply, coeff_toLp, integral_charN_mul_conj, ite_smul]

/-- Sanity check: `‖T_A‖ ≤ C` on `L^p(𝕋^n)`, `p < ∞`, if and only if the inequality
`‖T_A f‖ ≤ C ‖f‖` holds for trigonometric polynomials (as in Conventions). -/
theorem norm_T_le_iff {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (A : Finset (Fin n → ℤ))
    {C : ℝ} (hC : 0 ≤ C) :
    ‖T p A‖ ≤ C ↔ ∀ f ∈ Submodule.span ℂ
      (Set.range fun y : Fin n → ℤ => ContinuousMap.toLp p (haarN n) ℂ (charN y)),
      ‖T p A f‖ ≤ C * ‖f‖ := by
  have hd : (Submodule.span ℂ (Set.range fun y : Fin n → ℤ =>
      ContinuousMap.toLp p (haarN n) ℂ (charN y))).topologicalClosure = ⊤ := by
    simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
      Function.comp_def, charN] using
      (ContinuousMap.toLp_denseRange ℂ (haarN n) ℂ hp).topologicalClosure_map_submodule
        UnitAddTorus.span_mFourier_closure_eq_top
  refine ⟨fun h f _ => (T p A).le_of_opNorm_le h f, fun h => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  have hcl : IsClosed {f : Lp ℂ p (haarN n) | ‖T p A f‖ ≤ C * ‖f‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hf : f ∈ (Submodule.span ℂ (Set.range fun y : Fin n → ℤ =>
      ContinuousMap.toLp p (haarN n) ℂ (charN y))).topologicalClosure := hd ▸ Submodule.mem_top
  exact closure_minimal (fun g hg => h g hg) hcl hf

private lemma hasSum_conditional_iff {E : Type*} [NormedAddCommGroup E] (g : ℕ → E) (f : E) :
    HasSum g f (SummationFilter.conditional ℕ) ↔
      Tendsto (fun m => ∑ l ∈ Finset.range m, g l) atTop (𝓝 f) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  rfl

/-- Sanity check: a Schauder basis in the sense of Mathlib is a basis in the sense of
`IsSchauderBasis` (in any normed space). -/
theorem isSchauderBasis_of_mathlib {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : SchauderBasis ℂ E) : IsSchauderBasis b.basis := by
  intro f
  refine ⟨fun l => b.coord l f, (hasSum_conditional_iff _ _).1 (b.expansion f), fun a ha => ?_⟩
  funext l
  have h1 := ((b.coord l).continuous.tendsto f).comp ha
  refine (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [eventually_gt_atTop l] with m hm
  simp [b.ortho, Pi.single_apply, hm]

/-- Sanity check: the coefficients of an expansion in characters are the Fourier coefficients. -/
theorem coeff_of_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ℕ ≃ (ℕ →₀ ℤ)) (f : Lp ℂ p haarInf)
    (a : ℕ → ℂ)
    (ha : Tendsto (fun m => ∑ l ∈ Finset.range m, a l • charInfLp p (e l)) atTop (𝓝 f)) (l : ℕ) :
    a l = coeff haarInf p (charInf (e l)) f := by
  have h1 := ((coeff haarInf p (charInf (e l))).continuous.tendsto f).comp ha
  refine (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [eventually_gt_atTop l] with m hm
  simp [charInfLp, coeff_toLp, integral_charInf_mul_conj, hm]

/-- Sanity check: for the characters of `𝕋^∞` in any enumeration, `IsSchauderBasis` is equivalent
to the existence of a Schauder basis in the sense of Mathlib (`SchauderBasis`) with the same
vectors. -/
theorem isSchauderBasis_iff_mathlib (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ℕ ≃ (ℕ →₀ ℤ)) :
    (IsSchauderBasis fun l => charInfLp p (e l)) ↔
      ∃ b : SchauderBasis ℂ (Lp ℂ p haarInf), b.basis = fun l => charInfLp p (e l) := by
  refine ⟨fun h => ⟨⟨fun l => charInfLp p (e l), fun l => coeff haarInf p (charInf (e l)),
    fun i j => ?_, fun f => ?_⟩, rfl⟩, ?_⟩
  · simp [charInfLp, coeff_toLp, integral_charInf_mul_conj, Pi.single_apply, eq_comm]
  · obtain ⟨a, ha, -⟩ := h f
    refine (hasSum_conditional_iff _ _).2 ?_
    simpa only [← coeff_of_tendsto p e f a ha] using ha
  · rintro ⟨b, hb⟩
    exact hb ▸ isSchauderBasis_of_mathlib b

end Controls

end CharacterBasis
