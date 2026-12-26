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
# A Schauder basis of characters in `L^p(𝕋^∞)`

Paper: `character-basis` (in the same repository).

MAIN RESULTS. In this file Theorems 1.1 and 1.2 are proved CONDITIONALLY, under TWO explicit
assumptions from the literature, which are hypotheses of the theorems (not axioms) and are NOT
proved in this file: `TorusBasis.RieszTheorem` (M. Riesz) and `TorusBasis.BurkholderTheorem`
(Burkholder, constant signs). Each says that the corresponding constant exists for every
`1 < p < ∞`; nothing is assumed for `p = 1` and `p = ∞`. The third fact cited in the paper,
`TorusBasis.KhintchineTheorem` (Kahane–Khintchine for `ℓ²`), is PROVED here:
`TorusBasis.khintchineTheorem`. Intermediate lemmas still have it as an explicit hypothesis; the
versions of the main theorems with three hypotheses are `TorusBasis.theorem_1_1_of_khintchine`
and `TorusBasis.theorem_1_2_of_khintchine`.
* Theorem 1.1 (`thm:basis`): statement `TorusBasis.Theorem_1_1`, proof `TorusBasis.theorem_1_1`;
  the version "Theorem 1.2 and M. Riesz imply Theorem 1.1": `TorusBasis.basis_of_sets`. Sections
  `InfiniteTorus` and `ProofOfTheoremBasis`.
* Theorem 1.2 (`thm:sets`): statement `TorusBasis.Theorem_1_2`, proof `TorusBasis.theorem_1_2`.
  Section `ProofOfTheoremSets`.
* Quantitative version of Theorem 1.2 for fixed `p`, with the constant `1 + 12 ρ b_{p'} b_p³`:
  `TorusBasis.Construction.norm_T_A_le`; for `p = 2` without hypotheses:
  `TorusBasis.Construction.norm_T_A_two`.

PROVED:
* sanity checks (section `Controls`) verifying that the definitions mean what they should;
* Lemma 2.1 (`lem:MZ`, Marcinkiewicz–Zygmund), section `MarcinkiewiczZygmund`:
  `TorusBasis.marcinkiewicz_zygmund`;
* the arithmetic core of Lemma 2.3 (`lem:lex`), section `LexArithmetic`:
  `TorusBasis.sign_sum_mul_lexVec` and `TorusBasis.toLex_nonneg_iff_sum_mul_lexVec_nonneg`.
* Section 3 of the paper (section `Tree`): Lemma 3.2 (`lem:comb`),
  `TorusBasis.Construction.mem_A_iff_mem_H`, for arbitrary data of the construction (structure
  `TorusBasis.Construction n N`), and the existence of such data for all `n, N ≥ 1`,
  `TorusBasis.Construction.exists_construction`. Together, unconditionally:
  `TorusBasis.Construction.exists_construction_spec`.
* the identity of Lemma 2.3, `P_w g = χ_w P_0(χ_{-w} g)`: `TorusBasis.lexProj_eq_mul_lexProj_zero`.
* Lemma 4.2 (`lem:shells`), section `Scales`: the decomposition `T_A = ∑ D̃_m T_{H_m} D_m + ℛ`,
  `TorusBasis.Construction.T_A_eq`, and `‖ℛ‖ ≤ 1`, `TorusBasis.Construction.norm_remainder_le`,
  together with the properties (a), (b), (c) of the symbols.
* `Φ_l` is convolution with a product of Fejér kernels, which is a symmetric probability density:
  `TorusBasis.Construction.mult_phi_eq_conv`, `TorusBasis.fejerN_nonneg`, `TorusBasis.fejerN_neg`,
  `TorusBasis.integral_fejerN`.
* the parts of the proof of Proposition 5.1 independent of the assumptions from the literature,
  section `MainEstimate`: formula (5.1), `TorusBasis.Construction.Hc_eq`; the martingale of step 2,
  `TorusBasis.condExp_tailProc` and `TorusBasis.mdiff_tailProc`; the decomposition into walls of
  step 3, `TorusBasis.Construction.exists_wall_decomposition`.

PROVED CONDITIONALLY, under the explicit assumption `TorusBasis.RieszBound p ρ` (M. Riesz's
one-dimensional theorem on the projection onto the frequencies `≥ 0`; from the literature, NOT
proved in this file), section `RieszLex`:
* the estimate `‖P_w‖ ≤ ρ` of Lemma 2.3: `TorusBasis.norm_lexProj_le` (trigonometric polynomials)
  and `TorusBasis.exists_lexProjLp` (an operator on all of `L^p(𝕋^n)`).

PROVED CONDITIONALLY, under TWO explicit assumptions from the literature, section `SquareFunction`:
`TorusBasis.BurkholderBound p c` (Burkholder's theorem for real martingales and constant signs;
NOT proved in this file) and `TorusBasis.KhintchineBound p A` (the Kahane–Khintchine inequality
for `ℓ²`):
* Lemma 2.2 (`lem:BG`): `TorusBasis.square_function` and `TorusBasis.square_function_finite`, with
  the constant `TorusBasis.bBG p c A`.

PROVED CONDITIONALLY, under THREE explicit assumptions from the literature
(`TorusBasis.RieszBound p ρ`, `TorusBasis.BurkholderBound p c`,
`TorusBasis.KhintchineBound p A`), section `MainProof`:
* Proposition 5.1 (`prop:main`): `TorusBasis.proposition_5_1 : TorusBasis.Proposition_5_1`, with the
  constant `TorusBasis.vMain p ρ c A = 4 ρ b²`. For `p = 2` without hypotheses:
  `TorusBasis.proposition_5_1_two`.

PROVED CONDITIONALLY, under `TorusBasis.BurkholderBound` and `TorusBasis.KhintchineBound` (without
`TorusBasis.RieszBound`), section `ScalesSquare`: Lemma 4.1 (`lem:scales`):
* the first inequality, assumptions for `p`: `TorusBasis.Construction.square_function_D_le`;
* the second inequality, assumptions for `p'`: `TorusBasis.Construction.norm_sum_D_le`.
For `p = 2` without hypotheses: `TorusBasis.Construction.scales_two`.

PROVED UNCONDITIONALLY: the Kahane–Khintchine inequality for Hilbert spaces,
`TorusBasis.kahane_khintchine`, and the existence of `A` in `KhintchineBound p A`,
`TorusBasis.exists_khintchineBound`. Lemmas 2.2 and 4.1 and Proposition 5.1 have `KhintchineBound`
as a hypothesis; the proof is substituted only in `TorusBasis.theorem_1_1` and
`TorusBasis.theorem_1_2` (via `TorusBasis.khintchineTheorem`).

CHECK OF THE ASSUMPTIONS at `p = 2` (section `AssumptionsAtTwo`): `TorusBasis.rieszBound_two`,
`TorusBasis.burkholderBound_two`, `TorusBasis.khintchineBound_two`, all with the constant `1`. This
tests the definitions at one point; it is not a proof of the assumptions for other `p`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusBasis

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

/-- The Fourier coefficient with respect to the character `χ`: the bounded functional
`f ↦ ∫ f · conj χ dμ` on the complex space `L^p(μ)`. In the paper (Conventions):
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
In the paper: `T_B` before Theorem 1.2 and the formula `T_F f = ∑_{y∈F} \hat f(y) χ_y` in the proof
of Theorem 1.1. -/
def multiplier (A : Finset I) : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  ∑ y ∈ A, (coeff μ p (χ y)).smulRight (ContinuousMap.toLp p μ ℂ (χ y))

end General

/-- A sequence `v₀, v₁, …` is a Schauder basis of a normed space `E`: every vector `f` has exactly
one expansion `f = ∑ aₗ vₗ`, convergent in norm IN THE GIVEN ORDER, that is,
`a₀ v₀ + … + a_{m-1} v_{m-1} → f` as `m → ∞` (no unconditional convergence is required). -/
def IsSchauderBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : ℕ → E) : Prop :=
  ∀ f : E, ∃! a : ℕ → ℂ, Tendsto (fun m => ∑ l ∈ Finset.range m, a l • v l) atTop (𝓝 f)

/-! ## The finite-dimensional torus and Theorem 1.2 -/

/-- The Haar (probability) measure on `𝕋^n = (ℝ/ℤ)^n`: the product of `n` Lebesgue measures on
`ℝ/ℤ`. -/
def haarN (n : ℕ) : Measure (Fin n → UnitAddCircle) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

instance (n : ℕ) : IsProbabilityMeasure (haarN n) := by unfold haarN; infer_instance

/-- The character `χ_y(θ) = e^{2πi y·θ}` of the torus `𝕋^n`, `y ∈ ℤ^n` (see `charN_apply`). -/
def charN {n : ℕ} (y : Fin n → ℤ) : C(Fin n → UnitAddCircle, ℂ) := UnitAddTorus.mFourier y

/-- `T_A` on `L^p(𝕋^n)` for a finite `A ⊂ ℤ^n`. Its operator norm is `‖A‖_p` of the paper. -/
def T {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Finset (Fin n → ℤ)) :
    Lp ℂ p (haarN n) →L[ℂ] Lp ℂ p (haarN n) :=
  multiplier (haarN n) p charN A

/-- **Theorem 1.2** (`thm:sets`), the statement only. There are constants `C_p`, depending only on
`p`, such that for all `n, N ≥ 1` there is a finite set `A` with
`[-N,N]^n ∩ ℤ^n ⊂ A ⊂ ℤ^n` and `‖A‖_p ≤ C_p` for every `1 < p < ∞`.
(`C` is chosen before `n, N`; `A` is chosen before `p`.) -/
def Theorem_1_2 : Prop :=
  ∃ C : ℝ≥0∞ → ℝ, ∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
    ∃ A : Finset (Fin n → ℤ),
      (∀ y : Fin n → ℤ, (∀ i, |y i| ≤ (N : ℤ)) → y ∈ A) ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ → ‖T p A‖ ≤ C p

/-! ## The infinite-dimensional torus and Theorem 1.1 -/

/-- The Haar (probability) measure on `𝕋^∞ = (ℝ/ℤ)^ℕ`: the countable product of Lebesgue
measures. -/
def haarInf : Measure (ℕ → UnitAddCircle) :=
  Measure.infinitePi fun _ => AddCircle.haarAddCircle

instance : IsProbabilityMeasure haarInf := by unfold haarInf; infer_instance

/-- The character `χ_y(θ) = e^{2πi ∑_j y_j θ_j}` of the torus `𝕋^∞` for `y ∈ ℤ^(∞)`, that is, for
an integer sequence with finite support (see `charInf_apply`). -/
def charInf (y : ℕ →₀ ℤ) : C(ℕ → UnitAddCircle, ℂ) where
  toFun x := ∏ j ∈ y.support, AddCircle.fourier (y j) (x j)
  continuous_toFun := by fun_prop

/-- The character `χ_y` as an element of `L^p(𝕋^∞)`. -/
def charInfLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (y : ℕ →₀ ℤ) : Lp ℂ p haarInf :=
  ContinuousMap.toLp p haarInf ℂ (charInf y)

/-- **Theorem 1.1** (`thm:basis`), the statement only. There is one enumeration `e` of all
characters of `𝕋^∞` (a bijection of `ℕ` with the whole dual group `ℤ^(∞)`) which is a Schauder
basis of `L^p(𝕋^∞)` for every `1 < p < ∞`. (`e` is chosen before `p`.) -/
def Theorem_1_1 : Prop :=
  ∃ e : ℕ ≃ (ℕ →₀ ℤ), ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
    IsSchauderBasis fun l => charInfLp p (e l)

/-! ## Sanity checks (proved): the definitions mean what they should -/

section Controls

/-- Check: `coeff` is literally the integral `∫ f · conj χ`. -/
theorem coeff_apply {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (χ : C(X, ℂ)) (f : Lp ℂ p μ) : coeff μ p χ f = ∫ x, f x * conj (χ x) ∂μ := rfl

/-- Check: `χ_y(θ) = exp(2πi ∑_j y_j θ_j)` on `𝕋^n`, `θ ∈ ℝ^n` modulo `ℤ^n`. -/
theorem charN_apply {n : ℕ} (y : Fin n → ℤ) (θ : Fin n → ℝ) :
    charN y (fun j => (θ j : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j, (y j : ℂ) * (θ j : ℂ)) := by
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

/-- Check: `χ_y(θ) = exp(2πi ∑_j y_j θ_j)` on `𝕋^∞` (sum over the finite support of `y`). -/
theorem charInf_apply (y : ℕ →₀ ℤ) (θ : ℕ → ℝ) :
    charInf y (fun j => (θ j : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j ∈ y.support, (y j : ℂ) * (θ j : ℂ)) := by
  simp only [charInf, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

/-- Check: the measure `haarInf` is translation invariant; together with
`IsProbabilityMeasure haarInf` this determines the Haar probability measure on `𝕋^∞`. -/
theorem haarInf_map_add (t : ℕ → UnitAddCircle) : haarInf.map (fun x => t + x) = haarInf := by
  have h := Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (f := fun j x => t j + x) (fun j => measurable_const_add (t j))
  simp only [map_add_left_eq_self] at h
  exact h

private lemma integral_fourier_mul_conj (m k : ℤ) :
    ∫ x : UnitAddCircle, AddCircle.fourier m x * conj (AddCircle.fourier k x)
      ∂AddCircle.haarAddCircle = if m = k then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := 1)) k m
  rw [ContinuousMap.inner_toLp] at h
  simpa only [eq_comm (a := k)] using h

/-- Check: the characters of `𝕋^n` are orthonormal with respect to `haarN n`. -/
theorem integral_charN_mul_conj {n : ℕ} (y z : Fin n → ℤ) :
    ∫ x, charN y x * conj (charN z x) ∂haarN n = if y = z then 1 else 0 := by
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, map_prod,
    ← Finset.prod_mul_distrib, haarN]
  rw [integral_fintype_prod_eq_prod
    (fun i (x : UnitAddCircle) => AddCircle.fourier (y i) x * conj (AddCircle.fourier (z i) x))]
  simp only [integral_fourier_mul_conj, Finset.prod_ite_zero, funext_iff, Finset.mem_univ,
    true_imp_iff, Finset.prod_const_one]

private lemma charInf_eq_prod (y : ℕ →₀ ℤ) {s : Finset ℕ} (hs : y.support ⊆ s)
    (x : ℕ → UnitAddCircle) : charInf y x = ∏ j ∈ s, AddCircle.fourier (y j) (x j) := by
  refine Finset.prod_subset hs fun j _ hj => ?_
  rw [Finsupp.notMem_support_iff.mp hj, AddCircle.fourier_zero]

/-- Check: the characters of `𝕋^∞` are orthonormal with respect to `haarInf`. -/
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

/-- Check: different `y ∈ ℤ^(∞)` give different characters. -/
theorem charInf_injective : Function.Injective charInf := by
  intro y z h
  by_contra hne
  have h1 := integral_charInf_mul_conj y z
  rw [h, integral_charInf_mul_conj z z, ite_eq_left rfl, ite_eq_right hne] at h1
  exact one_ne_zero h1

section GeneralControls

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] {I : Type*} (χ : I → C(X, ℂ))

private lemma coeff_toLp (g h : C(X, ℂ)) :
    coeff μ p g (ContinuousMap.toLp p μ ℂ h) = ∫ x, h x * conj (g x) ∂μ := by
  rw [coeff_apply]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ h] with x hx
  rw [hx]

/-- Check: `T_A f = ∑_{y∈A} \hat f(y) χ_y`. -/
theorem multiplier_apply (A : Finset I) (f : Lp ℂ p μ) :
    multiplier μ p χ A f = ∑ y ∈ A, coeff μ p (χ y) f • ContinuousMap.toLp p μ ℂ (χ y) := by
  simp [multiplier]

end GeneralControls

/-- Check: on a character, `T_A χ_y = χ_y` for `y ∈ A` and `T_A χ_y = 0` for `y ∉ A`,
that is, `T_A` has symbol `𝟏_A`. -/
theorem T_char {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Finset (Fin n → ℤ)) (y : Fin n → ℤ) :
    T p A (ContinuousMap.toLp p (haarN n) ℂ (charN y)) =
      if y ∈ A then ContinuousMap.toLp p (haarN n) ℂ (charN y) else 0 := by
  classical
  simp [T, multiplier_apply, coeff_toLp, integral_charN_mul_conj, ite_smul]

/-- Check: `‖T_A‖ ≤ C` on `L^p(𝕋^n)`, `p < ∞`, if and only if the inequality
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

/-- Check: a Schauder basis in the sense of Mathlib is a basis in the sense of `IsSchauderBasis`
(in any normed space). -/
theorem isSchauderBasis_of_mathlib {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : SchauderBasis ℂ E) : IsSchauderBasis b.basis := by
  intro f
  refine ⟨fun l => b.coord l f, (hasSum_conditional_iff _ _).1 (b.expansion f), fun a ha => ?_⟩
  funext l
  have h1 := ((b.coord l).continuous.tendsto f).comp ha
  refine (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [eventually_gt_atTop l] with m hm
  simp [b.ortho, Pi.single_apply, hm]

/-- Check: the coefficients of an expansion in characters are Fourier coefficients. -/
theorem coeff_of_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ℕ ≃ (ℕ →₀ ℤ)) (f : Lp ℂ p haarInf)
    (a : ℕ → ℂ)
    (ha : Tendsto (fun m => ∑ l ∈ Finset.range m, a l • charInfLp p (e l)) atTop (𝓝 f)) (l : ℕ) :
    a l = coeff haarInf p (charInf (e l)) f := by
  have h1 := ((coeff haarInf p (charInf (e l))).continuous.tendsto f).comp ha
  refine (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [eventually_gt_atTop l] with m hm
  simp [charInfLp, coeff_toLp, integral_charInf_mul_conj, hm]

/-- Check: for the characters of `𝕋^∞` in any enumeration, `IsSchauderBasis` is equivalent to the
existence of a Schauder basis in the sense of Mathlib (`SchauderBasis`) with the same vectors. -/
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

/-! ## The arithmetic core of Lemma 2.3 (`lem:lex`)

In the proof of Lemma 2.3 a polynomial with spectrum in `[-K,K]^n` is restricted to lines of
direction `v = (q^{n-1}, …, q, 1)`, `q = 2K+1`. This needs an arithmetic fact: for `|y| ≤ K` the
number `y·v` has the sign of the first nonzero coordinate of `y`, so `y ≥_lex 0 ⟺ y·v ≥ 0`. -/

section LexArithmetic

/-- The vector `v = (q^{n-1}, …, q, 1) ∈ ℤ^n`, where `q = 2K+1`, from the proof of Lemma 2.3.
In the paper `v_l = q^{n-l}` for `l = 1, …, n`; here the coordinates are numbered from `0`,
hence the exponent `n - 1 - l`. -/
def lexVec (K n : ℕ) : Fin n → ℤ := fun l => (2 * (K : ℤ) + 1) ^ (n - 1 - (l : ℕ))

private lemma sum_mul_lexVec_succ (K n : ℕ) (y : Fin (n + 1) → ℤ) :
    ∑ l, y l * lexVec K (n + 1) l =
      y 0 * (2 * (K : ℤ) + 1) ^ n + ∑ l : Fin n, y l.succ * lexVec K n l := by
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [lexVec, Fin.val_succ]
  congr 2
  omega

/-- Estimate of the sum: `2 |y·v| ≤ q^n - 1` for `|y| ≤ K`. Applied to the coordinates after the
`i`-th one, it replaces the inequality `|∑_{l>i} y_l q^{n-l}| ≤ K (q^{n-i}-1)/(q-1) < q^{n-i}` of
the paper. -/
private lemma two_mul_abs_sum_mul_lexVec_le (K : ℕ) : ∀ (n : ℕ) (y : Fin n → ℤ),
    (∀ l, |y l| ≤ (K : ℤ)) → 2 * |∑ l, y l * lexVec K n l| ≤ (2 * (K : ℤ) + 1) ^ n - 1
  | 0, y, _ => by simp
  | n + 1, y, hy => by
    have ih := two_mul_abs_sum_mul_lexVec_le K n (fun l => y l.succ) fun l => hy l.succ
    have hq : (0 : ℤ) < (2 * (K : ℤ) + 1) ^ n := by positivity
    rw [sum_mul_lexVec_succ]
    have h1 := abs_add_le (y 0 * (2 * (K : ℤ) + 1) ^ n) (∑ l : Fin n, y l.succ * lexVec K n l)
    rw [abs_mul, abs_of_pos hq] at h1
    have h2 := mul_le_mul_of_nonneg_right (hy 0) hq.le
    rw [pow_succ]
    linarith

/-- **Arithmetic core of Lemma 2.3, (i).** Let `|y_l| ≤ K` for all `l` and let `y_i` be the first
nonzero coordinate of `y`. Then `y·v` has the sign of `y_i`, and since `y_i ≠ 0`, also
`y·v ≠ 0`. -/
theorem sign_sum_mul_lexVec (K : ℕ) : ∀ {n : ℕ} (y : Fin n → ℤ) (i : Fin n),
    (∀ l, |y l| ≤ (K : ℤ)) → (∀ j < i, y j = 0) → y i ≠ 0 →
    ∑ l, y l * lexVec K n l ≠ 0 ∧ Int.sign (∑ l, y l * lexVec K n l) = Int.sign (y i)
  | 0, _, i, _, _, _ => i.elim0
  | n + 1, y, i, hy, h0, hi => by
    rw [sum_mul_lexVec_succ]
    have hq : (0 : ℤ) < (2 * (K : ℤ) + 1) ^ n := by positivity
    induction i using Fin.cases with
    | zero =>
      have ht := two_mul_abs_sum_mul_lexVec_le K n (fun l => y l.succ) fun l => hy l.succ
      have hlt : |∑ l : Fin n, y l.succ * lexVec K n l| < (2 * (K : ℤ) + 1) ^ n := by
        linarith [abs_nonneg (∑ l : Fin n, y l.succ * lexVec K n l)]
      obtain ⟨hl, hu⟩ := abs_lt.mp hlt
      rcases lt_or_gt_of_ne hi with hneg | hpos
      · have h1 : y 0 * (2 * (K : ℤ) + 1) ^ n ≤ -1 * (2 * (K : ℤ) + 1) ^ n :=
          mul_le_mul_of_nonneg_right (by omega) hq.le
        have h2 : y 0 * (2 * (K : ℤ) + 1) ^ n + ∑ l : Fin n, y l.succ * lexVec K n l < 0 := by
          linarith
        exact ⟨h2.ne, by rw [Int.sign_eq_neg_one_of_neg h2, Int.sign_eq_neg_one_of_neg hneg]⟩
      · have h1 : 1 * (2 * (K : ℤ) + 1) ^ n ≤ y 0 * (2 * (K : ℤ) + 1) ^ n :=
          mul_le_mul_of_nonneg_right (by omega) hq.le
        have h2 : 0 < y 0 * (2 * (K : ℤ) + 1) ^ n + ∑ l : Fin n, y l.succ * lexVec K n l := by
          linarith
        exact ⟨h2.ne', by rw [Int.sign_eq_one_of_pos h2, Int.sign_eq_one_of_pos hpos]⟩
    | succ i =>
      rw [h0 0 (Fin.succ_pos i), zero_mul, zero_add]
      exact sign_sum_mul_lexVec K (fun l => y l.succ) i (fun l => hy l.succ)
        (fun j hj => h0 j.succ (Fin.succ_lt_succ_iff.mpr hj)) hi

/-- Check: in Mathlib's lexicographic order on `ℤ^n` the FIRST coordinate is the most significant,
as in the paper: `y >_lex 0` means that the first nonzero coordinate of `y` is positive. -/
theorem toLex_pos_iff {n : ℕ} (y : Fin n → ℤ) :
    toLex (0 : Fin n → ℤ) < toLex y ↔ ∃ i, (∀ j < i, y j = 0) ∧ 0 < y i := by
  change (∃ i, (∀ j, j < i → (0 : ℤ) = y j) ∧ (0 : ℤ) < y i) ↔ _
  simp only [eq_comm (a := (0 : ℤ))]

private lemma exists_first_ne_zero {n : ℕ} {y : Fin n → ℤ} (hy : y ≠ 0) :
    ∃ i, (∀ j < i, y j = 0) ∧ y i ≠ 0 := by
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | y i ≠ 0} (Function.ne_iff.mp hy)
  exact ⟨i, fun j hj => not_not.mp fun h => hmin j h hj, hi⟩

/-- **Arithmetic core of Lemma 2.3, (ii).** For `|y| ≤ K` (also for `y = 0`):
`y ≥_lex 0` if and only if `y·v ≥ 0`. -/
theorem toLex_nonneg_iff_sum_mul_lexVec_nonneg (K : ℕ) {n : ℕ} (y : Fin n → ℤ)
    (hy : ∀ l, |y l| ≤ (K : ℤ)) :
    toLex y ≥ toLex (0 : Fin n → ℤ) ↔ ∑ l, y l * lexVec K n l ≥ 0 := by
  rcases eq_or_ne y 0 with rfl | hne
  · simp
  obtain ⟨i, h0, hi⟩ := exists_first_ne_zero hne
  obtain ⟨-, hs⟩ := sign_sum_mul_lexVec K y i hy h0 hi
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · rw [Int.sign_eq_neg_one_of_neg hneg, Int.sign_eq_neg_one_iff_neg] at hs
    have hlt : toLex y < toLex (0 : Fin n → ℤ) := ⟨i, h0, hneg⟩
    exact iff_of_false (not_le_of_gt hlt) (not_le_of_gt hs)
  · rw [Int.sign_eq_one_of_pos hpos, Int.sign_eq_one_iff_pos] at hs
    exact iff_of_true ((toLex_pos_iff y).mpr ⟨i, h0, hpos⟩).le hs.le

end LexArithmetic

/-! ## The construction of Section 3 and Lemma 3.2 (`lem:comb`)

Lemma 3.2 is proved here for ARBITRARY data satisfying the conditions of the construction of
Section 3, collected in the structure `Construction n N` (`Construction.mem_A_iff_mem_H`). Such data
exist for all `n, N ≥ 1` (`Construction.exists_construction`), so the lemma is not vacuous; the
combined version without assumptions on the data is `Construction.exists_construction_spec`.

The sequence `(c_1, …, c_k)` of the paper is the list `[c_1, …, c_k] : List ℤ`. Coordinates of
points and lists are numbered from `0`, so `x_{i+1}` of the paper is `x ⟨i, _⟩`. Nodes are numbered
from `1` to `L`, as in the paper. -/

section Tree

/-- Nodes of the tree: the root `∅` is a node, and a node `c` of length less than `n - 1` has the
children `(c, j)`, `|j| ≤ M_c`. (`M` is a function on all sequences, but outside the nodes its
values are irrelevant.) -/
inductive IsNode (n : ℕ) (M : List ℤ → ℕ) : List ℤ → Prop
  | root : IsNode n M []
  | child {c : List ℤ} {j : ℤ} : IsNode n M c → c.length + 1 < n → |j| ≤ (M c : ℤ) →
      IsNode n M (c ++ [j])

/-- `Precedes a b`: in the depth-first traversal of the tree `a` is visited before `b`. In the words
of the paper ("first a node, then the subtrees of its children `(c,j)`, taken in decreasing order
of `j`"):
* either `b` is a proper descendant of `a` (a node comes before its subtree);
* or for some common ancestor `d` and `j > j'` the node `a` lies in the subtree of the child
  `(d, j)`, and `b` in the subtree of the child `(d, j')`.
Here `p <+: q` means "`p` is a prefix of `q`", that is, `q` lies in the subtree of `p`. -/
def Precedes (a b : List ℤ) : Prop :=
  (a <+: b ∧ a ≠ b) ∨ ∃ (d : List ℤ) (j j' : ℤ), j' < j ∧ d ++ [j] <+: a ∧ d ++ [j'] <+: b

/-- The data of the construction of Section 3 for fixed `n, N`: the numbers `M_c`, an enumeration
`c_1, …, c_L` of all nodes in depth-first order, the numbers `R_m`, and the conditions (3.1), in
which `r_m = M_{c_m}`. The values `c m`, `R m` for `m` outside `{1, …, L}` are irrelevant. -/
structure Construction (n N : ℕ) where
  /-- The numbers `M_c`. -/
  M : List ℤ → ℕ
  /-- The number of nodes. -/
  L : ℕ
  /-- The enumeration of the nodes `c_1, …, c_L`. -/
  c : ℕ → List ℤ
  /-- The numbers `R_1, …, R_L`. -/
  R : ℕ → ℕ
  /-- `c_1, …, c_L` are all the nodes, each exactly once. -/
  enum : Set.BijOn c (Set.Icc 1 L) {a | IsNode n M a}
  /-- The nodes are numbered in depth-first order. -/
  dfs : ∀ m m', 1 ≤ m → m < m' → m' ≤ L → Precedes (c m) (c m')
  /-- (3.1): `r_1 = N`. -/
  r_one : M (c 1) = N
  /-- (3.1): `R_m ≥ 2^m · 16 n r_m (2 r_m + 1)^n` for `1 ≤ m ≤ L`. -/
  R_ge : ∀ m, 1 ≤ m → m ≤ L → 2 ^ m * (16 * n * M (c m) * (2 * M (c m) + 1) ^ n) ≤ R m
  /-- (3.1): `r_{m+1} = R_m`. For `m = L` there is no node `c_{L+1}`, so the condition concerns
`m < L`. -/
  r_succ : ∀ m, 1 ≤ m → m < L → M (c (m + 1)) = R m

/-- `|x| = max_i |x_i|` for `x ∈ ℤ^n` (Conventions). -/
def absMax {n : ℕ} (x : Fin n → ℤ) : ℕ := Finset.univ.sup fun i => (x i).natAbs

/-- The initial part `x_{≤ i} = (x_1, …, x_i)` of a point `x ∈ ℤ^n`, as a sequence
(Conventions). -/
def pre {n : ℕ} (x : Fin n → ℤ) (i : ℕ) : List ℤ := (List.ofFn x).take i

namespace Construction

variable {n N : ℕ} (D : Construction n N)

/-- `r_m = M_{c_m}` for `m ≥ 1` and `r_0 = -1`, as in Lemma 3.2. -/
def r (m : ℕ) : ℤ := if m = 0 then -1 else D.M (D.c m)

/-- (3.2): `A = {x ∈ ℤ^n : |x_{i+1}| ≤ M_{x_{≤ i}} for i = 0, …, n-1}`. -/
def A : Set (Fin n → ℤ) :=
  {x | ∀ (i : ℕ) (hi : i < n), |x ⟨i, hi⟩| ≤ (D.M (pre x i) : ℤ)}

/-- (3.3): for `c = c_m` of length `k` the set `H_m` is the union of
`{x : ∃ 1 ≤ i ≤ k, x_{<i} = c_{<i}, -M_{c_{<i}} ≤ x_i < c_i}` and
`{x : x_{≤k} = c, |x_{k+1}| ≤ r_m}`.
(`i` of the paper is `i + 1` here. The conditions `i < n` and `k < n` are needed only to write down
a coordinate; for a node `c` they always hold, since `k ≤ n - 1`.) -/
def H (m : ℕ) : Set (Fin n → ℤ) :=
  {x | ∃ (i : ℕ) (hi : i < (D.c m).length) (hn : i < n),
      pre x i = (D.c m).take i ∧
      -(D.M ((D.c m).take i) : ℤ) ≤ x ⟨i, hn⟩ ∧ x ⟨i, hn⟩ < (D.c m)[i]} ∪
  {x | pre x (D.c m).length = D.c m ∧
      ∃ hk : (D.c m).length < n, |x ⟨(D.c m).length, hk⟩| ≤ D.r m}

private lemma take_of_append_prefix {d a : List ℤ} {j : ℤ} (h : d ++ [j] <+: a) :
    a.take d.length = d ∧ a[d.length]? = some j := by
  obtain ⟨t, rfl⟩ := h
  simp

private lemma take_pre (x : Fin n → ℤ) {i j : ℕ} (h : j ≤ i) : (pre x i).take j = pre x j := by
  simp [pre, List.take_take, h]

private lemma length_pre (x : Fin n → ℤ) {i : ℕ} (h : i ≤ n) : (pre x i).length = i := by
  simp [pre, h]

private lemma getElem?_pre (x : Fin n → ℤ) {i t : ℕ} (h : t < i) (ht : t < n) :
    (pre x i)[t]? = some (x ⟨t, ht⟩) := by
  simp [pre, h, ht]

private lemma pre_succ (x : Fin n → ℤ) {i : ℕ} (h : i < n) :
    pre x (i + 1) = pre x i ++ [x ⟨i, h⟩] := by
  simp [pre, List.take_add_one, h]

private lemma abs_le_absMax (x : Fin n → ℤ) (i : Fin n) : |x i| ≤ (absMax x : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)

private lemma exists_abs_eq_absMax (hn : 1 ≤ n) (x : Fin n → ℤ) :
    ∃ i, |x i| = (absMax x : ℤ) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    fun i => (x i).natAbs
  exact ⟨i, by rw [Int.abs_eq_natAbs, absMax, hi]⟩

/-- A node has length at most `n - 1`, and its coordinates satisfy `|c_{i+1}| ≤ M_{c_{≤ i}}`. -/
private lemma isNode_spec {M : List ℤ → ℕ} (hn : 1 ≤ n) {a : List ℤ} (h : IsNode n M a) :
    a.length < n ∧ ∀ (i : ℕ) (hi : i < a.length), |a[i]| ≤ (M (a.take i) : ℤ) := by
  induction h with
  | root => exact ⟨hn, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @child c j _ hlen hj ih =>
    refine ⟨by simpa using hlen, fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi : i < c.length + 1)) with h | rfl
    · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
      exact ih.2 i h
    · simpa using hj

/-- "The conditions with smaller indices guarantee that `x_{≤ i}` is a node" (comment after
(3.2)). -/
private lemma isNode_pre {M : List ℤ → ℕ} (x : Fin n → ℤ) : ∀ {i : ℕ}, i < n →
    (∀ (t : ℕ) (_ : t < i) (ht : t < n), |x ⟨t, ht⟩| ≤ (M (pre x t) : ℤ)) → IsNode n M (pre x i)
  | 0, _, _ => by simpa [pre] using IsNode.root
  | i + 1, hi, h => by
    rw [pre_succ x (Nat.lt_of_succ_lt hi)]
    refine .child (isNode_pre x (Nat.lt_of_succ_lt hi) fun t ht => h t (Nat.lt_succ_of_lt ht)) ?_
      (h i (Nat.lt_succ_self i) _)
    rwa [length_pre x (Nat.lt_of_succ_lt hi).le]

/-- `N ≤ r_m` and `r_m < R_m`; in the paper: "to every node `c` we attach an integer `M_c ≥ N`"
and "the sequence `(r_m)` is increasing". -/
private lemma N_le_and_lt_R (hn : 1 ≤ n) (hN : 1 ≤ N) : ∀ m, 1 ≤ m → m ≤ D.L →
    N ≤ D.M (D.c m) ∧ D.M (D.c m) < D.R m := by
  have key : ∀ m, 1 ≤ m → m ≤ D.L → N ≤ D.M (D.c m) → D.M (D.c m) < D.R m := by
    intro m h1 hL h
    refine lt_of_lt_of_le ?_ (D.R_ge m h1 hL)
    have hpos : 0 < D.M (D.c m) := by omega
    have e1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have e2 : 1 ≤ (2 * D.M (D.c m) + 1) ^ n := Nat.one_le_pow _ _ (by omega)
    calc D.M (D.c m) < 16 * D.M (D.c m) := by omega
      _ ≤ 16 * n * D.M (D.c m) := by nlinarith
      _ ≤ 16 * n * D.M (D.c m) * (2 * D.M (D.c m) + 1) ^ n := Nat.le_mul_of_pos_right _ e2
      _ ≤ _ := Nat.le_mul_of_pos_left _ e1
  intro m h1
  induction m, h1 using Nat.le_induction with
  | base => exact fun hL => ⟨D.r_one.ge, key 1 le_rfl hL D.r_one.ge⟩
  | succ m h1 ih =>
    intro hL
    obtain ⟨a, b⟩ := ih (by omega)
    have h : N ≤ D.M (D.c (m + 1)) := by rw [D.r_succ m h1 (by omega)]; omega
    exact ⟨h, key _ (by omega) hL h⟩

/-- `R_m ≤ r_{m'}` for `m < m'`. -/
private lemma R_le_M (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) : ∀ m', m < m' → m' ≤ D.L →
    D.R m ≤ D.M (D.c m') := by
  intro m' h
  induction m', (show m + 1 ≤ m' from h) using Nat.le_induction with
  | base => exact fun hL => (D.r_succ m h1 (by omega)).ge
  | succ m' h' ih =>
    intro hL
    rw [D.r_succ m' (by omega) (by omega)]
    exact (ih h' (by omega)).trans (D.N_le_and_lt_R hn hN m' (by omega) (by omega)).2.le

/-- The sequence `(r_m)` is strictly increasing (paper: "The sequence `(r_m)` is increasing"). -/
theorem M_lt_M (hn : 1 ≤ n) (hN : 1 ≤ N) {m m' : ℕ} (h1 : 1 ≤ m) (h : m < m') (hL : m' ≤ D.L) :
    D.M (D.c m) < D.M (D.c m') :=
  (D.N_le_and_lt_R hn hN m h1 (by omega)).2.trans_le (D.R_le_M hn hN h1 m' h hL)

private lemma exists_index {a : List ℤ} (h : IsNode n D.M a) :
    ∃ m, 1 ≤ m ∧ m ≤ D.L ∧ D.c m = a := by
  obtain ⟨m, hm, e⟩ := D.enum.surjOn h
  exact ⟨m, hm.1, hm.2, e⟩

/-- **Lemma 3.2** (`lem:comb`), for arbitrary data of the construction of Section 3 (their existence
is `Construction.exists_construction`). Let `r_0 = -1` and `1 ≤ m ≤ L`. If `r_{m-1} < |x| < R_m`,
then `x ∈ A` if and only if `x ∈ H_m`. -/
theorem mem_A_iff_mem_H (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L)
    (x : Fin n → ℤ) (hlo : D.r (m - 1) < (absMax x : ℤ)) (hhi : absMax x < D.R m) :
    x ∈ D.A ↔ x ∈ D.H m := by
  have hcm : IsNode n D.M (D.c m) := D.enum.mapsTo ⟨h1, hL⟩
  obtain ⟨hk, hc⟩ := isNode_spec hn hcm
  have hr : D.r m = D.M (D.c m) := by simp [r, Nat.one_le_iff_ne_zero.mp h1]
  constructor
  · -- `x ∈ A ⟹ x ∈ H_m`
    intro hx
    obtain ⟨⟨i, hi⟩, hmax⟩ := exists_abs_eq_absMax hn x
    -- the node `x_{≤ i}` has an index `m' ≥ m`
    obtain ⟨m', h1', hL', hm'⟩ := D.exists_index (isNode_pre x hi fun t _ ht => hx t ht)
    have hmm : m ≤ m' := by
      by_contra hlt
      push Not at hlt
      have hle : D.M (D.c m') ≤ D.M (D.c (m - 1)) := by
        rcases eq_or_lt_of_le (show m' ≤ m - 1 by omega) with e | e
        · rw [e]
        · exact (D.M_lt_M hn hN h1' e (by omega)).le
      have h2 := hx i hi
      rw [hmax, ← hm'] at h2
      simp only [r, show m - 1 ≠ 0 by omega, ite_false] at hlo
      omega
    -- `x_{≤ i}` lies in the subtree of `c_m` or later
    have hcases : D.c m <+: pre x i ∨ ∃ (d : List ℤ) (j j' : ℤ), j' < j ∧
        d ++ [j] <+: D.c m ∧ d ++ [j'] <+: pre x i := by
      rcases eq_or_lt_of_le hmm with e | e
      · exact .inl (by rw [← hm', e])
      · rcases D.dfs m m' h1 e hL' with h | h
        · exact .inl (hm' ▸ h.1)
        · exact .inr (hm' ▸ h)
    rcases hcases with h | ⟨d, j, j', hj, h, h'⟩
    · right
      have hki : (D.c m).length ≤ i := by simpa [length_pre x hi.le] using h.length_le
      have e : pre x (D.c m).length = D.c m := by
        rw [← take_pre x hki]; exact (List.prefix_iff_eq_take.mp h).symm
      refine ⟨e, hk, ?_⟩
      have h2 := hx _ hk
      rwa [e, ← hr] at h2
    · left
      obtain ⟨e1, e2⟩ := take_of_append_prefix h
      obtain ⟨e1', e2'⟩ := take_of_append_prefix h'
      have hdi : d.length < i := by
        have := h'.length_le
        rw [length_pre x hi.le] at this
        simpa using this
      have hdn : d.length < n := hdi.trans hi
      obtain ⟨hdk, e3⟩ := List.getElem?_eq_some_iff.mp e2
      rw [getElem?_pre x hdi hdn, Option.some_inj] at e2'
      rw [take_pre x hdi.le] at e1'
      refine ⟨d.length, hdk, hdn, by rw [e1, e1'], ?_, by rw [e3, e2']; exact hj⟩
      have h2 := hx _ hdn
      rw [e1'] at h2
      rw [e1]
      exact (abs_le.mp h2).1
  · -- `x ∈ H_m ⟹ x ∈ A`
    intro hx i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      -- `x_{≤ i}` is a node; let `m'` be its index
      obtain ⟨m', h1', hL', hm'⟩ := D.exists_index (isNode_pre x hi fun t ht htn => ih t ht htn)
      rcases lt_trichotomy m' m with hlt | rfl | hgt
      · -- `x_{≤ i}` is visited before `c_m`
        have hprec := D.dfs m' m h1' hlt hL
        rw [hm'] at hprec
        rcases hprec with ⟨hp, hne⟩ | ⟨d, j, j', hj, h, h'⟩
        · -- `c_m` is a proper descendant of `x_{≤ i}`
          have e : (D.c m).take i = pre x i := by
            have := List.prefix_iff_eq_take.mp hp
            rwa [length_pre x hi.le, eq_comm] at this
          have hik : i < (D.c m).length := by
            refine lt_of_le_of_ne (by simpa [length_pre x hi.le] using hp.length_le) fun h => hne ?_
            rw [← e, h, List.take_length]
          have hci := hc i hik
          rw [e] at hci
          rcases hx with ⟨i₀, hi₀, hn₀, e₀, hlow, hup⟩ | ⟨e₀, -, -⟩
          · rcases lt_trichotomy i i₀ with h | rfl | h
            · have h2 := congrArg (fun l : List ℤ => l[i]?) e₀
              simp only [getElem?_pre x h hi, List.getElem?_take, h, ite_true,
                List.getElem?_eq_getElem hik, Option.some_inj] at h2
              rwa [h2]
            · rw [e] at hlow
              exact abs_le.mpr ⟨hlow, hup.le.trans (abs_le.mp hci).2⟩
            · exfalso
              have h2 := congrArg (fun l : List ℤ => l[i₀]?) e
              simp only [getElem?_pre x h hn₀, List.getElem?_take, h, ite_true,
                List.getElem?_eq_getElem hi₀, Option.some_inj] at h2
              omega
          · have h2 := congrArg (fun l : List ℤ => l[i]?) e₀
            simp only [getElem?_pre x hik hi, List.getElem?_eq_getElem hik,
              Option.some_inj] at h2
            rwa [h2]
        · -- the first difference gives `x > c`, while `x ∈ H_m` requires `x < c` or no difference
          exfalso
          obtain ⟨e1, e2⟩ := take_of_append_prefix h
          obtain ⟨e1', e2'⟩ := take_of_append_prefix h'
          have hdi : d.length < i := by
            have := h.length_le
            rw [length_pre x hi.le] at this
            simpa using this
          have hdn : d.length < n := hdi.trans hi
          obtain ⟨hdk, e3⟩ := List.getElem?_eq_some_iff.mp e2'
          rw [getElem?_pre x hdi hdn, Option.some_inj] at e2
          rw [take_pre x hdi.le] at e1
          rcases hx with ⟨i₀, hi₀, hn₀, e₀, -, hup⟩ | ⟨e₀, -, -⟩
          · rcases lt_trichotomy d.length i₀ with h | rfl | h
            · have h2 := congrArg (fun l : List ℤ => l[d.length]?) e₀
              simp only [getElem?_pre x h hdn, List.getElem?_take, h, ite_true, e2',
                Option.some_inj] at h2
              omega
            · omega
            · have h2 := congrArg (fun l : List ℤ => l[i₀]?) (e1.trans e1'.symm)
              simp only [getElem?_pre x h hn₀, List.getElem?_take, h, ite_true,
                List.getElem?_eq_getElem hi₀, Option.some_inj] at h2
              omega
          · have h2 := congrArg (fun l : List ℤ => l[d.length]?) e₀
            simp only [getElem?_pre x hdk hdn, e2', Option.some_inj] at h2
            omega
      · -- `x_{≤ i} = c_m`
        have hki : (D.c m').length = i := by rw [hm', length_pre x hi.le]
        rcases hx with ⟨i₀, hi₀, hn₀, e₀, -, hup⟩ | ⟨-, hk', hle⟩
        · exfalso
          have h2 := congrArg (fun l : List ℤ => l[i₀]?) hm'
          simp only [getElem?_pre x (hki ▸ hi₀) hn₀, List.getElem?_eq_getElem hi₀,
            Option.some_inj] at h2
          omega
        · subst hki
          rwa [← hm', ← hr]
      · -- the index of `x_{≤ i}` is greater than `m`, so `M_{x_{≤ i}} ≥ R_m > |x|`
        have h2 := D.R_le_M hn hN h1 m' hgt hL'
        rw [hm'] at h2
        have h3 := abs_le_absMax x ⟨i, hi⟩
        omega

/-! ### Sanity checks: statements of the paper which are NOT fields of `Construction` -/

/-- Check: `Precedes` is Mathlib's lexicographic order of lists with the order of the coordinates
reversed (larger `j` earlier, a prefix before its extensions). -/
theorem precedes_iff_lex (a b : List ℤ) : Precedes a b ↔ List.Lex (fun i j => j < i) a b := by
  constructor
  · rintro (⟨⟨t, rfl⟩, hne⟩ | ⟨d, j, j', hj, ⟨s, rfl⟩, ⟨t, rfl⟩⟩)
    · have ht : t ≠ [] := fun h => hne (by simp [h])
      obtain ⟨u, v, rfl⟩ := List.exists_cons_of_ne_nil ht
      induction a with
      | nil => exact .nil
      | cons w a ih => exact .cons (ih (by simp))
    · simp only [List.append_assoc]
      induction d with
      | nil => exact .rel hj
      | cons w d ih => exact .cons ih
  · intro h
    induction h with
    | @nil u v => exact .inl ⟨List.nil_prefix, by simp⟩
    | @cons w a b _ ih =>
      rcases ih with ⟨h, hne⟩ | ⟨d, j, j', hj, h, h'⟩
      · exact .inl ⟨(List.prefix_cons_inj w).mpr h, by simpa using hne⟩
      · exact .inr ⟨w :: d, j, j', hj, (List.prefix_cons_inj w).mpr h,
          (List.prefix_cons_inj w).mpr h'⟩
    | @rel u a v b h => exact .inr ⟨[], u, v, h, by simp, by simp⟩

/-- Check: `c_1 = ∅`. -/
theorem c_one : D.c 1 = [] := by
  obtain ⟨m, h1, hL, hm⟩ := D.exists_index IsNode.root
  rcases eq_or_lt_of_le h1 with rfl | h
  · exact hm
  · rcases D.dfs 1 m le_rfl h hL with ⟨hp, -⟩ | ⟨d, j, j', -, -, hp⟩
    · rw [hm] at hp; exact List.prefix_nil.mp hp
    · rw [hm] at hp; simpa using List.prefix_nil.mp hp

/-- Check: `M_c ≥ N` for every node `c` (in the paper a condition imposed on `M_c`; here it follows
from (3.1)). -/
theorem N_le_M (hn : 1 ≤ n) (hN : 1 ≤ N) {a : List ℤ} (ha : IsNode n D.M a) : N ≤ D.M a := by
  obtain ⟨m, h1, hL, rfl⟩ := D.exists_index ha
  exact (D.N_le_and_lt_R hn hN m h1 hL).1

/-- Check: `[-N,N]^n ∩ ℤ^n ⊂ A` (the sentence after (3.2)). -/
theorem mem_A_of_abs_le (hn : 1 ≤ n) (hN : 1 ≤ N) {x : Fin n → ℤ} (hx : ∀ i, |x i| ≤ (N : ℤ)) :
    x ∈ D.A := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have h := D.N_le_M hn hN (isNode_pre x hi fun t ht htn => ih t ht htn)
    have h2 := hx ⟨i, hi⟩
    omega

/-- Check: `A ⊂ {|x| ≤ r_L}` (the sentence after (3.2)); in particular `A` is finite. -/
theorem absMax_le_of_mem_A (hn : 1 ≤ n) (hN : 1 ≤ N) {x : Fin n → ℤ} (hx : x ∈ D.A) :
    (absMax x : ℤ) ≤ D.r D.L := by
  obtain ⟨⟨i, hi⟩, hmax⟩ := exists_abs_eq_absMax hn x
  obtain ⟨m, h1, hL, hm⟩ := D.exists_index (isNode_pre x hi fun t _ ht => hx t ht)
  have h2 := hx i hi
  rw [hmax, ← hm] at h2
  have h3 : D.M (D.c m) ≤ D.M (D.c D.L) := by
    rcases eq_or_lt_of_le hL with e | e
    · rw [e]
    · exact (D.M_lt_M hn hN h1 e le_rfl).le
  simp only [r, show D.L ≠ 0 by omega, ite_false]
  omega

private lemma isNode_one_iff {M : List ℤ → ℕ} {a : List ℤ} : IsNode 1 M a ↔ a = [] := by
  constructor
  · rintro (_ | ⟨_, h, _⟩)
    · rfl
    · omega
  · rintro rfl
    exact .root

/-- Consistency check for `n = 1`: the only node is the root, `r_1 = N`. This is NOT the general
existence statement, which requires a construction for all `n`. -/
def ofOne (N : ℕ) : Construction 1 N where
  M := fun _ => N
  L := 1
  c := fun _ => []
  R := fun _ => 2 * (16 * 1 * N * (2 * N + 1))
  enum := by
    refine ⟨fun _ _ => isNode_one_iff.mpr rfl, fun a ha b hb _ => ?_, fun a ha => ?_⟩
    · have h1 := ha.1; have h2 := ha.2; have h3 := hb.1; have h4 := hb.2
      omega
    · exact ⟨1, ⟨le_rfl, le_rfl⟩, (isNode_one_iff.mp ha).symm⟩
  dfs := fun m m' h1 h hL => by omega
  r_one := rfl
  R_ge := fun m h1 hL => by
    obtain rfl : m = 1 := by omega
    simp
  r_succ := fun m h1 hL => by omega

/-! ### Existence of the construction

In the paper the numbers `r_m, R_m` are chosen successively, and (3.1) allows any `R_m` satisfying
the inequality. Here we take EQUALITY in (3.1): `R_m = 2^m · 16 n r_m (2 r_m + 1)^n`. Then `r_m`
depends only on `m` (and `n, N`), not on the shape of the tree: this is the sequence
`scale n N m`. The tree is built as a finite list of nodes in depth-first order; the node of index
`m` receives `M_c = scale n N m`. -/

/-- The right-hand side of the inequality in (3.1) for the index `m` and `r_m = r`. -/
def nextScale (n m r : ℕ) : ℕ := 2 ^ m * (16 * n * r * (2 * r + 1) ^ n)

/-- The sequence `r_1 = N`, `r_{m+1} = 2^m · 16 n r_m (2 r_m + 1)^n` (the value for `m = 0` is
irrelevant). -/
def scale (n N : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => N
  | m + 2 => nextScale n (m + 1) (scale n N (m + 1))

private lemma scale_succ (n N : ℕ) {m : ℕ} (h : 1 ≤ m) :
    scale n N (m + 1) = nextScale n m (scale n N m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rfl

/-- `Sub M d c a`: `a` lies in the subtree of `c`, at most `d` levels below. -/
private def Sub (M : List ℤ → ℕ) : ℕ → List ℤ → List ℤ → Prop
  | 0, c, a => a = c
  | d + 1, c, a => a = c ∨ ∃ j : ℤ, |j| ≤ (M c : ℤ) ∧ Sub M d (c ++ [j]) a

private lemma Sub.refl (M : List ℤ → ℕ) (d : ℕ) (c : List ℤ) : Sub M d c c := by
  cases d with
  | zero => rfl
  | succ d => exact .inl rfl

private lemma Sub.isNode {M : List ℤ → ℕ} {n : ℕ} : ∀ {d : ℕ} {c a : List ℤ}, IsNode n M c →
    c.length + d < n → Sub M d c a → IsNode n M a
  | 0, _, _, hc, _, h => by
    have h : _ = _ := h
    exact h ▸ hc
  | d + 1, c, a, hc, hd, h => by
    rcases h with rfl | ⟨j, hj, h⟩
    · exact hc
    · have hl : (c ++ [j]).length + d < n := by
        simp only [List.length_append, List.length_singleton]
        omega
      exact Sub.isNode (.child hc (by omega) hj) hl h

private lemma Sub.snoc {M : List ℤ → ℕ} {j : ℤ} : ∀ {d : ℕ} {c a : List ℤ}, Sub M d c a →
    a.length < c.length + d → |j| ≤ (M a : ℤ) → Sub M d c (a ++ [j])
  | 0, c, a, h, hl, _ => by
    have h : a = c := h
    subst h
    omega
  | d + 1, c, a, h, hl, hj => by
    rcases h with rfl | ⟨i, hi, h⟩
    · exact .inr ⟨j, hj, Sub.refl M d _⟩
    · refine .inr ⟨i, hi, Sub.snoc h ?_ hj⟩
      simp only [List.length_append, List.length_singleton]
      omega

/-- The nodes are exactly the elements of the subtree of the root of depth `n - 1`. -/
private lemma isNode_iff_sub {M : List ℤ → ℕ} {n : ℕ} (hn : 1 ≤ n) (a : List ℤ) :
    IsNode n M a ↔ Sub M (n - 1) [] a := by
  constructor
  · intro h
    induction h with
    | root => exact Sub.refl _ _ _
    | child _ hl hj ih => exact ih.snoc (by simp only [List.length_nil]; omega) hj
  · exact Sub.isNode .root (by simp only [List.length_nil]; omega)

private lemma Precedes.irrefl (a : List ℤ) : ¬ Precedes a a := by
  rintro (⟨-, h⟩ | ⟨d, j, j', hj, h, h'⟩)
  · exact h rfl
  · have e := (take_of_append_prefix h).2.symm.trans (take_of_append_prefix h').2
    rw [Option.some_inj] at e
    omega

/-- The list `T` starts at the index `m`: its `i`-th element has `M = ρ (m + i)`. -/
private def Agrees (ρ : ℕ → ℕ) (M : List ℤ → ℕ) (m : ℕ) (T : List (List ℤ)) : Prop :=
  ∀ (i : ℕ) (h : i < T.length), M T[i] = ρ (m + i)

private lemma Agrees.append {ρ : ℕ → ℕ} {M : List ℤ → ℕ} {m : ℕ} {S T : List (List ℤ)}
    (h : Agrees ρ M m (S ++ T)) : Agrees ρ M m S ∧ Agrees ρ M (m + S.length) T := by
  constructor
  · intro i hi
    have h2 := h i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at h2
  · intro i hi
    have h2 := h (S.length + i) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at h2
    simpa [add_assoc] using h2

/-- Children visited in the order of a decreasing list `js`: concatenation of the lists of their
subtrees. -/
private lemma exists_children (ρ : ℕ → ℕ) (d : ℕ) (c : List ℤ)
    (ih : ∀ (c : List ℤ) (m : ℕ), ∃ T : List (List ℤ), T.Pairwise Precedes ∧
      (∀ a ∈ T, c <+: a) ∧ ∀ M, Agrees ρ M m T → ∀ a, a ∈ T ↔ Sub M d c a) :
    ∀ (js : List ℤ), js.Pairwise (fun i j => j < i) → ∀ m : ℕ, ∃ T : List (List ℤ),
      T.Pairwise Precedes ∧ (∀ a ∈ T, ∃ j ∈ js, c ++ [j] <+: a) ∧
      ∀ M, Agrees ρ M m T → ∀ a, a ∈ T ↔ ∃ j ∈ js, Sub M d (c ++ [j]) a
  | [], _, m => ⟨[], .nil, by simp, by simp⟩
  | j :: js, hjs, m => by
    obtain ⟨hj, hjs⟩ := List.pairwise_cons.mp hjs
    obtain ⟨S, hS1, hS2, hS3⟩ := ih (c ++ [j]) m
    obtain ⟨T, hT1, hT2, hT3⟩ := exists_children ρ d c ih js hjs (m + S.length)
    refine ⟨S ++ T, List.pairwise_append.mpr ⟨hS1, hT1, fun a ha b hb => ?_⟩, fun a ha => ?_,
      fun M hM a => ?_⟩
    · obtain ⟨j', hj', hb'⟩ := hT2 b hb
      exact .inr ⟨c, j, j', hj j' hj', hS2 a ha, hb'⟩
    · rcases List.mem_append.mp ha with ha | ha
      · exact ⟨j, List.mem_cons_self, hS2 a ha⟩
      · obtain ⟨j', hj', h⟩ := hT2 a ha
        exact ⟨j', List.mem_cons_of_mem _ hj', h⟩
    · obtain ⟨hMS, hMT⟩ := hM.append
      rw [List.mem_append, hS3 M hMS a, hT3 M hMT a]
      simp only [List.mem_cons, exists_eq_or_imp]

/-- The numbers `j` with `|j| ≤ s` in decreasing order, from `s` to `-s`. -/
private def descending (s : ℕ) : List ℤ :=
  (List.range (2 * s + 1)).map fun k : ℕ => (s : ℤ) - (k : ℤ)

private lemma mem_descending {s : ℕ} {j : ℤ} : j ∈ descending s ↔ |j| ≤ (s : ℤ) := by
  simp only [descending, List.mem_map, List.mem_range, abs_le]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro h
    exact ⟨((s : ℤ) - j).toNat, by omega, by omega⟩

private lemma pairwise_descending (s : ℕ) : (descending s).Pairwise (fun i j => j < i) := by
  rw [descending, List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => by omega

/-- The subtree of the node `c` of index `m` and remaining depth `d` as a list in depth-first order,
with `M_{c_m} = ρ m`. -/
private lemma exists_subtree (ρ : ℕ → ℕ) : ∀ (d : ℕ) (c : List ℤ) (m : ℕ),
    ∃ T : List (List ℤ), T.Pairwise Precedes ∧ (∀ a ∈ T, c <+: a) ∧
      ∀ M, Agrees ρ M m T → ∀ a, a ∈ T ↔ Sub M d c a
  | 0, c, m => ⟨[c], List.pairwise_singleton _ _, by simp, fun M _ a => by simp [Sub]⟩
  | d + 1, c, m => by
    obtain ⟨T, hT1, hT2, hT3⟩ := exists_children ρ d c (exists_subtree ρ d) (descending (ρ m))
      (pairwise_descending _) (m + 1)
    refine ⟨[c] ++ T, List.pairwise_append.mpr ⟨List.pairwise_singleton _ _, hT1, ?_⟩, ?_, ?_⟩
    · intro a ha b hb
      obtain rfl := List.mem_singleton.mp ha
      obtain ⟨j, -, hp⟩ := hT2 b hb
      refine .inl ⟨(List.prefix_append _ _).trans hp, ?_⟩
      rintro rfl
      have := hp.length_le
      simp at this
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · rw [List.mem_singleton.mp ha]
      · obtain ⟨j, -, hp⟩ := hT2 a ha
        exact (List.prefix_append _ _).trans hp
    · intro M hM a
      obtain ⟨hMc, hMT⟩ := hM.append
      have h0 : M c = ρ m := by simpa using hMc 0 (by simp)
      rw [List.mem_append, List.mem_singleton, hT3 M hMT a]
      simp only [mem_descending, Sub, h0]

/-- **Existence of the construction of Section 3**: for all `n ≥ 1` and `N` there are data
`Construction n N`. (The assumption `N ≥ 1` of the paper is not needed here.) In the proof
`R_m = 2^m · 16 n r_m (2 r_m + 1)^n`. -/
theorem exists_construction {n : ℕ} (hn : 1 ≤ n) (N : ℕ) : Nonempty (Construction n N) := by
  classical
  obtain ⟨T, hT, -, hmem⟩ := exists_subtree (scale n N) (n - 1) [] 1
  have hnd : T.Nodup := hT.imp fun {a b} h => by
    rintro rfl
    exact Precedes.irrefl a h
  let M : List ℤ → ℕ := fun a => scale n N (1 + T.idxOf a)
  have hM : Agrees (scale n N) M 1 T := fun i hi => by
    simp only [M, hnd.idxOf_getElem i hi]
  have hnode : ∀ a, a ∈ T ↔ IsNode n M a := fun a => by rw [hmem M hM a, isNode_iff_sub hn]
  let c : ℕ → List ℤ := fun m => T.getD (m - 1) []
  have hc : ∀ m (_ : 1 ≤ m) (h : m ≤ T.length), c m = T[m - 1] := fun m h1 h => by
    simp only [c]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hMc : ∀ m, 1 ≤ m → m ≤ T.length → M (c m) = scale n N m := fun m h1 h => by
    rw [hc m h1 h, hM (m - 1) (by omega)]
    congr 1
    omega
  have hL : 1 ≤ T.length := List.length_pos_of_mem ((hnode []).mpr .root)
  exact ⟨{
    M := M
    L := T.length
    c := c
    R := fun m => nextScale n m (scale n N m)
    enum := by
      refine ⟨fun m hm => ?_, fun m hm m' hm' h => ?_, fun a ha => ?_⟩
      · rw [Set.mem_ofPred_eq, ← hnode, hc m hm.1 hm.2]
        exact List.getElem_mem _
      · rw [hc m hm.1 hm.2, hc m' hm'.1 hm'.2, hnd.getElem_inj_iff] at h
        have h1 := hm.1
        have h2 := hm'.1
        omega
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hnode a).mpr ha)
        exact ⟨i + 1, ⟨by omega, by omega⟩, hc (i + 1) (by omega) (by omega)⟩
    dfs := fun m m' h1 h hL' => by
      rw [hc m h1 (by omega), hc m' (by omega) hL']
      exact List.pairwise_iff_getElem.mp hT _ _ _ _ (by omega)
    r_one := hMc 1 le_rfl hL
    R_ge := fun m h1 h => by
      rw [hMc m h1 h]
      exact le_rfl
    r_succ := fun m h1 h => by
      rw [hMc (m + 1) (by omega) h, scale_succ n N h1] }⟩

/-- `A` is finite ("in particular `A` is finite", after (3.2)). -/
theorem finite_A {n N : ℕ} (D : Construction n N) (hn : 1 ≤ n) (hN : 1 ≤ N) : D.A.Finite := by
  refine (Set.Finite.pi' fun _ : Fin n => Set.finite_Icc (-D.r D.L) (D.r D.L)).subset
    fun x hx i => ?_
  exact abs_le.mp ((abs_le_absMax x i).trans (D.absMax_le_of_mem_A hn hN hx))

/-- **Section 3, unconditional version.** For all `n, N ≥ 1` there is a construction for which:
* Lemma 3.2 holds for all `1 ≤ m ≤ L`;
* `A` is finite;
* `[-N,N]^n ∩ ℤ^n ⊂ A`. -/
theorem exists_construction_spec {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∃ D : Construction n N,
      (∀ m, 1 ≤ m → m ≤ D.L → ∀ x : Fin n → ℤ, D.r (m - 1) < (absMax x : ℤ) →
        absMax x < D.R m → (x ∈ D.A ↔ x ∈ D.H m)) ∧
      D.A.Finite ∧
      ∀ x : Fin n → ℤ, (∀ i, |x i| ≤ (N : ℤ)) → x ∈ D.A := by
  obtain ⟨D⟩ := exists_construction hn N
  exact ⟨D, fun m h1 hL x hlo hhi => D.mem_A_iff_mem_H hn hN h1 hL x hlo hhi,
    D.finite_A hn hN, fun x hx => D.mem_A_of_abs_le hn hN hx⟩

end Construction

end Tree

/-! ## Lemma 2.3 (`lem:lex`): the norm of `P_w`, CONDITIONALLY on M. Riesz's theorem

`P_w` is the multiplier with symbol `𝟏_{y ≥_lex w}`. Lemma 2.3 states that
`P_w g = χ_w P_0(χ_{-w} g)` and `‖P_w‖_{L^p → L^p} ≤ ρ_p`, where `ρ_p` is the norm of the
one-dimensional Riesz projection. The finiteness of `ρ_p` for `1 < p < ∞` is the classical theorem
of M. Riesz. It is NOT proved in this file: it enters as the explicit hypothesis `RieszBound p ρ`.
The identity `P_w g = χ_w P_0(χ_{-w} g)` does not require the hypothesis. -/

section RieszLex

/-- **Assumption from the literature (M. Riesz's theorem), not proved in this file.**
`RieszBound p ρ` says that the Riesz projection onto the frequencies `k ≥ 0` on the ONE-DIMENSIONAL
torus has `L^p` norm at most `ρ` on trigonometric polynomials: for every finite `S ⊂ ℤ` and
coefficients `a_k ∈ ℂ`
`‖∑_{k ∈ S, k ≥ 0} a_k e^{2πiks}‖_p ≤ ρ ‖∑_{k ∈ S} a_k e^{2πiks}‖_p`.
For every `1 < p < ∞` such a `ρ` exists (M. Riesz); the smallest one is `ρ_p` of the paper. For
`p = 1` and `p = ∞` there is no such `ρ`. The value `ρ_p = 1/sin(π/p)` is not used anywhere. -/
def RieszBound (p : ℝ≥0∞) [Fact (1 ≤ p)] (ρ : ℝ) : Prop :=
  ∀ (S : Finset ℤ) (a : ℤ → ℂ),
    ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ
        (∑ k ∈ S with 0 ≤ k, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ)))‖ ≤
      ρ * ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ
        (∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ)))‖

/-- A trigonometric polynomial on `𝕋^n`: a finite linear combination of characters
(Conventions). -/
def IsTrigPoly {n : ℕ} (f : C(Fin n → UnitAddCircle, ℂ)) : Prop :=
  ∃ (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ), f = ∑ y ∈ S, a y • charN y

/-- `\hat f(y) = ∫ f \overline{χ_y}` for a continuous function `f` on `𝕋^n` (Conventions). -/
def fhat {n : ℕ} (f : C(Fin n → UnitAddCircle, ℂ)) (y : Fin n → ℤ) : ℂ :=
  ∫ x, f x * conj (charN y x) ∂haarN n

/-- `P_w f = ∑_y 𝟏_{y ≥_lex w} \hat f(y) χ_y`: the multiplier with symbol `𝟏_{y ≥_lex w}` on
trigonometric polynomials `f` (for them the sum is finite; for other `f` the definition is
irrelevant). The lexicographic order is `toLex`, as in the section `LexArithmetic`. -/
def lexProj {n : ℕ} (w : Fin n → ℤ) (f : C(Fin n → UnitAddCircle, ℂ)) :
    C(Fin n → UnitAddCircle, ℂ) :=
  ∑ᶠ y : Fin n → ℤ, (if toLex y ≥ toLex w then fhat f y else 0) • charN y

private lemma fhat_sum {n : ℕ} (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (y : Fin n → ℤ) :
    fhat (∑ z ∈ S, a z • charN z) y = if y ∈ S then a y else 0 := by
  classical
  have h : fhat (∑ z ∈ S, a z • charN z) y =
      coeff (haarN n) 1 (charN y) (ContinuousMap.toLp 1 (haarN n) ℂ (∑ z ∈ S, a z • charN z)) :=
    (coeff_toLp _ _ _ _).symm
  rw [h]
  simp only [map_sum, map_smul, coeff_toLp, integral_charN_mul_conj, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq']

/-- On the polynomial `∑_{y ∈ S} a_y χ_y` the operator `P_w` keeps the terms with `y ≥_lex w`. -/
private lemma lexProj_sum {n : ℕ} (w : Fin n → ℤ) (S : Finset (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) :
    lexProj w (∑ y ∈ S, a y • charN y) = ∑ y ∈ S with toLex y ≥ toLex w, a y • charN y := by
  classical
  rw [lexProj, finsum_eq_sum_of_support_subset (s := S), Finset.sum_filter]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [fhat_sum]
    simp only [hy, ite_true, ite_smul, zero_smul]
  · intro y hy
    by_contra hyS
    refine hy ?_
    have hyS : y ∉ S := hyS
    simp only [fhat_sum, hyS, ite_false, ite_self, zero_smul]

private lemma charN_add {n : ℕ} (y z : Fin n → ℤ) : charN (y + z) = charN y * charN z := by
  ext x
  exact UnitAddTorus.mFourier_add

private lemma norm_charN_apply {n : ℕ} (y : Fin n → ℤ) (x : Fin n → UnitAddCircle) :
    ‖charN y x‖ = 1 := by
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod,
    AddCircle.fourier_apply, Circle.norm_coe, Finset.prod_const_one]

private lemma toLex_sub_nonneg {n : ℕ} (y w : Fin n → ℤ) :
    toLex (y - w) ≥ toLex (0 : Fin n → ℤ) ↔ toLex y ≥ toLex w := by
  rw [toLex_sub, toLex_zero, ge_iff_le, ge_iff_le, sub_nonneg]

/-- `‖g‖_p^p = ∫ |g|^p` for a continuous function `g`. -/
private lemma norm_toLp_rpow {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (g : C(X, ℂ)) :
    ‖ContinuousMap.toLp p μ ℂ g‖ ^ p.toReal = ∫ x, ‖g x‖ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hae := ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ g
  have hint : 0 ≤ ∫ x, ‖g x‖ ^ p.toReal ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, eLpNorm_congr_ae hae,
    MemLp.eLpNorm_eq_integral_rpow_norm hp0 hp ((memLp_congr_ae hae).1 (Lp.memLp _)),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint _), Real.rpow_inv_rpow hint hP.ne']

/-- The point `θ + s v` of the line with direction `v ∈ ℤ^n`. -/
private def line {n : ℕ} (v : Fin n → ℤ) (θ : Fin n → UnitAddCircle) (s : UnitAddCircle) :
    Fin n → UnitAddCircle := θ + fun l => v l • s

private lemma continuous_line {n : ℕ} (v : Fin n → ℤ) :
    Continuous fun q : (Fin n → UnitAddCircle) × UnitAddCircle => line v q.1 q.2 := by
  unfold line
  fun_prop

/-- `χ_y(θ + s v) = χ_y(θ) e^{2πi s (y·v)}`. -/
private lemma charN_line {n : ℕ} (y v : Fin n → ℤ) (θ : Fin n → UnitAddCircle)
    (s : UnitAddCircle) :
    charN y (line v θ s) = charN y θ * AddCircle.fourier (∑ l, y l * v l) s := by
  have hsum : ∀ (t : Finset (Fin n)), AddCircle.fourier (∑ l ∈ t, y l * v l) s =
      ∏ l ∈ t, AddCircle.fourier (y l * v l) s := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, Finset.prod_empty, AddCircle.fourier_zero]
    | cons i t hi ih => rw [Finset.sum_cons, Finset.prod_cons, AddCircle.fourier_add, ih]
  rw [hsum]
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, line, Pi.add_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, mul_smul]

/-- Fubini and the invariance of Haar measure: `∫ G = ∫ (∫ G(θ + s v) ds) dθ`. -/
private lemma integral_eq_integral_line {n : ℕ} (v : Fin n → ℤ) {G : (Fin n → UnitAddCircle) → ℝ}
    (hG : Continuous G) :
    Integrable (fun θ => ∫ s, G (line v θ s) ∂AddCircle.haarAddCircle) (haarN n) ∧
    ∫ θ, G θ ∂haarN n = ∫ θ, ∫ s, G (line v θ s) ∂AddCircle.haarAddCircle ∂haarN n := by
  have : (haarN n).IsAddRightInvariant := by unfold haarN; infer_instance
  have hint : Integrable (Function.uncurry fun θ s => G (line v θ s))
      ((haarN n).prod (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
    (hG.comp (continuous_line v)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  simp only [line, integral_add_right_eq_self, integral_const, probReal_univ, one_smul]

private lemma RieszBound.nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ}
    (hR : RieszBound p ρ) : 0 ≤ ρ := by
  have h := hR {0} fun _ => 1
  have hP : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hs : ({0} : Finset ℤ).filter (fun k => 0 ≤ k) = {0} := by decide
  rw [hs] at h
  set u := ContinuousMap.toLp p AddCircle.haarAddCircle ℂ
    (∑ k ∈ ({0} : Finset ℤ), (1 : ℂ) • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) with hu
  have h1 : ‖u‖ ^ p.toReal = 1 := by
    rw [hu, norm_toLp_rpow _ hp]
    simp only [Finset.sum_singleton, one_smul, AddCircle.fourier_zero, norm_one, Real.one_rpow,
      integral_const, probReal_univ]
  have h2 : 0 < ‖u‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0, Real.zero_rpow hP.ne'] at h1
    exact zero_ne_one h1
  exact zero_le_one.trans (le_of_mul_le_mul_right (by rwa [one_mul]) h2)

/-- `RieszBound` for sums indexed by an arbitrary finite set, with repeating frequencies `m i`. -/
private lemma RieszBound.sum {p : ℝ≥0∞} [Fact (1 ≤ p)] {ρ : ℝ} (hR : RieszBound p ρ)
    {ι : Type*} (S : Finset ι) (m : ι → ℤ) (c : ι → ℂ) :
    ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ
        (∑ i ∈ S with 0 ≤ m i, c i • (AddCircle.fourier (m i) : C(UnitAddCircle, ℂ)))‖ ≤
      ρ * ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ
        (∑ i ∈ S, c i • (AddCircle.fourier (m i) : C(UnitAddCircle, ℂ)))‖ := by
  classical
  have key : ∀ u : ℤ → C(UnitAddCircle, ℂ),
      ∑ k ∈ S.image m, (∑ i ∈ S with m i = k, c i) • u k = ∑ i ∈ S, c i • u (m i) := by
    intro u
    rw [← Finset.sum_fiberwise_of_maps_to (g := m) (t := S.image m)
      fun i hi => Finset.mem_image_of_mem m hi]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  have h := hR (S.image m) fun k => ∑ i ∈ S with m i = k, c i
  have h1 := key fun k => if 0 ≤ k then AddCircle.fourier k else 0
  simp only [smul_ite, smul_zero, ← Finset.sum_filter] at h1
  rwa [h1, key] at h

/-- The estimate for `P_0` on sums: the core of the proof of Lemma 2.3 (restriction to the lines
`s ↦ θ + s v`, `v = lexVec K n`). -/
private lemma norm_sum_nonneg_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ}
    (hR : RieszBound p ρ) {n : ℕ} (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    ‖ContinuousMap.toLp p (haarN n) ℂ
        (∑ y ∈ S with toLex y ≥ toLex (0 : Fin n → ℤ), a y • charN y)‖ ≤
      ρ * ‖ContinuousMap.toLp p (haarN n) ℂ (∑ y ∈ S, a y • charN y)‖ := by
  have hρ := hR.nonneg hp
  have hP : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  -- `K` bounds the spectrum, `v` is the vector of the paper
  let K : ℕ := S.sup absMax
  let v : Fin n → ℤ := lexVec K n
  have hK : ∀ y ∈ S, ∀ l, |y l| ≤ (K : ℤ) := fun y hy l =>
    (Construction.abs_le_absMax y l).trans (by exact_mod_cast Finset.le_sup (f := absMax) hy)
  have hS : S.filter (fun y => toLex y ≥ toLex (0 : Fin n → ℤ)) =
      S.filter (fun y => 0 ≤ ∑ l, y l * v l) :=
    Finset.filter_congr fun y hy => toLex_nonneg_iff_sum_mul_lexVec_nonneg K y (hK y hy)
  rw [hS]
  set F₀ := ∑ y ∈ S with 0 ≤ ∑ l, y l * v l, a y • charN y with hF₀
  set F := ∑ y ∈ S, a y • charN y with hF
  have hcont : ∀ g : C(Fin n → UnitAddCircle, ℂ), Continuous fun θ => ‖g θ‖ ^ p.toReal :=
    fun g => g.continuous.norm.rpow_const fun _ => .inr hP.le
  -- on the line `s ↦ θ + s v` the function is a polynomial in one variable
  have hline : ∀ (A : Finset (Fin n → ℤ)) (θ : Fin n → UnitAddCircle) (s : UnitAddCircle),
      (∑ y ∈ A, a y • charN y) (line v θ s) =
      (∑ y ∈ A, (a y * charN y θ) •
        (AddCircle.fourier (∑ l, y l * v l) : C(UnitAddCircle, ℂ))) s := by
    intro A θ s
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      charN_line, smul_eq_mul, mul_assoc]
  -- Riesz's inequality on each line
  have hθ : ∀ θ : Fin n → UnitAddCircle,
      ∫ s, ‖F₀ (line v θ s)‖ ^ p.toReal ∂AddCircle.haarAddCircle ≤
      ρ ^ p.toReal * ∫ s, ‖F (line v θ s)‖ ^ p.toReal ∂AddCircle.haarAddCircle := by
    intro θ
    simp only [hF₀, hF, hline]
    rw [← norm_toLp_rpow _ hp, ← norm_toLp_rpow _ hp, ← Real.mul_rpow hρ (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hR.sum S _ _) hP.le
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _)) hP).mp ?_
  rw [Real.mul_rpow hρ (norm_nonneg _), norm_toLp_rpow _ hp, norm_toLp_rpow _ hp]
  obtain ⟨hi₀, he₀⟩ := integral_eq_integral_line v (hcont F₀)
  obtain ⟨hi, he⟩ := integral_eq_integral_line v (hcont F)
  rw [he₀, he, ← integral_const_mul]
  exact integral_mono hi₀ (hi.const_mul _) hθ

private lemma norm_toLp_charN_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (w : Fin n → ℤ)
    (g : C(Fin n → UnitAddCircle, ℂ)) :
    ‖ContinuousMap.toLp p (haarN n) ℂ (charN w * g)‖ = ‖ContinuousMap.toLp p (haarN n) ℂ g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp _ _),
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp _ _)]
  congr 1
  refine eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (.of_forall fun x => ?_)
  rw [mul_apply, norm_mul, norm_charN_apply, one_mul]

private lemma charN_mul_sum {n : ℕ} (w : Fin n → ℤ) (S : Finset (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) :
    charN (-w) * ∑ y ∈ S, a y • charN y =
      ∑ z ∈ S.map (Equiv.subRight w).toEmbedding, a (z + w) • charN z := by
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_add_cancel]
  rw [mul_smul_comm, ← charN_add, neg_add_eq_sub]

private lemma span_charN_topologicalClosure {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    (Submodule.span ℂ (Set.range fun y : Fin n → ℤ =>
      ContinuousMap.toLp p (haarN n) ℂ (charN y))).topologicalClosure = ⊤ := by
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def, charN] using
    (ContinuousMap.toLp_denseRange ℂ (haarN n) ℂ hp).topologicalClosure_map_submodule
      UnitAddTorus.span_mFourier_closure_eq_top

/-- Check: `P_w χ_y = χ_y` for `y ≥_lex w` and `P_w χ_y = 0` otherwise. -/
theorem lexProj_charN {n : ℕ} (w y : Fin n → ℤ) :
    lexProj w (charN y) = if toLex y ≥ toLex w then charN y else 0 := by
  have h := lexProj_sum w {y} fun _ => 1
  rw [Finset.sum_singleton, one_smul, Finset.sum_filter, Finset.sum_singleton, one_smul] at h
  exact h

/-- **Lemma 2.3, the identity** (no assumptions): `P_w g = χ_w P_0(χ_{-w} g)` for trigonometric
polynomials `g`. -/
theorem lexProj_eq_mul_lexProj_zero {n : ℕ} (w : Fin n → ℤ) {g : C(Fin n → UnitAddCircle, ℂ)}
    (hg : IsTrigPoly g) : lexProj w g = charN w * lexProj 0 (charN (-w) * g) := by
  obtain ⟨S, a, rfl⟩ := hg
  rw [charN_mul_sum, lexProj_sum, lexProj_sum, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_add_cancel, toLex_sub_nonneg]
  split_ifs
  · rw [mul_smul_comm, ← charN_add, add_sub_cancel]
  · rw [mul_zero]

/-- **Lemma 2.3, the estimate on polynomials** (CONDITIONALLY: M. Riesz's theorem `hR`).
`‖P_w f‖_p ≤ ρ ‖f‖_p` for every `n`, `w ∈ ℤ^n` and trigonometric polynomial `f`, with the same
constant `ρ` as in dimension one. -/
theorem norm_lexProj_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ} (hR : RieszBound p ρ)
    {n : ℕ} (w : Fin n → ℤ) {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) :
    ‖ContinuousMap.toLp p (haarN n) ℂ (lexProj w f)‖ ≤
      ρ * ‖ContinuousMap.toLp p (haarN n) ℂ f‖ := by
  rw [lexProj_eq_mul_lexProj_zero w hf, norm_toLp_charN_mul]
  obtain ⟨S, a, rfl⟩ := hf
  rw [← norm_toLp_charN_mul (-w) (∑ y ∈ S, a y • charN y), charN_mul_sum, lexProj_sum]
  exact norm_sum_nonneg_le hp hR _ _

/-- **Lemma 2.3, an operator on all of `L^p(𝕋^n)`** (CONDITIONALLY: M. Riesz's theorem `hR`). There
is a bounded operator `Q` on `L^p(𝕋^n)` which has symbol `𝟏_{y ≥_lex w}` on characters, coincides
with `P_w` on trigonometric polynomials and satisfies `‖Q‖ ≤ ρ`. -/
theorem exists_lexProjLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ} (hR : RieszBound p ρ)
    {n : ℕ} (w : Fin n → ℤ) :
    ∃ Q : Lp ℂ p (haarN n) →L[ℂ] Lp ℂ p (haarN n),
      (∀ y, Q (ContinuousMap.toLp p (haarN n) ℂ (charN y)) =
        if toLex y ≥ toLex w then ContinuousMap.toLp p (haarN n) ℂ (charN y) else 0) ∧
      (∀ f, IsTrigPoly f → Q (ContinuousMap.toLp p (haarN n) ℂ f) =
        ContinuousMap.toLp p (haarN n) ℂ (lexProj w f)) ∧
      ‖Q‖ ≤ ρ := by
  let e : ((Fin n → ℤ) →₀ ℂ) →ₗ[ℂ] Lp ℂ p (haarN n) :=
    Finsupp.linearCombination ℂ fun y => ContinuousMap.toLp p (haarN n) ℂ (charN y)
  let q : ((Fin n → ℤ) →₀ ℂ) →ₗ[ℂ] Lp ℂ p (haarN n) :=
    Finsupp.linearCombination ℂ fun y =>
      if toLex y ≥ toLex w then ContinuousMap.toLp p (haarN n) ℂ (charN y) else 0
  have hdense : DenseRange e := by
    have h := span_charN_topologicalClosure hp n
    rw [← Finsupp.range_linearCombination] at h
    have h2 := Submodule.dense_iff_topologicalClosure_eq_top.mpr h
    rwa [LinearMap.coe_range] at h2
  have he : ∀ a, e a = ContinuousMap.toLp p (haarN n) ℂ (∑ y ∈ a.support, a y • charN y) := by
    intro a
    simp only [e, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  have hq : ∀ a, q a =
      ContinuousMap.toLp p (haarN n) ℂ (lexProj w (∑ y ∈ a.support, a y • charN y)) := by
    intro a
    simp only [q, Finsupp.linearCombination_apply, Finsupp.sum, lexProj_sum, Finset.sum_filter,
      map_sum, smul_ite, smul_zero, apply_ite (ContinuousMap.toLp p (haarN n) ℂ), map_smul,
      map_zero]
  have hbound : ∀ a, ‖q a‖ ≤ ρ * ‖e a‖ := by
    intro a
    rw [he, hq]
    exact norm_lexProj_le hp hR w ⟨_, _, rfl⟩
  have hext : ∀ a, q.extendOfNorm e (e a) = q a := LinearMap.extendOfNorm_eq hdense ⟨ρ, hbound⟩
  have hchar : ∀ y, q.extendOfNorm e (ContinuousMap.toLp p (haarN n) ℂ (charN y)) =
      if toLex y ≥ toLex w then ContinuousMap.toLp p (haarN n) ℂ (charN y) else 0 := by
    intro y
    have h := hext (Finsupp.single y 1)
    simpa only [e, q, Finsupp.linearCombination_single, one_smul] using h
  refine ⟨q.extendOfNorm e, hchar, ?_,
    LinearMap.opNorm_extendOfNorm_le hdense (hR.nonneg hp) hbound⟩
  rintro f ⟨S, a, rfl⟩
  rw [lexProj_sum, Finset.sum_filter]
  simp only [map_sum, map_smul, hchar, smul_ite, smul_zero,
    apply_ite (ContinuousMap.toLp p (haarN n) ℂ), map_zero]

/-- Check: a bounded operator on `L^p(𝕋^n)`, `p < ∞`, is determined by its values on characters.
Hence `Q` of `exists_lexProjLp` is unique. -/
theorem eq_of_eq_on_charN {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {n : ℕ}
    {Q Q' : Lp ℂ p (haarN n) →L[ℂ] Lp ℂ p (haarN n)}
    (h : ∀ y, Q (ContinuousMap.toLp p (haarN n) ℂ (charN y)) =
      Q' (ContinuousMap.toLp p (haarN n) ℂ (charN y))) : Q = Q' := by
  refine ContinuousLinearMap.ext_on (s := Set.range fun y : Fin n → ℤ =>
    ContinuousMap.toLp p (haarN n) ℂ (charN y)) ?_ ?_
  · exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (span_charN_topologicalClosure hp n)
  · rintro _ ⟨y, rfl⟩
    exact h y

end RieszLex

/-! ## Lemma 4.2 (`lem:shells`): decomposition of `T_A` into scales

Section 4 of the paper, for arbitrary data of the construction `D : Construction n N` (they exist
for all `n, N ≥ 1`). The lemma is UNCONDITIONAL: it uses neither `RieszBound` nor other hypotheses
from the literature.

In the paper `Φ_l` is convolution with a product of Fejér kernels, that is, the multiplier with
symbol `∏_i (1 - |x_i|/R_l)_+`. Here `Φ_l, U_m, D_m, D̃_m` are given directly by their symbols;
Lemma 4.2 does not use the fact that the kernel of `Φ_l` is a probability density (only Lemma 4.1
needs it). -/

section Scales

/-- The Fourier multiplier with (real) symbol `σ`: `f ↦ ∑_y σ(y) \hat f(y) χ_y`, where
`\hat f(y) = ∫ f \overline{χ_y}`. The result is a trigonometric polynomial. The definition makes
sense when the sum is finite, that is, when `σ` has finite support (then `f` may be any function in
`L^p`) or `f` is a trigonometric polynomial (then `σ` is arbitrary), see Conventions. -/
def mult {n : ℕ} (σ : (Fin n → ℤ) → ℝ) (f : (Fin n → UnitAddCircle) → ℂ) :
    C(Fin n → UnitAddCircle, ℂ) :=
  ∑ᶠ y : Fin n → ℤ, ((σ y : ℂ) * ∫ x, f x * conj (charN y x) ∂haarN n) • charN y

/-- The multiplier with symbol `σ` of finite support as a bounded operator on `L^p(𝕋^n)`. -/
def multLp {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : (Fin n → ℤ) → ℝ) :
    Lp ℂ p (haarN n) →L[ℂ] Lp ℂ p (haarN n) :=
  ∑ᶠ y : Fin n → ℤ, (σ y : ℂ) •
    (coeff (haarN n) p (charN y)).smulRight (ContinuousMap.toLp p (haarN n) ℂ (charN y))

/-- The indicator function `𝟏_B` of a set `B ⊂ ℤ^n`; `mult (ind B)` is `T_B` of the paper. -/
def ind {n : ℕ} (B : Set (Fin n → ℤ)) : (Fin n → ℤ) → ℝ := B.indicator 1

private lemma mult_eq_sum {n : ℕ} {σ : (Fin n → ℤ) → ℝ} {S : Finset (Fin n → ℤ)}
    (hσ : ∀ y ∉ S, σ y = 0) (f : (Fin n → UnitAddCircle) → ℂ) :
    mult σ f = ∑ y ∈ S, ((σ y : ℂ) * ∫ x, f x * conj (charN y x) ∂haarN n) • charN y := by
  refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
  by_contra hyS
  refine hy ?_
  have hyS : y ∉ S := hyS
  simp only [hσ y hyS, Complex.ofReal_zero, zero_mul, zero_smul]

private lemma mult_sum {n : ℕ} (σ : (Fin n → ℤ) → ℝ) (S : Finset (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) :
    mult σ (∑ y ∈ S, a y • charN y : C(Fin n → UnitAddCircle, ℂ)) =
      ∑ y ∈ S, ((σ y : ℂ) * a y) • charN y := by
  have h : ∀ y, ∫ x, (∑ z ∈ S, a z • charN z : C(Fin n → UnitAddCircle, ℂ)) x *
      conj (charN y x) ∂haarN n = if y ∈ S then a y else 0 := fhat_sum S a
  rw [mult, finsum_eq_sum_of_support_subset (s := S)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [h, ite_eq_left hy]
  · intro y hy
    by_contra hyS
    refine hy ?_
    have hyS : y ∉ S := hyS
    simp only [h, hyS, ite_false, mul_zero, zero_smul]

/-- Check: `mult σ χ_y = σ(y) χ_y`. -/
theorem mult_charN {n : ℕ} (σ : (Fin n → ℤ) → ℝ) (y : Fin n → ℤ) :
    mult σ (charN y) = (σ y : ℂ) • charN y := by
  have h := mult_sum σ {y} fun _ => 1
  rw [Finset.sum_singleton, Finset.sum_singleton, one_smul, mul_one] at h
  exact h

private lemma multLp_eq_sum {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {σ : (Fin n → ℤ) → ℝ}
    {S : Finset (Fin n → ℤ)} (hσ : ∀ y ∉ S, σ y = 0) :
    multLp p σ = ∑ y ∈ S, (σ y : ℂ) • (coeff (haarN n) p (charN y)).smulRight
      (ContinuousMap.toLp p (haarN n) ℂ (charN y)) := by
  refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
  by_contra hyS
  refine hy ?_
  have hyS : y ∉ S := hyS
  simp only [hσ y hyS, Complex.ofReal_zero, zero_smul]

/-- `multLp p σ` is the same multiplier as `mult σ`, for `σ` of finite support. -/
private lemma multLp_apply {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {σ : (Fin n → ℤ) → ℝ}
    {S : Finset (Fin n → ℤ)} (hσ : ∀ y ∉ S, σ y = 0) (f : Lp ℂ p (haarN n)) :
    multLp p σ f = ContinuousMap.toLp p (haarN n) ℂ (mult σ f) := by
  rw [multLp_eq_sum p hσ, mult_eq_sum hσ]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, coeff_apply, map_sum, map_smul, smul_smul]

private lemma norm_charN {n : ℕ} (y : Fin n → ℤ) : ‖charN y‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun x => (norm_charN_apply y x).le

private lemma norm_toLp_charN_le {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (y : Fin n → ℤ) :
    ‖ContinuousMap.toLp p (haarN n) ℂ (charN y)‖ ≤ 1 := by
  have hae : ∀ᵐ x ∂haarN n, ‖ContinuousMap.toLp p (haarN n) ℂ (charN y) x‖ ≤ 1 := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n) (charN y)] with x hx
    rw [hx, norm_charN_apply]
  have h := Lp.norm_le_of_ae_bound zero_le_one hae
  have hu : measureUnivNNReal (haarN n) = 1 := by simp [measureUnivNNReal]
  rw [hu] at h
  simpa only [NNReal.coe_one, Real.one_rpow, one_mul] using h

/-- "The norm of a multiplier is at most the `ℓ¹` norm of its symbol" (end of the proof of
Lemma 4.2), for a symbol of finite support and every `1 ≤ p ≤ ∞`. -/
theorem norm_multLp_le {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {σ : (Fin n → ℤ) → ℝ}
    (hσ : (Function.support σ).Finite) : ‖multLp p σ‖ ≤ ∑ᶠ y, |σ y| := by
  have h0 : ∀ y ∉ hσ.toFinset, σ y = 0 := fun y hy => by simpa using hy
  rw [multLp_eq_sum p h0, finsum_eq_sum_of_support_subset (s := hσ.toFinset)]
  · refine norm_sum_le_of_le _ fun y _ => ?_
    have h1 : ‖coeff (haarN n) p (charN y)‖ ≤ 1 :=
      (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans (norm_charN y)
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_mul h1 (norm_toLp_charN_le p y) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  · intro y hy
    by_contra h
    refine hy ?_
    have h : y ∉ hσ.toFinset := h
    simp only [h0 y h, abs_zero]

namespace Construction

variable {n N : ℕ} (D : Construction n N)

/-- The symbol of `Φ_l`: `∏_{i=1}^n (1 - |x_i|/R_l)_+`. -/
def phi (l : ℕ) (x : Fin n → ℤ) : ℝ := ∏ i, max (1 - |(x i : ℝ)| / (D.R l : ℝ)) 0

/-- The symbol `U_m = ∏_{l=m}^L Φ_l²` for `1 ≤ m ≤ L` and `U_m = 0` for `m ≤ 0` (the indices are
in `ℕ`, so `m ≤ 0` means `m = 0`). -/
def symU (m : ℕ) (x : Fin n → ℤ) : ℝ :=
  if m = 0 then 0 else ∏ l ∈ Finset.Icc m D.L, D.phi l x ^ 2

/-- The symbol `D_m = U_m - U_{m-1}` for `1 ≤ m ≤ L` and `D_0 = D_{L+1} = 0`. -/
def symD (m : ℕ) (x : Fin n → ℤ) : ℝ :=
  if 1 ≤ m ∧ m ≤ D.L then D.symU m x - D.symU (m - 1) x else 0

/-- The symbol `D̃_m = D_{m-1} + D_m + D_{m+1}` (used for `1 ≤ m ≤ L`). -/
def symDt (m : ℕ) (x : Fin n → ℤ) : ℝ := D.symD (m - 1) x + D.symD m x + D.symD (m + 1) x

/-- The symbol of the remainder `ℛ = T_A - ∑_{m=1}^L D̃_m T_{H_m} D_m`. It does not depend
on `p`. -/
def symE (x : Fin n → ℤ) : ℝ :=
  ind D.A x - ∑ m ∈ Finset.Icc 1 D.L, D.symDt m x * ind (D.H m) x * D.symD m x

/-- The remainder `ℛ` as an operator on `L^p(𝕋^n)`. -/
def remainder (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℂ p (haarN n) →L[ℂ] Lp ℂ p (haarN n) :=
  multLp p D.symE

private lemma phi_nonneg (l : ℕ) (x : Fin n → ℤ) : 0 ≤ D.phi l x :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

private lemma phi_le_one (l : ℕ) (x : Fin n → ℤ) : D.phi l x ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _ _ => le_max_right _ _) fun i _ => max_le ?_ zero_le_one
  have : 0 ≤ |(x i : ℝ)| / (D.R l : ℝ) := by positivity
  linarith

private lemma symU_zero (x : Fin n → ℤ) : D.symU 0 x = 0 := by simp only [symU, ite_true]

private lemma symU_nonneg (m : ℕ) (x : Fin n → ℤ) : 0 ≤ D.symU m x := by
  unfold symU
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun _ _ => sq_nonneg _

private lemma symU_le_one (m : ℕ) (x : Fin n → ℤ) : D.symU m x ≤ 1 := by
  unfold symU
  split_ifs
  · exact zero_le_one
  · exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _)
      fun l _ => pow_le_one₀ (D.phi_nonneg l x) (D.phi_le_one l x)

/-- `U_m = Φ_m² U_{m+1}` for `1 ≤ m < L`. -/
private lemma symU_eq_mul {m : ℕ} (h1 : 1 ≤ m) (hL : m < D.L) (x : Fin n → ℤ) :
    D.symU m x = D.phi m x ^ 2 * D.symU (m + 1) x := by
  have hI : Finset.Icc m D.L = insert m (Finset.Icc (m + 1) D.L) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  simp only [symU, show m ≠ 0 by omega, show m + 1 ≠ 0 by omega, ite_false]
  rw [hI, Finset.prod_insert (by simp)]

private lemma symU_mono (x : Fin n → ℤ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ D.L) :
    D.symU j x ≤ D.symU k x := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine (ih (by omega)).trans ?_
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [symU_zero]
      exact D.symU_nonneg _ x
    · rw [D.symU_eq_mul h (by omega)]
      exact mul_le_of_le_one_left (D.symU_nonneg _ x)
        (pow_le_one₀ (D.phi_nonneg k x) (D.phi_le_one k x))

private lemma symD_of_mem {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L) (x : Fin n → ℤ) :
    D.symD m x = D.symU m x - D.symU (m - 1) x := by
  rw [symD, ite_eq_left ⟨h1, hL⟩]

private lemma R_pos (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L) :
    0 < D.R m :=
  (Nat.zero_le _).trans_lt (D.N_le_and_lt_R hn hN m h1 hL).2

private lemma abs_coord_le (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ (absMax x : ℝ) := by
  exact_mod_cast abs_le_absMax x i

private lemma one_sub_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : 1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hp : ∏ i ∈ s, f i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma one_sub_phi_sq_le (l : ℕ) (x : Fin n → ℤ) :
    1 - D.phi l x ^ 2 ≤ 2 * (n : ℝ) * (absMax x : ℝ) / (D.R l : ℝ) := by
  have h0 := D.phi_nonneg l x
  have h1 := D.phi_le_one l x
  have h2 : 1 - D.phi l x ≤ (n : ℝ) * ((absMax x : ℝ) / (D.R l : ℝ)) := by
    refine (one_sub_prod_le Finset.univ _ (fun _ _ => le_max_right _ _) fun i _ => ?_).trans ?_
    · refine max_le ?_ zero_le_one
      have : 0 ≤ |(x i : ℝ)| / (D.R l : ℝ) := by positivity
      linarith
    · have h3 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          1 - max (1 - |(x i : ℝ)| / (D.R l : ℝ)) 0 ≤ (absMax x : ℝ) / (D.R l : ℝ) := by
        intro i _
        have h4 := le_max_left (1 - |(x i : ℝ)| / (D.R l : ℝ)) 0
        have h5 : |(x i : ℝ)| / (D.R l : ℝ) ≤ (absMax x : ℝ) / (D.R l : ℝ) :=
          div_le_div_of_nonneg_right (abs_coord_le x i) (Nat.cast_nonneg _)
        linarith
      refine (Finset.sum_le_sum h3).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
  have h6 : 2 * (n : ℝ) * (absMax x : ℝ) / (D.R l : ℝ) =
      2 * ((n : ℝ) * ((absMax x : ℝ) / (D.R l : ℝ))) := by ring
  rw [h6]
  nlinarith

/-- `R_{m+1} ≥ 2 R_m` (the sentence after (3.1)). -/
theorem two_mul_R_le (hn : 1 ≤ n) {m : ℕ} (h1 : 1 ≤ m) (hL : m < D.L) :
    2 * D.R m ≤ D.R (m + 1) := by
  have h := D.R_ge (m + 1) (by omega) hL
  rw [D.r_succ m h1 hL] at h
  refine le_trans ?_ h
  have e1 : 2 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have e2 : 1 ≤ (2 * D.R m + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have e3 : D.R m ≤ 16 * n * D.R m := Nat.le_mul_of_pos_left _ (by omega)
  exact Nat.mul_le_mul e1 (e3.trans (Nat.le_mul_of_pos_right _ e2))

/-- Property (a), `0 ≤ D_m ≤ 1`. -/
theorem symD_mem_Icc (m : ℕ) (x : Fin n → ℤ) : 0 ≤ D.symD m x ∧ D.symD m x ≤ 1 := by
  unfold symD
  split_ifs with h
  · have h1 := D.symU_mono x (Nat.sub_le m 1) h.2
    exact ⟨by linarith, by linarith [D.symU_le_one m x, D.symU_nonneg (m - 1) x]⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Property (a), the telescoping formula `D̃_m = U_{min(m+1,L)} - U_{m-2}` for `1 ≤ m ≤ L`. (For
`m = 1` subtraction in `ℕ` gives `U_0 = 0`, in agreement with `U_{-1} = 0` of the paper.) -/
theorem symDt_eq {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L) (x : Fin n → ℤ) :
    D.symDt m x = D.symU (min (m + 1) D.L) x - D.symU (m - 2) x := by
  have h0 : D.symD (m - 1) x = D.symU (m - 1) x - D.symU (m - 2) x := by
    rcases Nat.lt_or_ge m 2 with h | h
    · obtain rfl : m = 1 := by omega
      simp [symD]
    · rw [D.symD_of_mem (by omega) (by omega), Nat.sub_sub]
  have h2 : D.symD (m + 1) x = D.symU (min (m + 1) D.L) x - D.symU m x := by
    rcases Nat.lt_or_ge m D.L with h | h
    · rw [min_eq_left (by omega), D.symD_of_mem (m := m + 1) (by omega) h,
        Nat.add_sub_cancel]
    · obtain rfl : m = D.L := by omega
      rw [min_eq_right (by omega), symD, ite_eq_right (by omega), sub_self]
  rw [symDt, h0, D.symD_of_mem h1 hL, h2]
  ring

/-- Property (a), `0 ≤ D̃_m ≤ 1`. -/
theorem symDt_mem_Icc {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L) (x : Fin n → ℤ) :
    0 ≤ D.symDt m x ∧ D.symDt m x ≤ 1 := by
  constructor
  · exact add_nonneg (add_nonneg (D.symD_mem_Icc _ x).1 (D.symD_mem_Icc _ x).1)
      (D.symD_mem_Icc _ x).1
  · rw [D.symDt_eq h1 hL]
    linarith [D.symU_le_one (min (m + 1) D.L) x, D.symU_nonneg (m - 2) x]

/-- Property (b): `U_m(x) = 0` and `D_m(x) = 0` when `1 ≤ m ≤ L` and `|x| ≥ R_m`. -/
theorem symU_eq_zero_and_symD_eq_zero (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m)
    (hL : m ≤ D.L) {x : Fin n → ℤ} (hx : D.R m ≤ absMax x) :
    D.symU m x = 0 ∧ D.symD m x = 0 := by
  have hU : D.symU m x = 0 := by
    simp only [symU, show m ≠ 0 by omega, ite_false]
    refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩) ?_
    obtain ⟨i, hi⟩ := exists_abs_eq_absMax hn x
    have hphi : D.phi m x = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right ?_)
      have hR : (0 : ℝ) < D.R m := by exact_mod_cast D.R_pos hn hN h1 hL
      have h2 : (D.R m : ℝ) ≤ |(x i : ℝ)| := by
        have : (D.R m : ℤ) ≤ |x i| := by rw [hi]; exact_mod_cast hx
        exact_mod_cast this
      linarith [(one_le_div hR).mpr h2]
    rw [hphi]
    norm_num
  refine ⟨hU, ?_⟩
  have h2 := D.symU_mono x (Nat.sub_le m 1) hL
  rw [D.symD_of_mem h1 hL]
  linarith [D.symU_nonneg (m - 1) x]

private lemma sum_inv_R_le (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) : ∀ k, m ≤ k →
    k ≤ D.L → ∑ l ∈ Finset.Icc m k, ((D.R l : ℝ))⁻¹ ≤ 2 * ((D.R m : ℝ))⁻¹ - ((D.R k : ℝ))⁻¹ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    rw [Finset.Icc_self, Finset.sum_singleton]
    linarith
  | succ k hk ih =>
    intro hL
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ih := ih (by omega)
    have hpos : (0 : ℝ) < D.R k := by exact_mod_cast D.R_pos hn hN (h1.trans hk) (by omega)
    have h2 : 2 * (D.R k : ℝ) ≤ D.R (k + 1) := by
      exact_mod_cast D.two_mul_R_le hn (h1.trans hk) (by omega)
    have h3 : ((D.R (k + 1) : ℝ))⁻¹ ≤ (2 * (D.R k : ℝ))⁻¹ := inv_anti₀ (by positivity) h2
    rw [mul_inv] at h3
    linarith

/-- Property (c): `1 - U_m(x) ≤ ∑_{l ≥ m} 2n|x|/R_l ≤ 4n|x|/R_m` for `1 ≤ m ≤ L`. -/
theorem one_sub_symU_le (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L)
    (x : Fin n → ℤ) :
    1 - D.symU m x ≤ ∑ l ∈ Finset.Icc m D.L, 2 * (n : ℝ) * (absMax x : ℝ) / (D.R l : ℝ) ∧
    ∑ l ∈ Finset.Icc m D.L, 2 * (n : ℝ) * (absMax x : ℝ) / (D.R l : ℝ) ≤
      4 * (n : ℝ) * (absMax x : ℝ) / (D.R m : ℝ) := by
  constructor
  · simp only [symU, show m ≠ 0 by omega, ite_false]
    refine (one_sub_prod_le _ _ (fun _ _ => sq_nonneg _)
      fun l _ => pow_le_one₀ (D.phi_nonneg l x) (D.phi_le_one l x)).trans ?_
    exact Finset.sum_le_sum fun l _ => D.one_sub_phi_sq_le l x
  · have h := D.sum_inv_R_le hn hN h1 D.L hL le_rfl
    have h0 : (0 : ℝ) ≤ ((D.R D.L : ℝ))⁻¹ := by positivity
    simp only [div_eq_mul_inv]
    rw [← Finset.mul_sum]
    calc 2 * (n : ℝ) * (absMax x : ℝ) * ∑ l ∈ Finset.Icc m D.L, ((D.R l : ℝ))⁻¹
        ≤ 2 * (n : ℝ) * (absMax x : ℝ) * (2 * ((D.R m : ℝ))⁻¹) := by
          gcongr
          linarith
      _ = 4 * (n : ℝ) * (absMax x : ℝ) * ((D.R m : ℝ))⁻¹ := by ring

/-- `η_j 𝟏_{|x| ≤ r_j}`, where `η_j = 4 n r_j / R_j`. -/
private def bnd (j : ℕ) (x : Fin n → ℤ) : ℝ :=
  if absMax x ≤ D.M (D.c j) then 4 * (n : ℝ) * (D.M (D.c j) : ℝ) / (D.R j : ℝ) else 0

private lemma bnd_nonneg (j : ℕ) (x : Fin n → ℤ) : 0 ≤ D.bnd j x := by
  unfold bnd
  split_ifs
  · positivity
  · exact le_rfl

private lemma one_sub_symU_le_bnd (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L)
    {x : Fin n → ℤ} (hx : absMax x ≤ D.M (D.c m)) : 1 - D.symU m x ≤ D.bnd m x := by
  obtain ⟨a, b⟩ := D.one_sub_symU_le hn hN h1 hL x
  refine (a.trans b).trans ?_
  rw [bnd, ite_eq_left hx]
  have : (absMax x : ℝ) ≤ (D.M (D.c m) : ℝ) := by exact_mod_cast hx
  gcongr

private lemma ind_nonneg (B : Set (Fin n → ℤ)) (x : Fin n → ℤ) : 0 ≤ ind B x := by
  classical
  simp only [ind, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> norm_num

private lemma ind_le_one (B : Set (Fin n → ℤ)) (x : Fin n → ℤ) : ind B x ≤ 1 := by
  classical
  simp only [ind, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> norm_num

private lemma ind_of_mem {B : Set (Fin n → ℤ)} {x : Fin n → ℤ} (h : x ∈ B) : ind B x = 1 := by
  simp only [ind, Set.indicator_of_mem h, Pi.one_apply]

private lemma ind_of_notMem {B : Set (Fin n → ℤ)} {x : Fin n → ℤ} (h : x ∉ B) : ind B x = 0 := by
  simp only [ind, Set.indicator_of_notMem h]

private lemma absMax_le_M_of_mem_A (hn : 1 ≤ n) (hN : 1 ≤ N) (hL : 1 ≤ D.L) {x : Fin n → ℤ}
    (hx : x ∈ D.A) : absMax x ≤ D.M (D.c D.L) := by
  have h := D.absMax_le_of_mem_A hn hN hx
  simp only [r, show D.L ≠ 0 by omega, ite_false] at h
  exact_mod_cast h

/-- The estimate of the `m`-th term in the two ranges from the proof of Lemma 4.2. -/
private lemma abs_term_le (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L)
    (x : Fin n → ℤ) :
    |(D.symDt m x * ind (D.H m) x - ind D.A x) * D.symD m x| ≤
      (if 2 ≤ m then D.bnd (m - 1) x else 0) +
        (if m < D.L then D.bnd (m + 1) x else D.bnd D.L x) := by
  obtain ⟨hD0, hD1⟩ := D.symD_mem_Icc m x
  obtain ⟨ht0, ht1⟩ := D.symDt_mem_Icc h1 hL x
  have hb1 : 0 ≤ (if 2 ≤ m then D.bnd (m - 1) x else 0) := by
    split_ifs
    exacts [D.bnd_nonneg _ x, le_rfl]
  have hb2 : 0 ≤ (if m < D.L then D.bnd (m + 1) x else D.bnd D.L x) := by
    split_ifs
    exacts [D.bnd_nonneg _ x, D.bnd_nonneg _ x]
  rcases le_or_gt (D.R m) (absMax x) with hR | hR
  · rw [(D.symU_eq_zero_and_symD_eq_zero hn hN h1 hL hR).2, mul_zero, abs_zero]
    exact add_nonneg hb1 hb2
  by_cases hlo : D.r (m - 1) < (absMax x : ℤ)
  · -- the range `r_{m-1} < |x| < R_m`
    refine le_add_of_nonneg_of_le hb1 ?_
    have hiff := D.mem_A_iff_mem_H hn hN h1 hL x hlo hR
    by_cases hA : x ∈ D.A
    · rw [ind_of_mem hA, ind_of_mem (hiff.mp hA), mul_one, abs_mul, abs_of_nonneg hD0,
        abs_of_nonpos (by linarith)]
      have h2 : D.symU (m - 2) x = 0 := by
        rcases Nat.lt_or_ge m 3 with h | h
        · rw [show m - 2 = 0 by omega, symU_zero]
        · refine (D.symU_eq_zero_and_symD_eq_zero hn hN (by omega) (by omega) ?_).1
          have h3 := D.r_succ (m - 2) (by omega) (by omega)
          rw [show m - 2 + 1 = m - 1 by omega] at h3
          simp only [r, show m - 1 ≠ 0 by omega, ite_false, h3] at hlo
          omega
      have h4 := D.symDt_eq h1 hL x
      rw [h2, sub_zero] at h4
      have h5 : -(D.symDt m x - 1) * D.symD m x ≤ 1 - D.symU (min (m + 1) D.L) x := by
        rw [← h4]
        nlinarith
      refine h5.trans ?_
      split_ifs with hm
      · rw [min_eq_left (by omega)]
        refine D.one_sub_symU_le_bnd hn hN (by omega) hm ?_
        rw [D.r_succ m h1 hm]
        exact hR.le
      · rw [min_eq_right (by omega)]
        exact D.one_sub_symU_le_bnd hn hN (by omega) le_rfl
          (D.absMax_le_M_of_mem_A hn hN (by omega) hA)
    · rw [ind_of_notMem hA, ind_of_notMem fun h => hA (hiff.mpr h), mul_zero, sub_zero, zero_mul,
        abs_zero]
      exact hb2
  · -- the range `|x| ≤ r_{m-1}`, nonempty only for `m ≥ 2`
    refine le_add_of_le_of_nonneg ?_ hb2
    have hm : 2 ≤ m := by
      by_contra h
      simp only [r, show m - 1 = 0 by omega, ite_true] at hlo
      omega
    rw [ite_eq_left hm]
    have hx : absMax x ≤ D.M (D.c (m - 1)) := by
      simp only [r, show m - 1 ≠ 0 by omega, ite_false] at hlo
      omega
    refine le_trans ?_ (D.one_sub_symU_le_bnd hn hN (by omega) (by omega) hx)
    have h2 : D.symD m x ≤ 1 - D.symU (m - 1) x := by
      rw [D.symD_of_mem h1 hL]
      linarith [D.symU_le_one m x]
    refine le_trans ?_ h2
    rw [abs_mul, abs_of_nonneg hD0]
    refine mul_le_of_le_one_left hD0 (abs_le.mpr ?_)
    have h3 := mul_nonneg ht0 (ind_nonneg (D.H m) x)
    have h4 := (mul_le_mul ht1 (ind_le_one (D.H m) x) (ind_nonneg (D.H m) x) zero_le_one).trans_eq
      (one_mul 1)
    constructor <;> linarith [ind_nonneg D.A x, ind_le_one D.A x]

private lemma sum_symD (x : Fin n → ℤ) : ∀ k ≤ D.L,
    ∑ m ∈ Finset.Icc 1 k, D.symD m x = D.symU k x := by
  intro k
  induction k with
  | zero => intro _; simp [symU_zero]
  | succ k ih =>
    intro hk
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), D.symD_of_mem (by omega) hk,
      Nat.add_sub_cancel]
    ring

/-- The formula for the symbol of the remainder from the proof of Lemma 4.2:
`e = 𝟏_A (1 - U_L) - ∑_{m=1}^L (D̃_m 𝟏_{H_m} - 𝟏_A) D_m`. -/
theorem symE_eq (x : Fin n → ℤ) :
    D.symE x = ind D.A x * (1 - D.symU D.L x) -
      ∑ m ∈ Finset.Icc 1 D.L, (D.symDt m x * ind (D.H m) x - ind D.A x) * D.symD m x := by
  have h : ∑ m ∈ Finset.Icc 1 D.L, (D.symDt m x * ind (D.H m) x - ind D.A x) * D.symD m x =
      ∑ m ∈ Finset.Icc 1 D.L, D.symDt m x * ind (D.H m) x * D.symD m x -
        ind D.A x * D.symU D.L x := by
    rw [← D.sum_symD x D.L le_rfl, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h, symE]
  ring

private lemma sum_shift_down (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 (k + 1), (if 2 ≤ m then f (m - 1) else 0) = ∑ j ∈ Finset.Icc 1 k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel]

private lemma sum_shift_up (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, f (m + 1) + f 1 = ∑ j ∈ Finset.Icc 1 (k + 1), f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (b := k + 1) (by omega), ← ih]
    ring

/-- Each `η_j 𝟏_{|x| ≤ r_j}` occurs at most three times in the estimate of `|e(x)|`. -/
private lemma abs_symE_le (hn : 1 ≤ n) (hN : 1 ≤ N) (x : Fin n → ℤ) :
    |D.symE x| ≤ 3 * ∑ j ∈ Finset.Icc 1 D.L, D.bnd j x := by
  have hL : 1 ≤ D.L := by
    obtain ⟨m, h1, h2, -⟩ := D.exists_index IsNode.root
    omega
  have hfirst : |ind D.A x * (1 - D.symU D.L x)| ≤ D.bnd D.L x := by
    by_cases hA : x ∈ D.A
    · rw [ind_of_mem hA, one_mul, abs_of_nonneg (by linarith [D.symU_le_one D.L x])]
      exact D.one_sub_symU_le_bnd hn hN hL le_rfl (D.absMax_le_M_of_mem_A hn hN hL hA)
    · rw [ind_of_notMem hA, zero_mul, abs_zero]
      exact D.bnd_nonneg _ x
  have hsum : |∑ m ∈ Finset.Icc 1 D.L,
      (D.symDt m x * ind (D.H m) x - ind D.A x) * D.symD m x| ≤
      ∑ m ∈ Finset.Icc 1 D.L, (if 2 ≤ m then D.bnd (m - 1) x else 0) +
        ∑ m ∈ Finset.Icc 1 D.L, (if m < D.L then D.bnd (m + 1) x else D.bnd D.L x) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [Finset.mem_Icc] at hm
    exact D.abs_term_le hn hN hm.1 hm.2 x
  have htri := abs_sub (ind D.A x * (1 - D.symU D.L x))
    (∑ m ∈ Finset.Icc 1 D.L, (D.symDt m x * ind (D.H m) x - ind D.A x) * D.symD m x)
  rw [← D.symE_eq x] at htri
  obtain ⟨k, hk⟩ : ∃ k, D.L = k + 1 := ⟨D.L - 1, by omega⟩
  rw [hk] at htri hfirst hsum ⊢
  have e1 := sum_shift_down (fun j => D.bnd j x) k
  have e2 := sum_shift_up (fun j => D.bnd j x) k
  have e3 : ∑ m ∈ Finset.Icc 1 (k + 1),
      (if m < k + 1 then D.bnd (m + 1) x else D.bnd (k + 1) x) =
      ∑ m ∈ Finset.Icc 1 k, D.bnd (m + 1) x + D.bnd (k + 1) x := by
    rw [Finset.sum_Icc_succ_top (by omega), ite_eq_right (lt_irrefl _)]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [ite_eq_left (by omega)]
  have e4 := Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega) fun j => D.bnd j x
  have h1 := D.bnd_nonneg 1 x
  have h2 : 0 ≤ ∑ j ∈ Finset.Icc 1 k, D.bnd j x := Finset.sum_nonneg fun j _ => D.bnd_nonneg j x
  rw [e1, e3] at hsum
  linarith

/-- The cube `{|x| ≤ K}` as a finite set. -/
private def ball (n K : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) (K : ℤ)

private lemma mem_ball_of_le {K : ℕ} {x : Fin n → ℤ} (h : absMax x ≤ K) : x ∈ ball n K := by
  rw [ball, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have h2 := abs_le.mp (abs_le_absMax x i)
  constructor <;> omega

/-- `∑_x η_j 𝟏_{|x| ≤ r_j} ≤ η_j (2 r_j + 1)^n ≤ 2^{-j}/4`. -/
private lemma sum_bnd_le (hn : 1 ≤ n) (hN : 1 ≤ N) {j : ℕ} (h1 : 1 ≤ j) (hL : j ≤ D.L)
    (S : Finset (Fin n → ℤ)) : ∑ x ∈ S, D.bnd j x ≤ (1 / 2 : ℝ) ^ j / 4 := by
  classical
  have hR : (0 : ℝ) < D.R j := by exact_mod_cast D.R_pos hn hN h1 hL
  have hge : (2 : ℝ) ^ j * (16 * n * D.M (D.c j) * (2 * D.M (D.c j) + 1) ^ n) ≤ D.R j := by
    exact_mod_cast D.R_ge j h1 hL
  have hcard : ((S.filter fun x => absMax x ≤ D.M (D.c j)).card : ℝ) ≤
      (2 * (D.M (D.c j) : ℝ) + 1) ^ n := by
    have h2 : (S.filter fun x => absMax x ≤ D.M (D.c j)).card ≤ (2 * D.M (D.c j) + 1) ^ n := by
      refine (Finset.card_le_card fun x hx =>
        mem_ball_of_le (Finset.mem_filter.mp hx).2).trans ?_
      rw [ball, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      refine Nat.pow_le_pow_left ?_ n
      omega
    exact_mod_cast h2
  simp only [bnd]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ((S.filter fun x => absMax x ≤ D.M (D.c j)).card : ℝ) *
        (4 * (n : ℝ) * (D.M (D.c j) : ℝ) / (D.R j : ℝ))
      ≤ (2 * (D.M (D.c j) : ℝ) + 1) ^ n * (4 * (n : ℝ) * (D.M (D.c j) : ℝ) / (D.R j : ℝ)) := by
        gcongr
    _ = (2 : ℝ) ^ j * (16 * n * D.M (D.c j) * (2 * D.M (D.c j) + 1) ^ n) / D.R j *
        ((1 / 2 : ℝ) ^ j / 4) := by
        have h3 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-(4 * (n : ℝ) * (D.M (D.c j) : ℝ) *
          (2 * (D.M (D.c j) : ℝ) + 1) ^ n / D.R j)) * h3
    _ ≤ 1 * ((1 / 2 : ℝ) ^ j / 4) := by
        gcongr
        exact (div_le_one hR).mpr hge
    _ = (1 / 2 : ℝ) ^ j / 4 := one_mul _

private lemma sum_half_pow (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ j = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
    ring

/-- A common finite set containing `A` and the supports of all `D_m`. -/
private lemma exists_finset (hn : 1 ≤ n) (hN : 1 ≤ N) : ∃ S : Finset (Fin n → ℤ),
    (∀ x ∉ S, ind D.A x = 0) ∧ (∀ m, ∀ x ∉ S, D.symD m x = 0) ∧ ∀ x ∉ S, D.symE x = 0 := by
  classical
  let S := (D.finite_A hn hN).toFinset ∪ (Finset.Icc 1 D.L).biUnion fun m => ball n (D.R m)
  have hA : ∀ x ∉ S, ind D.A x = 0 := fun x hx => ind_of_notMem fun h =>
    hx (Finset.mem_union_left _ ((D.finite_A hn hN).mem_toFinset.mpr h))
  have hD : ∀ m, ∀ x ∉ S, D.symD m x = 0 := by
    intro m x hx
    by_cases hm : 1 ≤ m ∧ m ≤ D.L
    · refine (D.symU_eq_zero_and_symD_eq_zero hn hN hm.1 hm.2 ?_).2
      by_contra h
      exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨m, Finset.mem_Icc.mpr hm, mem_ball_of_le (not_le.mp h).le⟩))
    · rw [symD, ite_eq_right hm]
  refine ⟨S, hA, hD, fun x hx => ?_⟩
  rw [symE, hA x hx, Finset.sum_eq_zero fun m _ => by rw [hD m x hx, mul_zero], sub_zero]

/-- The symbol of the remainder has finite support and `∑_x |e(x)| ≤ 1`. -/
theorem symE_finite_and_sum_le_one (hn : 1 ≤ n) (hN : 1 ≤ N) :
    (Function.support D.symE).Finite ∧ ∑ᶠ x, |D.symE x| ≤ 1 := by
  obtain ⟨S, -, -, hE⟩ := D.exists_finset hn hN
  have hsub : Function.support D.symE ⊆ S := fun x hx => by
    by_contra h
    exact hx (hE x h)
  refine ⟨S.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun x hx => hsub fun h => hx (by
    simp only [h, abs_zero])]
  calc ∑ x ∈ S, |D.symE x| ≤ ∑ x ∈ S, 3 * ∑ j ∈ Finset.Icc 1 D.L, D.bnd j x :=
        Finset.sum_le_sum fun x _ => D.abs_symE_le hn hN x
    _ = 3 * ∑ j ∈ Finset.Icc 1 D.L, ∑ x ∈ S, D.bnd j x := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 3 * ∑ j ∈ Finset.Icc 1 D.L, (1 / 2 : ℝ) ^ j / 4 := by
        gcongr with j hj
        rw [Finset.mem_Icc] at hj
        exact D.sum_bnd_le hn hN hj.1 hj.2 S
    _ ≤ 1 := by
        rw [← Finset.sum_div, sum_half_pow]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ D.L := by positivity
        linarith

/-- The decomposition of Lemma 4.2 at the level of multipliers: for every function `f` (in
particular for a trigonometric polynomial) `T_A f = ∑_{m=1}^L D̃_m (T_{H_m} (D_m f)) + ℛ f`. -/
theorem mult_ind_A_eq (hn : 1 ≤ n) (hN : 1 ≤ N) (f : (Fin n → UnitAddCircle) → ℂ) :
    mult (ind D.A) f =
      ∑ m ∈ Finset.Icc 1 D.L, mult (D.symDt m) (mult (ind (D.H m)) (mult (D.symD m) f)) +
        mult D.symE f := by
  obtain ⟨S, hA, hD, hE⟩ := D.exists_finset hn hN
  rw [mult_eq_sum hA, mult_eq_sum hE]
  simp only [mult_eq_sum (hD _), mult_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul, ← add_smul]
  congr 1
  have h : (ind D.A y : ℂ) =
      ∑ m ∈ Finset.Icc 1 D.L, (D.symDt m y : ℂ) * (ind (D.H m) y : ℂ) * (D.symD m y : ℂ) +
        (D.symE y : ℂ) := by
    rw [symE]
    push_cast
    ring
  rw [h, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring

/-- **Lemma 4.2** (`lem:shells`), the decomposition: `T_A = ∑_{m=1}^L D̃_m T_{H_m} D_m + ℛ` on
`L^p(𝕋^n)`. `T p` is the same operator as in `Theorem_1_2`. For `f ∈ L^p` the function `D_m f` is a
trigonometric polynomial (the symbol of `D_m` has finite support), so `T_{H_m}` acts on a
polynomial, although `H_m` is in general infinite. -/
theorem T_A_eq (hn : 1 ≤ n) (hN : 1 ≤ N) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℂ p (haarN n)) :
    T p (D.finite_A hn hN).toFinset f =
      ∑ m ∈ Finset.Icc 1 D.L, ContinuousMap.toLp p (haarN n) ℂ
        (mult (D.symDt m) (mult (ind (D.H m)) (mult (D.symD m) f))) + D.remainder p f := by
  classical
  obtain ⟨S, hA, hD, hE⟩ := D.exists_finset hn hN
  have hT : T p (D.finite_A hn hN).toFinset f =
      ContinuousMap.toLp p (haarN n) ℂ (mult (ind D.A) f) := by
    have hA' : ∀ y ∉ (D.finite_A hn hN).toFinset, ind D.A y = 0 := fun y hy =>
      ind_of_notMem fun h => hy ((D.finite_A hn hN).mem_toFinset.mpr h)
    rw [T, multiplier_apply, mult_eq_sum hA', map_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [ind_of_mem ((D.finite_A hn hN).mem_toFinset.mp hy), Complex.ofReal_one, one_mul, map_smul,
      coeff_apply]
  rw [hT, D.mult_ind_A_eq hn hN, map_add, map_sum, remainder, multLp_apply p hE]

/-- **Lemma 4.2** (`lem:shells`), the remainder: `‖ℛ‖_{L^p → L^p} ≤ 1` for all `1 ≤ p ≤ ∞`. -/
theorem norm_remainder_le (hn : 1 ≤ n) (hN : 1 ≤ N) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖D.remainder p‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := D.symE_finite_and_sum_le_one hn hN
  exact (norm_multLp_le p h1).trans h2

end Construction

end Scales

/-! ## Lemma 2.1 (`lem:MZ`): the Marcinkiewicz–Zygmund inequality

The proof is as in the paper, via independent standard complex Gaussian variables `γ_a`: the
distribution of `∑_a γ_a z_a` is the same as that of `(∑_a |z_a|²)^{1/2} γ_1`. The lemma is
UNCONDITIONAL. -/

section MarcinkiewiczZygmund

/-- `∑_a γ_a z_a` has the same distribution as `(∑_a |z_a|²)^{1/2} γ_1`, where the `γ_a` are
independent standard complex Gaussian variables (here: the coordinates on a product of copies of
`ℂ` with the measure `stdGaussian ℂ`). Proof: both sides have the same characteristic function. -/
theorem map_sum_gaussian {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    (Measure.pi fun _ : ι => ProbabilityTheory.stdGaussian ℂ).map (fun ω => ∑ a, ω a * z a) =
      (ProbabilityTheory.stdGaussian ℂ).map (fun ζ => √(∑ a, ‖z a‖ ^ 2) • ζ) := by
  have hin : ∀ (w ζ t : ℂ), inner ℝ (ζ * w) t = inner ℝ ζ (conj w * t) := by
    intro w ζ t
    simp only [Complex.inner, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hs : 0 ≤ ∑ a, ‖z a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmeas : Measurable fun ω : ι → ℂ => ∑ a, ω a * z a := by fun_prop
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_smul, ProbabilityTheory.charFun_stdGaussian, charFun_apply,
    integral_map hmeas.aemeasurable (by fun_prop)]
  simp_rw [sum_inner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, hin]
  rw [integral_fintype_prod_eq_prod
    (fun a (ζ : ℂ) => Complex.exp ((inner ℝ ζ (conj (z a) * t) : ℝ) * Complex.I))]
  simp_rw [← charFun_apply, ProbabilityTheory.charFun_stdGaussian]
  rw [← Complex.exp_sum]
  congr 1
  have h : ∑ a, -‖conj (z a) * t‖ ^ 2 / 2 = -‖√(∑ a, ‖z a‖ ^ 2) • t‖ ^ 2 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hs,
      Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, RCLike.norm_conj, mul_pow]
  exact_mod_cast h

/-- `κ_p = 𝔼|γ_1|^p`. -/
private def kappa (P : ℝ) : ℝ≥0∞ := ∫⁻ ζ, ‖ζ‖ₑ ^ P ∂ProbabilityTheory.stdGaussian ℂ

private lemma kappa_ne_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) : kappa p.toReal ≠ ∞ :=
  (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp
    (ProbabilityTheory.IsGaussian.memLp_id
      (ProbabilityTheory.stdGaussian ℂ) p hp).eLpNorm_lt_top).ne

private lemma kappa_ne_zero {P : ℝ} (hP : 0 < P) : kappa P ≠ 0 := by
  intro h
  rw [kappa, lintegral_eq_zero_iff (by fun_prop)] at h
  have h1 : charFun (ProbabilityTheory.stdGaussian ℂ) 1 = 1 := by
    rw [charFun_apply]
    have h2 : ∀ᵐ ζ ∂ProbabilityTheory.stdGaussian ℂ,
        Complex.exp ((inner ℝ ζ (1 : ℂ) : ℝ) * Complex.I) = 1 := by
      filter_upwards [h] with ζ hζ
      have h3 : ζ = 0 := by
        have h4 : ‖ζ‖ₑ ^ P = 0 := hζ
        rw [ENNReal.rpow_eq_zero_iff_of_pos hP] at h4
        simpa using h4
      rw [h3, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [integral_congr_ae h2, integral_const, probReal_univ, one_smul]
  rw [ProbabilityTheory.charFun_stdGaussian] at h1
  have h5 := congrArg norm h1
  rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at h5
  norm_num at h5

/-- `𝔼|∑_a γ_a z_a|^p = κ_p (∑_a |z_a|²)^{p/2}`. -/
private lemma lintegral_sum_gaussian {ι : Type*} [Fintype ι] (z : ι → ℂ) {P : ℝ} (hP : 0 ≤ P) :
    ∫⁻ ω, ‖∑ a, ω a * z a‖ₑ ^ P ∂(Measure.pi fun _ : ι => ProbabilityTheory.stdGaussian ℂ) =
      kappa P * ‖√(∑ a, ‖z a‖ ^ 2)‖ₑ ^ P := by
  have hmeas : Measurable fun ω : ι → ℂ => ∑ a, ω a * z a := by fun_prop
  have h : ∫⁻ ζ, ‖ζ‖ₑ ^ P ∂((Measure.pi fun _ : ι => ProbabilityTheory.stdGaussian ℂ).map
      fun ω => ∑ a, ω a * z a) = ∫⁻ ζ, ‖ζ‖ₑ ^ P ∂((ProbabilityTheory.stdGaussian ℂ).map
      fun ζ => √(∑ a, ‖z a‖ ^ 2) • ζ) := by rw [map_sum_gaussian]
  rw [lintegral_map (by fun_prop) hmeas, lintegral_map (by fun_prop) (by fun_prop)] at h
  rw [h]
  simp_rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hP]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm, kappa]

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma eNorm_rpow (hp : p ≠ ∞) (h : Lp ℂ p μ) :
    ‖h‖ₑ ^ p.toReal = ∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable h),
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hP.ne', ENNReal.rpow_one]

/-- Tonelli: `κ_p ‖(∑_a |g_a|²)^{1/2}‖_p^p = 𝔼 ‖∑_a γ_a g_a‖_p^p`. -/
private lemma kappa_mul_lintegral [SFinite μ] (hp : p ≠ ∞) {ι : Type*} [Fintype ι]
    (g : ι → Lp ℂ p μ) :
    kappa p.toReal * ∫⁻ x, ‖√(∑ a, ‖g a x‖ ^ 2)‖ₑ ^ p.toReal ∂μ =
      ∫⁻ ω, ‖∑ a, ω a • g a‖ₑ ^ p.toReal
        ∂(Measure.pi fun _ : ι => ProbabilityTheory.stdGaussian ℂ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hg : ∀ a, Measurable (g a) := fun a => (Lp.stronglyMeasurable (g a)).measurable
  have hm : Measurable fun q : X × (ι → ℂ) => ∑ a, q.2 a * g a q.1 :=
    Finset.measurable_sum _ fun a _ =>
      ((measurable_pi_apply a).comp measurable_snd).mul ((hg a).comp measurable_fst)
  have hm2 : Measurable fun q : X × (ι → ℂ) => ‖∑ a, q.2 a * g a q.1‖ₑ ^ p.toReal := by
    fun_prop
  rw [← lintegral_const_mul' _ _ (kappa_ne_top hp0 hp)]
  simp_rw [← lintegral_sum_gaussian _ (ENNReal.toReal_nonneg (a := p))]
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [eNorm_rpow hp]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun a => ω a • g a,
    ae_all_iff.mpr fun a => Lp.coeFn_smul (ω a) (g a)] with x h1 h2
  rw [h1]
  simp only [h2, Pi.smul_apply, smul_eq_mul]

end

/-- Lemma 2.1 in a slightly more general form: an operator `W : L^p(μ) → L^p(ν)` between two
spaces, with s-finite (e.g. σ-finite) measures. -/
theorem marcinkiewicz_zygmund_general {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (W : Lp ℂ p μ →L[ℂ] Lp ℂ p ν) {ι : Type*} (S : Finset ι) (f : ι → Lp ℂ p μ) :
    eLpNorm (fun y => √(∑ a ∈ S, ‖W (f a) y‖ ^ 2)) p ν ≤
      ‖W‖ₑ * eLpNorm (fun x => √(∑ a ∈ S, ‖f a x‖ ^ 2)) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmf : ∀ a, Measurable (f a) := fun a => (Lp.stronglyMeasurable (f a)).measurable
  have hmW : ∀ a, Measurable (W (f a)) := fun a => (Lp.stronglyMeasurable (W (f a))).measurable
  have h1 : Measurable fun x => √(∑ a ∈ S, ‖f a x‖ ^ 2) :=
    (Finset.measurable_sum S fun a _ => (hmf a).norm.pow_const 2).sqrt
  have h2 : Measurable fun y => √(∑ a ∈ S, ‖W (f a) y‖ ^ 2) :=
    (Finset.measurable_sum S fun a _ => (hmW a).norm.pow_const 2).sqrt
  have key : ∫⁻ y, ‖√(∑ a ∈ S, ‖W (f a) y‖ ^ 2)‖ₑ ^ p.toReal ∂ν ≤
      ‖W‖ₑ ^ p.toReal * ∫⁻ x, ‖√(∑ a ∈ S, ‖f a x‖ ^ 2)‖ₑ ^ p.toReal ∂μ := by
    have e1 := kappa_mul_lintegral hp fun a : S => W (f a)
    have e2 := kappa_mul_lintegral hp fun a : S => f a
    have s1 : ∀ y, ∑ a : S, ‖W (f a) y‖ ^ 2 = ∑ a ∈ S, ‖W (f a) y‖ ^ 2 :=
      fun y => Finset.sum_coe_sort S fun a => ‖W (f a) y‖ ^ 2
    have s2 : ∀ x, ∑ a : S, ‖f a x‖ ^ 2 = ∑ a ∈ S, ‖f a x‖ ^ 2 :=
      fun x => Finset.sum_coe_sort S fun a => ‖f a x‖ ^ 2
    simp only [s1] at e1
    simp only [s2] at e2
    have hcancel : ∀ {u v : ℝ≥0∞}, kappa p.toReal * u ≤ kappa p.toReal * v → u ≤ v := by
      intro u v h
      have h' := mul_le_mul' (le_refl (kappa p.toReal)⁻¹) h
      rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (kappa_ne_zero hP)
        (kappa_ne_top hp0 hp), one_mul, one_mul] at h'
    refine hcancel ?_
    rw [e1, mul_left_comm, e2, ← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg hP.le eNorm_ne_top)]
    refine lintegral_mono fun ω => ?_
    have h3 : ∑ a : S, ω a • W (f a) = W (∑ a : S, ω a • f a) := by
      simp only [map_sum, map_smul]
    rw [h3, ← ENNReal.mul_rpow_of_nonneg _ _ hP.le]
    exact ENNReal.rpow_le_rpow (W.le_opENorm _) hP.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp h2.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp h1.aestronglyMeasurable]
  refine (ENNReal.rpow_le_rpow key (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP.ne', ENNReal.rpow_one]

/-- **Lemma 2.1** (`lem:MZ`, Marcinkiewicz–Zygmund). Let `W` be a bounded `ℂ`-linear operator on
the complex space `L^p(μ)`, `μ` σ-finite, `1 ≤ p < ∞`. Then for every finite family
`(f_a)_{a ∈ S}` in `L^p(μ)`
`‖(∑_a |W f_a|²)^{1/2}‖_p ≤ ‖W‖ ‖(∑_a |f_a|²)^{1/2}‖_p`.
The norms are written as `eLpNorm` in `[0, ∞]`; both are finite, see `memLp_sqrt_sum_sq`. -/
theorem marcinkiewicz_zygmund {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (W : Lp ℂ p μ →L[ℂ] Lp ℂ p μ)
    {ι : Type*} (S : Finset ι) (f : ι → Lp ℂ p μ) :
    eLpNorm (fun x => √(∑ a ∈ S, ‖W (f a) x‖ ^ 2)) p μ ≤
      ‖W‖ₑ * eLpNorm (fun x => √(∑ a ∈ S, ‖f a x‖ ^ 2)) p μ := by
  exact marcinkiewicz_zygmund_general hp W S f

/-- Check: the square function `(∑_a |f_a|²)^{1/2}` of a finite family in `L^p(μ)` belongs to
`L^p(μ)`, so both sides in `marcinkiewicz_zygmund` are finite. -/
theorem memLp_sqrt_sum_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} {ι : Type*}
    (S : Finset ι) (f : ι → Lp ℂ p μ) : MemLp (fun x => √(∑ a ∈ S, ‖f a x‖ ^ 2)) p μ := by
  have hm : ∀ a, Measurable (f a) := fun a => (Lp.stronglyMeasurable (f a)).measurable
  have h1 : Measurable fun x => √(∑ a ∈ S, ‖f a x‖ ^ 2) :=
    (Finset.measurable_sum S fun a _ => (hm a).norm.pow_const 2).sqrt
  refine (memLp_finsetSum S fun a _ => (Lp.memLp (f a)).norm).mono' h1.aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

/-- Lemma 2.1 in real numbers (from `marcinkiewicz_zygmund` and `memLp_sqrt_sum_sq`). -/
theorem marcinkiewicz_zygmund_toReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (W : Lp ℂ p μ →L[ℂ] Lp ℂ p μ)
    {ι : Type*} (S : Finset ι) (f : ι → Lp ℂ p μ) :
    (eLpNorm (fun x => √(∑ a ∈ S, ‖W (f a) x‖ ^ 2)) p μ).toReal ≤
      ‖W‖ * (eLpNorm (fun x => √(∑ a ∈ S, ‖f a x‖ ^ 2)) p μ).toReal := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top eNorm_ne_top (memLp_sqrt_sum_sq S f).eLpNorm_lt_top.ne)
    (marcinkiewicz_zygmund hp W S f)
  rwa [ENNReal.toReal_mul, toReal_eNorm] at h

end MarcinkiewiczZygmund

/-! ## Lemma 2.2 (`lem:BG`): square functions, CONDITIONALLY on two facts from the literature

Lemma 2.2 is proved under two explicit assumptions:
* `BurkholderBound p c`: Burkholder's inequality for real martingales and constant signs;
* `KhintchineBound p A`: the Kahane–Khintchine inequality for finite-dimensional `ℓ²`.

The second assumption is proved below: `kahane_khintchine` is the Kahane–Khintchine inequality for
Hilbert spaces, and it implies the existence of the constant `A` (`exists_khintchineBound`).
Lemma 2.2 does not use this; the proof is substituted only in Theorems 1.1 and 1.2.

A finite martingale `X_0, …, X_J` is the initial part of a martingale in the sense of Mathlib
indexed by `ℕ`; every finite martingale extends in this way by the constant `X_j = X_J` for `j > J`,
see `square_function_finite`. -/

section SquareFunction

/-- Martingale differences together with the initial term: `d_0 = X_0`,
`d_{j+1} = X_{j+1} - X_j`. -/
def mdiff {Ω E : Type*} [AddCommGroup E] (X : ℕ → Ω → E) : ℕ → Ω → E
  | 0 => X 0
  | j + 1 => fun ω => X (j + 1) ω - X j ω

/-- **Assumption from the literature (Burkholder's theorem on martingale transforms), not proved in
this file.** `BurkholderBound p c`: for every probability space, every REAL martingale `X` with
terms in `L^p`, every `J` and CONSTANT signs `ε_j = ±1`
`‖∑_{j=0}^J ε_j d_j‖_p ≤ c ‖∑_{j=0}^J d_j‖_p`, including the initial term `d_0 = X_0`.
For every `1 < p < ∞` such a `c` exists (Burkholder; the paper cites it after Bañuelos,
Theorem 1.1.1, where the multipliers are predictable and bounded by `1`; here only constant signs).
The probability spaces range over the universe `u`. -/
def BurkholderBound.{u} (p : ℝ≥0∞) (c : ℝ) : Prop :=
  ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ), Martingale X ℱ μ → (∀ j, MemLp (X j) p μ) →
    ∀ (J : ℕ) (ε : ℕ → ℝ), (∀ j, ε j = 1 ∨ ε j = -1) →
      eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω) p μ ≤
        ENNReal.ofReal c * eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ

/-- **Assumption from the literature (the Kahane–Khintchine inequality) for finite-dimensional
`ℓ²`.** `KhintchineBound p A`: for every finite type `ι`, every `k` and vectors `v_0, …, v_{k-1}`
in the complex space `ℓ²(ι)`
`A⁻¹ (∑_j ‖v_j‖²)^{p/2} ≤ 𝔼 ‖∑_j ε_j v_j‖^p ≤ A (∑_j ‖v_j‖²)^{p/2}`,
with one constant `A` for all dimensions and numbers of vectors. The expectation is the average over
all `2^k` choices of signs; a choice of signs is a subset `t ⊆ {0, …, k-1}`: `ε_j = 1` for `j ∈ t`
and `ε_j = -1` for `j ∉ t`. For every `0 < p < ∞` such an `A` exists; the paper (where `1 < p < ∞`)
cites van Neerven, Proposition 2.7, and the orthogonality of signs in `ℓ²`. The types `ι` range over
the universe `v`. -/
def KhintchineBound.{v} (p : ℝ≥0∞) (A : ℝ) : Prop :=
  ∀ (ι : Type v) [Fintype ι] (k : ℕ) (v : ℕ → EuclideanSpace ℂ ι),
    A⁻¹ * (∑ j ∈ Finset.range k, ‖v j‖ ^ 2) ^ (p.toReal / 2) ≤
      (∑ t ∈ (Finset.range k).powerset,
        ‖∑ j ∈ Finset.range k, (if j ∈ t then v j else -v j)‖ ^ p.toReal) / 2 ^ k ∧
    (∑ t ∈ (Finset.range k).powerset,
        ‖∑ j ∈ Finset.range k, (if j ∈ t then v j else -v j)‖ ^ p.toReal) / 2 ^ k ≤
      A * (∑ j ∈ Finset.range k, ‖v j‖ ^ 2) ^ (p.toReal / 2)

/-- The constant `b_p` of Lemma 2.2, explicitly: `b = max(1, A^{1/p} c)`, where `c` is the constant
of `BurkholderBound p c` and `A` the constant of `KhintchineBound p A`. (`max c 0` only so that the
definition makes sense for every `c ∈ ℝ`.) -/
def bBG (p : ℝ≥0∞) (c A : ℝ) : ℝ := max 1 (A ^ (1 / p.toReal) * max c 0)

/-- Check: `∑_{j=0}^J d_j = X_J`. -/
theorem sum_mdiff {Ω E : Type*} [AddCommGroup E] (X : ℕ → Ω → E) (J : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range (J + 1), mdiff X j ω = X J ω := by
  induction J with
  | zero => simp only [zero_add, Finset.sum_range_one, mdiff]
  | succ J ih => rw [Finset.sum_range_succ, ih, mdiff, add_sub_cancel]

/-- Check: the norm of the sum of differences and the norm of the square function are finite. -/
theorem memLp_square_function {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0∞} {X : ℕ → Ω → E} {J : ℕ} (hX : ∀ j ≤ J, MemLp (X j) p μ) :
    MemLp (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ ∧
      MemLp (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ := by
  have hd : ∀ j ∈ Finset.range (J + 1), MemLp (mdiff X j) p μ := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => exact hX 0 hjJ
    | succ j => exact (hX (j + 1) hjJ).sub (hX j (Nat.le_of_succ_le hjJ))
  refine ⟨memLp_finsetSum _ hd, ?_⟩
  have h1 : AEStronglyMeasurable
      (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun j hj => (hd j hj).aestronglyMeasurable.norm.pow 2)
  refine (memLp_finsetSum _ fun j hj => (hd j hj).norm).mono' h1 (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

/-- Adding a vector `v a` to a signed sum: half of the choices of signs give `x - v a`, and half
`x + v a`. -/
private lemma sum_powerset_insert_sign {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    (v : ι → H) {a : ι} {s : Finset ι} (ha : a ∉ s) (Φ : H → ℝ) (x : H) :
    ∑ t ∈ (insert a s).powerset, Φ (x + ∑ j ∈ insert a s, (if j ∈ t then v j else -v j)) =
      ∑ t ∈ s.powerset, Φ ((x - v a) + ∑ j ∈ s, (if j ∈ t then v j else -v j)) +
        ∑ t ∈ s.powerset, Φ ((x + v a) + ∑ j ∈ s, (if j ∈ t then v j else -v j)) := by
  rw [Finset.sum_powerset_insert ha]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
    rw [Finset.sum_insert ha, ite_eq_right hat]
    congr 1
    abel
  · refine Finset.sum_congr rfl fun t _ => ?_
    have h : ∑ j ∈ s, (if j ∈ insert a t then v j else -v j) =
        ∑ j ∈ s, (if j ∈ t then v j else -v j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      simp only [Finset.mem_insert, hja, false_or]
    rw [Finset.sum_insert ha, ite_eq_left (Finset.mem_insert_self a t), h]
    congr 1
    abel

/-- The two-point inequality. -/
private lemma two_point {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x v : H)
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    (‖x - v‖ ^ 2 + c) ^ r + (‖x + v‖ ^ 2 + c) ^ r ≤
      2 * (‖x‖ ^ 2 + c + 4 * Real.exp (r / 2) * ‖v‖ ^ 2) ^ r := by
  obtain ⟨A, hAdef⟩ : ∃ A, A = ‖x‖ ^ 2 + ‖v‖ ^ 2 + c := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = 2 * inner ℝ x v := ⟨_, rfl⟩
  have e1 : ‖x + v‖ ^ 2 + c = A + B := by rw [norm_add_sq_real, hAdef, hBdef]; ring
  have e2 : ‖x - v‖ ^ 2 + c = A - B := by rw [norm_sub_sq_real, hAdef, hBdef]; ring
  have hx := sq_nonneg ‖x‖
  have hv := sq_nonneg ‖v‖
  have hB : B ^ 2 ≤ 4 * ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x v) 2
    rw [sq_abs] at h
    rw [hBdef]
    nlinarith
  have hp : 0 ≤ A + B := by rw [← e1]; positivity
  have hm : 0 ≤ A - B := by rw [← e2]; positivity
  have he : 1 ≤ Real.exp (r / 2) := Real.one_le_exp (by positivity)
  rw [e1, e2]
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  rcases hA0.eq_or_lt with hA | hA
  · have hB0 : B = 0 := by linarith
    rw [← hA, hB0, sub_zero, add_zero, Real.zero_rpow hr.ne', add_zero]
    positivity
  obtain ⟨y, hy⟩ : ∃ y, y = B / A := ⟨_, rfl⟩
  have hBy : B = A * y := by rw [hy]; field_simp
  have hy2 : A * y ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
    have h1 : A * (A * y ^ 2) ≤ A * (4 * ‖v‖ ^ 2) := by
      have h2 : A * (A * y ^ 2) = B ^ 2 := by rw [hBy]; ring
      rw [h2]
      have h3 : ‖x‖ ^ 2 ≤ A := by rw [hAdef]; linarith
      nlinarith
    exact le_of_mul_le_mul_left h1 hA
  have hy1 : y ^ 2 ≤ 1 := by
    have h1 : A ^ 2 * y ^ 2 ≤ A ^ 2 * 1 := by
      have h2 : A ^ 2 * y ^ 2 = B ^ 2 := by rw [hBy]; ring
      rw [h2, hAdef]
      nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖v‖ ^ 2)]
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hp' : 0 ≤ 1 + y := by
    have : 0 ≤ A * (1 + y) := by rw [mul_add, mul_one, ← hBy]; exact hp
    exact nonneg_of_mul_nonneg_right this hA
  have hm' : 0 ≤ 1 - y := by
    have : 0 ≤ A * (1 - y) := by rw [mul_sub, mul_one, ← hBy]; exact hm
    exact nonneg_of_mul_nonneg_right this hA
  have h1 : (1 + y) ^ r ≤ Real.exp (y * r) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hp' (by linarith [Real.add_one_le_exp y]) hr.le
  have h2 : (1 - y) ^ r ≤ Real.exp (-(y * r)) := by
    rw [← neg_mul, Real.exp_mul]
    exact Real.rpow_le_rpow hm' (by linarith [Real.add_one_le_exp (-y)]) hr.le
  have h3 : Real.exp (y * r) + Real.exp (-(y * r)) ≤ 2 * Real.exp ((y * r) ^ 2 / 2) := by
    have := Real.cosh_le_exp_half_sq (y * r)
    rw [Real.cosh_eq] at this
    linarith
  have h4 : Real.exp ((y * r) ^ 2 / 2) = Real.exp (y ^ 2 * (r / 2)) ^ r := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have h5 : Real.exp (y ^ 2 * (r / 2)) ≤ 1 + y ^ 2 * (Real.exp (r / 2) - 1) := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (r / 2))
      (show 0 ≤ 1 - y ^ 2 by linarith) (sq_nonneg y) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    linarith
  have h6 : A * (1 + y ^ 2 * (Real.exp (r / 2) - 1)) ≤
      ‖x‖ ^ 2 + c + 4 * Real.exp (r / 2) * ‖v‖ ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_right hy2 (sub_nonneg.mpr he)
    rw [hAdef] at h7 ⊢
    nlinarith
  have h8 : 0 ≤ 1 + y ^ 2 * (Real.exp (r / 2) - 1) := by
    have := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr he)
    linarith
  calc (A - B) ^ r + (A + B) ^ r = A ^ r * ((1 + y) ^ r + (1 - y) ^ r) := by
        rw [hBy, show A - A * y = A * (1 - y) by ring, show A + A * y = A * (1 + y) by ring,
          Real.mul_rpow hA0 hm', Real.mul_rpow hA0 hp']
        ring
    _ ≤ A ^ r * (2 * (1 + y ^ 2 * (Real.exp (r / 2) - 1)) ^ r) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hA0 _)
        refine (add_le_add h1 h2).trans (h3.trans ?_)
        rw [h4]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.exp_nonneg _) h5 hr.le)
          zero_le_two
    _ = 2 * (A * (1 + y ^ 2 * (Real.exp (r / 2) - 1))) ^ r := by
        rw [Real.mul_rpow hA0 h8]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hA0 h8) h6 hr.le)
        zero_le_two

/-- Upper estimate for the moments of a signed sum. -/
private lemma sum_sign_rpow_le {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : ι → H) {r : ℝ} (hr : 0 < r) (s : Finset ι) : ∀ x : H,
    ∑ t ∈ s.powerset, (‖x + ∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ 2) ^ r ≤
      2 ^ s.card * (‖x‖ ^ 2 + 4 * Real.exp (r / 2) * ∑ j ∈ s, ‖v j‖ ^ 2) ^ r := by
  induction s using Finset.induction_on with
  | empty => intro x; simp
  | insert a s ha ih =>
    intro x
    rw [sum_powerset_insert_sign v ha (fun z => (‖z‖ ^ 2) ^ r) x, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha]
    have hc : 0 ≤ 4 * Real.exp (r / 2) * ∑ j ∈ s, ‖v j‖ ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left (two_point x (v a) hc hr)
      (show (0 : ℝ) ≤ 2 ^ s.card by positivity)
    have e : ‖x‖ ^ 2 + 4 * Real.exp (r / 2) * (‖v a‖ ^ 2 + ∑ j ∈ s, ‖v j‖ ^ 2) =
        ‖x‖ ^ 2 + 4 * Real.exp (r / 2) * ∑ j ∈ s, ‖v j‖ ^ 2 +
          4 * Real.exp (r / 2) * ‖v a‖ ^ 2 := by ring
    rw [e, pow_succ]
    linarith [ih (x - v a), ih (x + v a)]

/-- The second moment of a signed sum (equality). -/
private lemma sum_sign_sq {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : ι → H) (s : Finset ι) : ∀ x : H,
    ∑ t ∈ s.powerset, ‖x + ∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ 2 =
      2 ^ s.card * (‖x‖ ^ 2 + ∑ j ∈ s, ‖v j‖ ^ 2) := by
  induction s using Finset.induction_on with
  | empty => intro x; simp
  | insert a s ha ih =>
    intro x
    rw [sum_powerset_insert_sign v ha (fun z => ‖z‖ ^ 2) x, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha, ih, ih, norm_sub_sq_real, norm_add_sq_real, pow_succ]
    ring

/-- The moments of order 2 and 4 imply a lower estimate for the moment of order `2q`. -/
private lemma lower_moment {τ : Type*} (P : Finset τ) (w : τ → ℝ) (hw : ∀ t, 0 ≤ w t)
    {V σ K q : ℝ} (hPV : (P.card : ℝ) = V) (hσ : 0 < σ) (hK : 1 ≤ K) (hq : 0 < q)
    (h2 : ∑ t ∈ P, w t = V * σ) (h4 : ∑ t ∈ P, w t ^ 2 ≤ V * (K * σ) ^ 2) :
    V * σ ^ q ≤ (2 ^ q + 4 * K ^ 2) * ∑ t ∈ P, w t ^ q := by
  have hV : 0 ≤ V := by rw [← hPV]; positivity
  have hT : 0 ≤ ∑ t ∈ P, w t ^ q := Finset.sum_nonneg fun t _ => Real.rpow_nonneg (hw t) _
  have h2q : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos two_pos _
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have key : ∀ {E W : ℝ}, 0 < E → W * E ≤ E ^ (1 - q) * ∑ t ∈ P, w t ^ q →
      W * E ^ q ≤ ∑ t ∈ P, w t ^ q := by
    intro E W hE h
    have e : E ^ (1 - q) * E ^ q = E := by
      rw [← Real.rpow_add hE, sub_add_cancel, Real.rpow_one]
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hE (1 - q))
    calc E ^ (1 - q) * (W * E ^ q) = W * (E ^ (1 - q) * E ^ q) := by ring
      _ = W * E := by rw [e]
      _ ≤ _ := h
  have hsplit : ∀ {u : ℝ}, 0 < u → u ^ (1 - q) * u ^ q = u := by
    intro u hu
    rw [← Real.rpow_add hu, sub_add_cancel, Real.rpow_one]
  rcases le_total 1 q with hq1 | hq1
  · -- `q ≥ 1`, threshold `σ/2`
    have hE : 0 < σ / 2 := by positivity
    have hpt : ∀ t ∈ P, w t ≤ σ / 2 + (σ / 2) ^ (1 - q) * w t ^ q := by
      intro t _
      rcases le_or_gt (w t) (σ / 2) with h | h
      · have := mul_nonneg (Real.rpow_nonneg hE.le (1 - q)) (Real.rpow_nonneg (hw t) q)
        linarith
      · have h0 : 0 < w t := hE.trans h
        have h5 : w t ^ (1 - q) ≤ (σ / 2) ^ (1 - q) :=
          Real.rpow_le_rpow_of_nonpos hE h.le (by linarith)
        have h6 := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (hw t) q)
        rw [hsplit h0] at h6
        linarith
    have h7 := Finset.sum_le_sum hpt
    rw [h2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hPV, ← Finset.mul_sum] at h7
    have h8 := key (W := V) hE (by linarith)
    rw [Real.div_rpow hσ.le zero_le_two] at h8
    have h9 : V * σ ^ q ≤ 2 ^ q * ∑ t ∈ P, w t ^ q := by
      calc V * σ ^ q = 2 ^ q * (V * (σ ^ q / 2 ^ q)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h8 h2q.le
    nlinarith
  · -- `q ≤ 1`, threshold `2 K² σ`
    obtain ⟨E, hEdef⟩ : ∃ E, E = 2 * K ^ 2 * σ := ⟨_, rfl⟩
    have hE : 0 < E := by rw [hEdef]; positivity
    have hpt : ∀ t ∈ P, w t ≤ E ^ (1 - q) * w t ^ q + E⁻¹ * w t ^ 2 := by
      intro t _
      have h0 := mul_nonneg (Real.rpow_nonneg hE.le (1 - q)) (Real.rpow_nonneg (hw t) q)
      have h1 : 0 ≤ E⁻¹ * w t ^ 2 := by positivity
      rcases le_or_gt (w t) E with h | h
      · rcases (hw t).eq_or_lt with h3 | h3
        · linarith
        · have h5 : w t ^ (1 - q) ≤ E ^ (1 - q) :=
            Real.rpow_le_rpow h3.le h (by linarith)
          have h6 := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (hw t) q)
          rw [hsplit h3] at h6
          linarith
      · have h5 : w t ≤ E⁻¹ * w t ^ 2 := by
          rw [inv_mul_eq_div, le_div_iff₀ hE]
          nlinarith [hw t]
        linarith
    have h7 := Finset.sum_le_sum hpt
    rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h7
    have h10 : E⁻¹ * ∑ t ∈ P, w t ^ 2 ≤ V * σ / 2 := by
      rw [inv_mul_eq_div, div_le_iff₀ hE]
      refine h4.trans (le_of_eq ?_)
      rw [hEdef]
      ring
    have h11 : V / (4 * K ^ 2) * E = V * σ / 2 := by
      rw [hEdef]
      field_simp
      ring
    have h8 := key (W := V / (4 * K ^ 2)) hE (by rw [h11]; linarith)
    have h12 : σ ^ q ≤ E ^ q := by
      refine Real.rpow_le_rpow hσ.le ?_ hq.le
      rw [hEdef]
      nlinarith
    have h9 : V * σ ^ q ≤ 4 * K ^ 2 * ∑ t ∈ P, w t ^ q := by
      calc V * σ ^ q ≤ V * E ^ q := mul_le_mul_of_nonneg_left h12 hV
        _ = 4 * K ^ 2 * (V / (4 * K ^ 2) * E ^ q) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
    nlinarith

private lemma rpow_eq_sq_rpow {y : ℝ} (hy : 0 ≤ y) (p : ℝ) : y ^ p = (y ^ 2) ^ (p / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  congr 1
  push_cast
  ring

/-- **The Kahane–Khintchine inequality for Hilbert spaces** (unconditionally). For `0 < p < ∞`
there is `A ≥ 1`, depending only on `p`, such that for every real inner product space `H` and
finite family of vectors `(v_j)_{j ∈ s}`
`A⁻¹ (∑_j ‖v_j‖²)^{p/2} ≤ 𝔼 ‖∑_j ε_j v_j‖^p ≤ A (∑_j ‖v_j‖²)^{p/2}`.
The expectation is the average over all `2^{|s|}` choices of signs; a choice of signs is a subset
`t ⊆ s`: `ε_j = 1` for `j ∈ t` and `ε_j = -1` for `j ∉ t`. -/
theorem kahane_khintchine.{u, v} {p : ℝ} (hp : 0 < p) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (ι : Type u) [DecidableEq ι] (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (s : Finset ι) (v : ι → H),
      A⁻¹ * (∑ j ∈ s, ‖v j‖ ^ 2) ^ (p / 2) ≤
        (∑ t ∈ s.powerset, ‖∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ p) / 2 ^ s.card ∧
      (∑ t ∈ s.powerset, ‖∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ p) / 2 ^ s.card ≤
        A * (∑ j ∈ s, ‖v j‖ ^ 2) ^ (p / 2) := by
  have hq : 0 < p / 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * Real.exp (p / 2 / 2) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = 4 * Real.exp ((2 : ℝ) / 2) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have := Real.one_le_exp (show 0 ≤ p / 2 / 2 by positivity)
    linarith
  have hK21 : 1 ≤ K₂ := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 2 / 2 by norm_num)
    linarith
  have hKq : 0 < K ^ (p / 2) := Real.rpow_pos_of_pos (by linarith) _
  have h2q : 1 ≤ (2 : ℝ) ^ (p / 2) := Real.one_le_rpow one_le_two hq.le
  refine ⟨2 ^ (p / 2) + 4 * K₂ ^ 2 + K ^ (p / 2), by nlinarith [sq_nonneg K₂], ?_⟩
  intro ι _ H _ _ s v
  have hσ0 : 0 ≤ ∑ j ∈ s, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : (0 : ℝ) < 2 ^ s.card := by positivity
  have hrw : ∀ t : Finset ι, ‖∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ p =
      (‖∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ 2) ^ (p / 2) :=
    fun t => rpow_eq_sq_rpow (norm_nonneg _) p
  simp only [hrw]
  have hT0 : 0 ≤ ∑ t ∈ s.powerset,
      (‖∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ 2) ^ (p / 2) :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (sq_nonneg _) _
  have hup := sum_sign_rpow_le v hq s 0
  have h4 := sum_sign_rpow_le v two_pos s 0
  have h2 := sum_sign_sq v s 0
  simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ← hK, ← hK₂, Real.rpow_two] at hup h4 h2
  have hS0 := Real.rpow_nonneg hσ0 (p / 2)
  constructor
  · rw [le_div_iff₀ hN, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rcases hσ0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hq.ne', zero_mul]
      positivity
    · have h := lower_moment s.powerset
        (fun t => ‖∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ 2) (fun _ => sq_nonneg _)
        (V := 2 ^ s.card) (by rw [Finset.card_powerset]; push_cast; rfl) h0 hK21 hq h2 h4
      nlinarith
  · rw [div_le_iff₀ hN]
    rw [Real.mul_rpow (by linarith) hσ0] at hup
    have h5 : 0 ≤ (2 : ℝ) ^ (p / 2) + 4 * K₂ ^ 2 := by positivity
    have h6 : 0 ≤ (2 ^ (p / 2) + 4 * K₂ ^ 2) * (∑ j ∈ s, ‖v j‖ ^ 2) ^ (p / 2) * 2 ^ s.card := by
      positivity
    linarith

/-- Corollary of `kahane_khintchine`: the constant in `KhintchineBound` exists for every
`0 < p < ∞`. -/
theorem exists_khintchineBound.{v} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    ∃ A, KhintchineBound.{v} p A := by
  obtain ⟨A, -, hA⟩ := kahane_khintchine.{0, v} (ENNReal.toReal_pos hp0 hp)
  refine ⟨A, ?_⟩
  intro ι _ k v
  have h := hA ℕ (EuclideanSpace ℂ ι) (Finset.range k) v
  rwa [Finset.card_range] at h

/-- The constant in `KhintchineBound` is `≥ 1` (one unit vector). -/
private lemma KhintchineBound.one_le.{v} {p : ℝ≥0∞} {A : ℝ} (hK : KhintchineBound.{v} p A) :
    1 ≤ A := by
  have h := (hK PUnit.{v + 1} 1 fun _ => EuclideanSpace.single PUnit.unit 1).2
  have hn : ‖(EuclideanSpace.single PUnit.unit 1 : EuclideanSpace ℂ PUnit.{v + 1})‖ = 1 := by
    simp
  have ht : ∀ t : Finset ℕ, ‖∑ j ∈ Finset.range 1, (if j ∈ t then
      (EuclideanSpace.single PUnit.unit 1 : EuclideanSpace ℂ PUnit.{v + 1}) else
      -EuclideanSpace.single PUnit.unit 1)‖ ^ p.toReal = 1 := by
    intro t
    rw [Finset.sum_range_one]
    split_ifs
    · rw [hn, Real.one_rpow]
    · rw [norm_neg, hn, Real.one_rpow]
  simp only [ht] at h
  rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, Finset.sum_range_one, hn,
    one_pow, Real.one_rpow, mul_one] at h
  norm_num at h
  exact h

section Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `⟪g, y⟫` for a standard Gaussian `g` in `H` has the distribution of `‖y‖ ζ`, `ζ ~ N(0,1)`. -/
private lemma map_inner_gaussian [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (y : H) :
    (ProbabilityTheory.stdGaussian H).map (fun g => (inner ℝ g y : ℝ)) =
      (ProbabilityTheory.stdGaussian ℝ).map (fun ζ => ‖y‖ • ζ) := by
  have hcont : Continuous fun g : H => (inner ℝ g y : ℝ) := by fun_prop
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hin : ∀ g : H, inner ℝ (inner ℝ g y : ℝ) t = (inner ℝ g (t • y) : ℝ) := by
    intro g
    rw [real_inner_smul_right, Real.inner_apply, mul_comm]
  rw [charFun_map_smul, ProbabilityTheory.charFun_stdGaussian, charFun_apply,
    integral_map hcont.measurable.aemeasurable (by fun_prop)]
  simp_rw [hin]
  rw [← charFun_apply, ProbabilityTheory.charFun_stdGaussian, norm_smul, norm_smul, norm_norm,
    mul_comm ‖t‖]

/-- `𝔼|ζ|^P` for `ζ ~ N(0,1)`. -/
private def kappaR (P : ℝ) : ℝ≥0∞ := ∫⁻ ζ, ‖ζ‖ₑ ^ P ∂ProbabilityTheory.stdGaussian ℝ

private lemma kappaR_ne_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) : kappaR p.toReal ≠ ∞ :=
  (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp
    (ProbabilityTheory.IsGaussian.memLp_id
      (ProbabilityTheory.stdGaussian ℝ) p hp).eLpNorm_lt_top).ne

private lemma kappaR_ne_zero {P : ℝ} (hP : 0 < P) : kappaR P ≠ 0 := by
  intro h
  rw [kappaR, lintegral_eq_zero_iff (by fun_prop)] at h
  have h1 : charFun (ProbabilityTheory.stdGaussian ℝ) 1 = 1 := by
    rw [charFun_apply]
    have h2 : ∀ᵐ ζ ∂ProbabilityTheory.stdGaussian ℝ,
        Complex.exp ((inner ℝ ζ (1 : ℝ) : ℝ) * Complex.I) = 1 := by
      filter_upwards [h] with ζ hζ
      have h3 : ζ = 0 := by
        have h4 : ‖ζ‖ₑ ^ P = 0 := hζ
        rw [ENNReal.rpow_eq_zero_iff_of_pos hP] at h4
        simpa using h4
      rw [h3, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [integral_congr_ae h2, integral_const, probReal_univ, one_smul]
  rw [ProbabilityTheory.charFun_stdGaussian] at h1
  have h5 := congrArg norm h1
  rw [Complex.norm_exp, norm_one, norm_one, Real.exp_eq_one_iff] at h5
  norm_num at h5

/-- Tonelli: `𝔼_g ∫ |⟪g, Y⟫|^P dμ = κ ∫ ‖Y‖^P dμ`. -/
private lemma lintegral_inner_gaussian [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {Y : Ω → H}
    (hY : AEStronglyMeasurable Y μ) {P : ℝ} (hP : 0 ≤ P) :
    ∫⁻ g, ∫⁻ ω, ‖(inner ℝ g (Y ω) : ℝ)‖ₑ ^ P ∂μ ∂ProbabilityTheory.stdGaussian H =
      kappaR P * ∫⁻ ω, ‖Y ω‖ₑ ^ P ∂μ := by
  have : ProperSpace H := FiniteDimensional.proper ℝ H
  have h1 : AEStronglyMeasurable (fun z : H × Ω => (inner ℝ z.1 (Y z.2) : ℝ))
      ((ProbabilityTheory.stdGaussian H).prod μ) :=
    AEStronglyMeasurable.inner measurable_fst.aestronglyMeasurable hY.comp_snd
  have h2 : AEMeasurable (Function.uncurry fun (g : H) (ω : Ω) => ‖(inner ℝ g (Y ω) : ℝ)‖ₑ ^ P)
      ((ProbabilityTheory.stdGaussian H).prod μ) := h1.eNorm.pow_const P
  rw [lintegral_lintegral_swap h2]
  have h3 : ∀ y : H, ∫⁻ g, ‖(inner ℝ g y : ℝ)‖ₑ ^ P ∂ProbabilityTheory.stdGaussian H =
      kappaR P * ‖y‖ₑ ^ P := by
    intro y
    have hcont : Continuous fun g : H => (inner ℝ g y : ℝ) := by fun_prop
    have h : ∫⁻ ζ, ‖ζ‖ₑ ^ P ∂((ProbabilityTheory.stdGaussian H).map
        fun g => (inner ℝ g y : ℝ)) =
        ∫⁻ ζ, ‖ζ‖ₑ ^ P ∂((ProbabilityTheory.stdGaussian ℝ).map fun ζ => ‖y‖ • ζ) := by
      rw [map_inner_gaussian]
    rw [lintegral_map (by fun_prop) hcont.measurable, lintegral_map (by fun_prop) (by fun_prop)]
      at h
    rw [h]
    simp_rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hP, eNorm_norm]
    rw [lintegral_const_mul _ (by fun_prop), mul_comm, kappaR]
  simp_rw [h3]
  rw [lintegral_const_mul'' _ (hY.eNorm.pow_const P)]

private lemma eLpNorm_rpow_eq {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {Y : Ω → F}
    (hY : AEStronglyMeasurable Y μ) : eLpNorm Y p μ ^ p.toReal = ∫⁻ ω, ‖Y ω‖ₑ ^ p.toReal ∂μ := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hY, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hP.ne', ENNReal.rpow_one]

private lemma mdiff_inner {Ω : Type*} (X : ℕ → Ω → H) (g : H) (j : ℕ) (ω : Ω) :
    mdiff (fun j ω => (inner ℝ g (X j ω) : ℝ)) j ω = inner ℝ g (mdiff X j ω) := by
  cases j with
  | zero => rfl
  | succ j => simp only [mdiff, inner_sub_right]

variable [FiniteDimensional ℝ H]

private lemma martingale_inner {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → H} (hX : Martingale X ℱ μ) (hint : ∀ j, Integrable (X j) μ)
    (g : H) : Martingale (fun j ω => (inner ℝ g (X j ω) : ℝ)) ℱ μ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  refine ⟨fun j => (innerSL ℝ g).continuous.comp_stronglyMeasurable (hX.stronglyAdapted j),
    fun {i j} hij => ?_⟩
  exact ((innerSL ℝ g).comp_condExp_comm (hint j)).symm.trans
    ((hX.condExp_ae_eq hij).fun_comp (innerSL ℝ g))

/-- The transform of an `H`-valued martingale by constant signs has norm `≤ c`, with the same
constant as for real martingales. -/
private lemma lintegral_signed_le.{u} {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {c : ℝ}
    (hB : BurkholderBound.{u} p c) {Ω : Type u} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → H} (hX : Martingale X ℱ μ)
    (hL : ∀ j, MemLp (X j) p μ) (J : ℕ) {ε : ℕ → ℝ} (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    ∫⁻ ω, ‖∑ j ∈ Finset.range (J + 1), ε j • mdiff X j ω‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal c ^ p.toReal * ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ := by
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hd : ∀ j, MemLp (mdiff X j) p μ := by
    intro j
    cases j with
    | zero => exact hL 0
    | succ j => exact (hL (j + 1)).sub (hL j)
  have hS : MemLp (fun ω => ∑ j ∈ Finset.range (J + 1), ε j • mdiff X j ω) p μ :=
    memLp_finsetSum _ fun j _ => (hd j).const_smul (ε j)
  have hint : ∀ j, Integrable (X j) μ := fun j => (hL j).integrable hp1.le
  have hg : ∀ g : H,
      ∫⁻ ω, ‖(inner ℝ g (∑ j ∈ Finset.range (J + 1), ε j • mdiff X j ω) : ℝ)‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal c ^ p.toReal * ∫⁻ ω, ‖(inner ℝ g (X J ω) : ℝ)‖ₑ ^ p.toReal ∂μ := by
    intro g
    have h := hB Ω μ ℱ (fun j ω => (inner ℝ g (X j ω) : ℝ)) (martingale_inner hX hint g)
      (fun j => (innerSL ℝ g).comp_memLp' (hL j)) J ε hε
    have e1 : (fun ω => ∑ j ∈ Finset.range (J + 1),
        ε j * mdiff (fun j ω => (inner ℝ g (X j ω) : ℝ)) j ω) =
        fun ω => (inner ℝ g (∑ j ∈ Finset.range (J + 1), ε j • mdiff X j ω) : ℝ) := by
      funext ω
      simp only [inner_sum, real_inner_smul_right, mdiff_inner]
    simp only [sum_mdiff] at h
    rw [e1] at h
    have m1 : AEStronglyMeasurable
        (fun ω => (inner ℝ g (∑ j ∈ Finset.range (J + 1), ε j • mdiff X j ω) : ℝ)) μ :=
      ((innerSL ℝ g).comp_memLp' hS).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (fun ω => (inner ℝ g (X J ω) : ℝ)) μ :=
      ((innerSL ℝ g).comp_memLp' (hL J)).aestronglyMeasurable
    have h' := ENNReal.rpow_le_rpow h hP.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hP.le,
      eLpNorm_rpow_eq hp0 hp m1, eLpNorm_rpow_eq hp0 hp m2] at h'
  have h1 := lintegral_inner_gaussian hS.aestronglyMeasurable hP.le
  have h2 := lintegral_inner_gaussian (hL J).aestronglyMeasurable hP.le
  have h3 := lintegral_mono (μ := ProbabilityTheory.stdGaussian H) hg
  rw [h1, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hP.le ENNReal.ofReal_ne_top), h2,
    mul_left_comm] at h3
  have h4 := mul_le_mul' (le_refl (kappaR p.toReal)⁻¹) h3
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (kappaR_ne_zero hP)
    (kappaR_ne_top hp0 hp), one_mul, one_mul] at h4

/-- The transform `∑_{i ≤ j} ε_i d_i` is a martingale for the same filtration. -/
private lemma martingale_transform {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → H} (hX : Martingale X ℱ μ)
    (hint : ∀ j, Integrable (X j) μ) (ε : ℕ → ℝ) :
    Martingale (fun j ω => ∑ i ∈ Finset.range (j + 1), ε i • mdiff X i ω) ℱ μ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  have hdm : ∀ i j, i ≤ j → StronglyMeasurable[ℱ j] (mdiff X i) := by
    intro i j hij
    cases i with
    | zero => exact (hX.stronglyAdapted 0).mono (ℱ.mono hij)
    | succ i =>
      exact ((hX.stronglyAdapted (i + 1)).mono (ℱ.mono hij)).sub
        ((hX.stronglyAdapted i).mono (ℱ.mono ((Nat.le_succ i).trans hij)))
  have hdi : ∀ i, Integrable (mdiff X i) μ := by
    intro i
    cases i with
    | zero => exact hint 0
    | succ i => exact (hint (i + 1)).sub (hint i)
  refine martingale_of_condExp_sub_eq_zero_nat (fun j => ?_) (fun j => ?_) fun i => ?_
  · exact Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      (hdm i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_smul (ε i)
  · exact integrable_finsetSum _ fun i _ => (hdi i).smul (ε i)
  · have e : ((fun ω => ∑ k ∈ Finset.range (i + 1 + 1), ε k • mdiff X k ω) -
        fun ω => ∑ k ∈ Finset.range (i + 1), ε k • mdiff X k ω) =
        ε (i + 1) • (X (i + 1) - X i) := by
      funext ω
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_range_succ _ (i + 1),
        add_sub_cancel_left, mdiff]
    rw [e]
    filter_upwards [condExp_smul (ε (i + 1)) (X (i + 1) - X i) (ℱ i) (μ := μ),
      condExp_sub (hint (i + 1)) (hint i) (ℱ i), hX.condExp_ae_eq (Nat.le_succ i),
      hX.condExp_ae_eq (le_refl i)] with ω h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, sub_self, smul_zero, Pi.zero_apply]

private lemma eNorm_rpow_eq_ofReal {F : Type*} [NormedAddCommGroup F] (y : F) {P : ℝ}
    (hP : 0 ≤ P) : ‖y‖ₑ ^ P = ENNReal.ofReal (‖y‖ ^ P) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP]

private lemma eLpNorm_le_of_lintegral {Ω F G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] [NormedAddCommGroup G] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {Y : Ω → F} {Z : Ω → G} (hY : AEStronglyMeasurable Y μ) (hZ : AEStronglyMeasurable Z μ)
    {A c : ℝ} (hA : 0 ≤ A)
    (h : ∫⁻ ω, ‖Y ω‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal A * (ENNReal.ofReal c ^ p.toReal * ∫⁻ ω, ‖Z ω‖ₑ ^ p.toReal ∂μ)) :
    eLpNorm Y p μ ≤
      ENNReal.ofReal (bBG p c A) * eLpNorm Z p μ := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hPi : 0 ≤ 1 / p.toReal := by positivity
  rw [← eLpNorm_rpow_eq hp0 hp hY, ← eLpNorm_rpow_eq hp0 hp hZ] at h
  have h' := ENNReal.rpow_le_rpow h hPi
  rw [ENNReal.mul_rpow_of_nonneg _ _ hPi, ENNReal.mul_rpow_of_nonneg _ _ hPi,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hP.ne',
    ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_one, ← mul_assoc] at h'
  refine h'.trans (mul_le_mul' ?_ le_rfl)
  have hc : ENNReal.ofReal c = ENNReal.ofReal (max c 0) := by
    rcases le_total c 0 with h0 | h0
    · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
    · rw [max_eq_left h0]
  rw [hc, ENNReal.ofReal_rpow_of_nonneg hA hPi, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- Lemma 2.2 for martingales with values in a finite-dimensional real Hilbert space, with an
explicit constant. -/
private lemma square_function_core.{u} {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {c A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ (k : ℕ) (v : ℕ → H),
      A⁻¹ * (∑ j ∈ Finset.range k, ‖v j‖ ^ 2) ^ (p.toReal / 2) ≤
        (∑ t ∈ (Finset.range k).powerset,
          ‖∑ j ∈ Finset.range k, (if j ∈ t then v j else -v j)‖ ^ p.toReal) / 2 ^ k ∧
      (∑ t ∈ (Finset.range k).powerset,
          ‖∑ j ∈ Finset.range k, (if j ∈ t then v j else -v j)‖ ^ p.toReal) / 2 ^ k ≤
        A * (∑ j ∈ Finset.range k, ‖v j‖ ^ 2) ^ (p.toReal / 2))
    (hB : BurkholderBound.{u} p c) {Ω : Type u} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → H} (hX : Martingale X ℱ μ)
    (hL : ∀ j, MemLp (X j) p μ) (J : ℕ) :
    eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ ≤
        ENNReal.ofReal (bBG p c A) *
          eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ∧
      eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ≤
        ENNReal.ofReal (bBG p c A) *
          eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  have hint : ∀ j, Integrable (X j) μ := fun j => (hL j).integrable hp1.le
  obtain ⟨hmX, hmG⟩ := memLp_square_function (J := J) fun j _ => hL j
  simp only [sum_mdiff] at hmX ⊢
  have hd : ∀ j, MemLp (mdiff X j) p μ := by
    intro j
    cases j with
    | zero => exact hL 0
    | succ j => exact (hL (j + 1)).sub (hL j)
  -- the sum with the signs corresponding to the subset `t`
  let ε : Finset ℕ → ℕ → ℝ := fun t j => if j ∈ t then 1 else -1
  have hε : ∀ t j, ε t j = 1 ∨ ε t j = -1 := by
    intro t j
    by_cases h : j ∈ t
    · exact .inl (ite_eq_left h)
    · exact .inr (ite_eq_right h)
  let S : Finset ℕ → Ω → H := fun t ω => ∑ j ∈ Finset.range (J + 1), ε t j • mdiff X j ω
  have hSeq : ∀ t ω, S t ω =
      ∑ j ∈ Finset.range (J + 1), (if j ∈ t then mdiff X j ω else -mdiff X j ω) := by
    intro t ω
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ t
    · simp only [ε, h, ite_true, one_smul]
    · simp only [ε, h, ite_false, neg_smul, one_smul]
  have hSm : ∀ t j, MemLp (fun ω => ∑ i ∈ Finset.range (j + 1), ε t i • mdiff X i ω) p μ :=
    fun t j => memLp_finsetSum _ fun i _ => (hd i).const_smul (ε t i)
  obtain ⟨C, hC⟩ : ∃ C, C = ENNReal.ofReal c ^ p.toReal := ⟨_, rfl⟩
  have hup : ∀ t, ∫⁻ ω, ‖S t ω‖ₑ ^ p.toReal ∂μ ≤ C * ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ := fun t =>
    hC ▸ lintegral_signed_le hp1 hp hB hX hL J (hε t)
  -- the second inequality: `W_ε² = I`
  have hlow : ∀ t, ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ ≤ C * ∫⁻ ω, ‖S t ω‖ₑ ^ p.toReal ∂μ := by
    intro t
    have h := lintegral_signed_le hp1 hp hB (martingale_transform hX hint (ε t)) (hSm t) J (hε t)
    have e : ∀ ω, ∑ j ∈ Finset.range (J + 1), ε t j •
        mdiff (fun j ω => ∑ i ∈ Finset.range (j + 1), ε t i • mdiff X i ω) j ω = X J ω := by
      intro ω
      rw [← sum_mdiff X J ω]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : mdiff (fun j ω => ∑ i ∈ Finset.range (j + 1), ε t i • mdiff X i ω) j ω =
          ε t j • mdiff X j ω := by
        cases j with
        | zero => simp only [mdiff, zero_add, Finset.sum_range_one]
        | succ j =>
          change ∑ i ∈ Finset.range (j + 1 + 1), ε t i • mdiff X i ω -
            ∑ i ∈ Finset.range (j + 1), ε t i • mdiff X i ω = _
          rw [Finset.sum_range_succ _ (j + 1), add_sub_cancel_left]
      rw [e1, smul_smul]
      rcases hε t j with h | h <;> rw [h] <;> norm_num
    simp only [e] at h
    exact hC ▸ h
  -- Kahane–Khintchine pointwise
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0∞, V = 2 ^ (J + 1) := ⟨_, rfl⟩
  have hV0 : V ≠ 0 := by rw [hV]; exact pow_ne_zero _ two_ne_zero
  have hVt : V ≠ ∞ := by rw [hV]; exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hVr : V = ENNReal.ofReal (2 ^ (J + 1)) := by
    rw [hV, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hGr : ∀ ω, ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal =
      ENNReal.ofReal ((∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2) ^ (p.toReal / 2)) := by
    intro ω
    have h0 : 0 ≤ ∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [eNorm_rpow_eq_ofReal _ hP.le, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      rpow_eq_sq_rpow (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  have hSr : ∀ ω, ∑ t ∈ (Finset.range (J + 1)).powerset, ‖S t ω‖ₑ ^ p.toReal =
      ENNReal.ofReal (∑ t ∈ (Finset.range (J + 1)).powerset, ‖∑ j ∈ Finset.range (J + 1),
        (if j ∈ t then mdiff X j ω else -mdiff X j ω)‖ ^ p.toReal) := by
    intro ω
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _]
    exact Finset.sum_congr rfl fun t _ => by rw [eNorm_rpow_eq_ofReal _ hP.le, hSeq]
  have hK1 : ∀ ω, V * ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal ≤
      ENNReal.ofReal A * ∑ t ∈ (Finset.range (J + 1)).powerset, ‖S t ω‖ₑ ^ p.toReal := by
    intro ω
    have h := (hA (J + 1) fun j => mdiff X j ω).1
    rw [le_div_iff₀ (by positivity), inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hA0] at h
    rw [hGr, hSr, hVr, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA0.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hK2 : ∀ ω, ∑ t ∈ (Finset.range (J + 1)).powerset, ‖S t ω‖ₑ ^ p.toReal ≤
      V * (ENNReal.ofReal A *
        ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal) := by
    intro ω
    have h := (hA (J + 1) fun j => mdiff X j ω).2
    rw [div_le_iff₀ (by positivity)] at h
    rw [hGr, hSr, hVr, ← ENNReal.ofReal_mul hA0.le, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hSae : ∀ t, AEMeasurable (fun ω => ‖S t ω‖ₑ ^ p.toReal) μ := fun t =>
    (hSm t J).aestronglyMeasurable.eNorm.pow_const _
  have hcard : ∀ I : ℝ≥0∞, ∑ _t ∈ (Finset.range (J + 1)).powerset, I = V * I := by
    intro I
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, nsmul_eq_mul, hV]
    push_cast
    rfl
  have hcancel : ∀ {a b : ℝ≥0∞}, V * a ≤ V * b → a ≤ b := by
    intro a b h
    have h' := mul_le_mul' (le_refl V⁻¹) h
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul, one_mul] at h'
  constructor
  · refine eLpNorm_le_of_lintegral hp0 hp hmX.aestronglyMeasurable hmG.aestronglyMeasurable
      hA0.le (hcancel ?_)
    rw [← hC]
    calc V * ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ
        = ∑ _t ∈ (Finset.range (J + 1)).powerset, ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ := (hcard _).symm
      _ ≤ ∑ t ∈ (Finset.range (J + 1)).powerset, C * ∫⁻ ω, ‖S t ω‖ₑ ^ p.toReal ∂μ :=
          Finset.sum_le_sum fun t _ => hlow t
      _ = C * ∫⁻ ω, ∑ t ∈ (Finset.range (J + 1)).powerset, ‖S t ω‖ₑ ^ p.toReal ∂μ := by
          rw [← Finset.mul_sum, lintegral_finsetSum' _ fun t _ => hSae t]
      _ ≤ C * ∫⁻ ω, V * (ENNReal.ofReal A *
            ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal) ∂μ :=
          mul_le_mul' le_rfl (lintegral_mono hK2)
      _ = V * (ENNReal.ofReal A * (C *
            ∫⁻ ω, ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal ∂μ)) := by
          rw [lintegral_const_mul' _ _ hVt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          ring
  · refine eLpNorm_le_of_lintegral hp0 hp hmG.aestronglyMeasurable hmX.aestronglyMeasurable
      hA0.le (hcancel ?_)
    rw [← hC]
    calc V * ∫⁻ ω, ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal ∂μ
        = ∫⁻ ω, V * ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal ∂μ :=
          (lintegral_const_mul' _ _ hVt).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal A *
            ∑ t ∈ (Finset.range (J + 1)).powerset, ‖S t ω‖ₑ ^ p.toReal ∂μ := lintegral_mono hK1
      _ = ENNReal.ofReal A *
            ∑ t ∈ (Finset.range (J + 1)).powerset, ∫⁻ ω, ‖S t ω‖ₑ ^ p.toReal ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum' _ fun t _ => hSae t]
      _ ≤ ENNReal.ofReal A * ∑ _t ∈ (Finset.range (J + 1)).powerset,
            C * ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun t _ => hup t)
      _ = V * (ENNReal.ofReal A * (C * ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ)) := by
          rw [hcard]
          ring

end Core

/-- **Lemma 2.2** (`lem:BG`), CONDITIONALLY on `BurkholderBound p c` and `KhintchineBound p A`.
Let `b = bBG p c A ≥ 1`; the constant depends only on `p, c, A`. For every dimension (finite type
`ι`), every probability space, filtration, length `J` and martingale `X` with values in the complex
space `ℓ²(ι)` and terms in `L^p`
`b⁻¹ ‖∑_j d_j‖_{L^p(ℓ²)} ≤ ‖(∑_j ‖d_j‖²)^{1/2}‖_p ≤ b ‖∑_j d_j‖_{L^p(ℓ²)}`, `j = 0, …, J`. -/
theorem square_function.{u, v} {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {c A : ℝ}
    (hB : BurkholderBound.{u} p c) (hK : KhintchineBound.{v} p A) : 1 ≤ bBG p c A ∧
    ∀ (ι : Type v) [Fintype ι] (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → EuclideanSpace ℂ ι),
      Martingale X ℱ μ → (∀ j, MemLp (X j) p μ) → ∀ J : ℕ,
      (ENNReal.ofReal (bBG p c A))⁻¹ *
          eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ ≤
        eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ∧
      eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ≤
        ENNReal.ofReal (bBG p c A) *
          eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ := by
  have hb : 1 ≤ bBG p c A := le_max_left _ _
  refine ⟨hb, ?_⟩
  intro ι _ Ω mΩ μ _ ℱ X hX hL J
  obtain ⟨h1, h2⟩ := square_function_core hp1 hp hK.one_le (fun k v => hK ι k v) hB hX hL J
  refine ⟨?_, h2⟩
  have hb0 : ENNReal.ofReal (bBG p c A) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    exact zero_lt_one.trans_le hb
  have h3 := mul_le_mul' (le_refl (ENNReal.ofReal (bBG p c A))⁻¹) h1
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hb0 ENNReal.ofReal_ne_top, one_mul] at h3

/-- Lemma 2.2 for a finite martingale `X_0, …, X_J`: conditions only for the indices `≤ J`. The same
two assumptions from the literature and the same constant `bBG p c A` as in `square_function`. -/
theorem square_function_finite.{u, v} {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {c A : ℝ}
    (hB : BurkholderBound.{u} p c) (hK : KhintchineBound.{v} p A) :
    ∀ (ι : Type v) [Fintype ι] (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (J : ℕ) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → EuclideanSpace ℂ ι),
      (∀ j ≤ J, StronglyMeasurable[ℱ j] (X j)) →
      (∀ i j, i ≤ j → j ≤ J → μ[X j | ℱ i] =ᵐ[μ] X i) → (∀ j ≤ J, MemLp (X j) p μ) →
      (ENNReal.ofReal (bBG p c A))⁻¹ *
          eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ ≤
        eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ∧
      eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ≤
        ENNReal.ofReal (bBG p c A) *
          eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ := by
  intro ι _ Ω mΩ μ _ J ℱ X hs hc hL
  -- extension by the constant `X_J`
  let Y : ℕ → Ω → EuclideanSpace ℂ ι := fun j => X (min j J)
  have hY : Martingale Y ℱ μ := by
    refine ⟨fun j => (hs _ (min_le_right j J)).mono (ℱ.mono (min_le_left j J)),
      fun {i j} hij => ?_⟩
    rcases le_or_gt i J with hi | hi
    · have h1 := hc i (min j J) (le_min hij hi) (min_le_right j J)
      simpa only [Y, min_eq_left hi] using h1
    · have hj : J ≤ j := hi.le.trans hij
      simp only [Y, min_eq_right hi.le, min_eq_right hj]
      rw [condExp_of_stronglyMeasurable (ℱ.le i) ((hs J le_rfl).mono (ℱ.mono hi.le))
        ((hL J le_rfl).integrable hp1.le)]
  have hd : ∀ j ∈ Finset.range (J + 1), mdiff Y j = mdiff X j := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => simp only [mdiff, Y, Nat.zero_min]
    | succ j => simp only [mdiff, Y, min_eq_left hjJ, min_eq_left (Nat.le_of_succ_le hjJ)]
  have h1 := (square_function hp1 hp hB hK).2 ι Ω μ ℱ Y hY (fun j => hL _ (min_le_right j J)) J
  have e1 : (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff Y j ω) =
      fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω :=
    funext fun ω => Finset.sum_congr rfl fun j hj => by rw [hd j hj]
  have e2 : (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff Y j ω‖ ^ 2)) =
      fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2) :=
    funext fun ω => congrArg _ (Finset.sum_congr rfl fun j hj => by rw [hd j hj])
  rwa [e1, e2] at h1

end SquareFunction

/-! ## Check of the assumptions from the literature at `p = 2`

`RieszBound`, `BurkholderBound` and `KhintchineBound` are hypotheses of Lemmas 2.2 and 2.3. For
`p = 2` each of them is proved here directly, with the constant `1`. This is a consistency check of
the definitions at ONE point `p = 2`, not a proof of the assumptions for other `p`. -/

section AssumptionsAtTwo

private lemma norm_sq_sum_fourier (S : Finset ℤ) (a : ℤ → ℂ) :
    ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
      (∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ)))‖ ^ 2 = ∑ k ∈ S, ‖a k‖ ^ 2 := by
  have h := (AddCircle.orthonormal_fourier (T := 1)).inner_sum a a S
  have e : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
      (∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) =
      ∑ k ∈ S, a k • AddCircle.fourierLp (T := 1) 2 k := by
    simp only [map_sum, map_smul]
  have h2 : ∀ k, conj (a k) * a k = ((‖a k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2, ← Complex.ofReal_sum] at h
  rw [e, @norm_sq_eq_re_inner ℂ]
  exact (congrArg RCLike.re h).trans (Complex.ofReal_re _)

/-- Check: the Riesz assumption holds for `p = 2` with the constant `1` (orthonormality of the
characters). This is not a proof of the assumption for other `p`. -/
theorem rieszBound_two : RieszBound 2 1 := by
  intro S a
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_sum_fourier, norm_sq_sum_fourier]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => sq_nonneg _

/-- Check: the Kahane–Khintchine assumption holds for `p = 2` with the constant `1`: the second
moment is an equality (parallelogram identity). This is not a proof of the assumption for
other `p`. -/
theorem khintchineBound_two.{v} : KhintchineBound.{v} 2 1 := by
  intro ι _ k v
  have h := sum_sign_sq v (Finset.range k) 0
  simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.card_range] at h
  have e : (∑ t ∈ (Finset.range k).powerset,
      ‖∑ j ∈ Finset.range k, (if j ∈ t then v j else -v j)‖ ^ (2 : ℝ≥0∞).toReal) / 2 ^ k =
      ∑ j ∈ Finset.range k, ‖v j‖ ^ 2 := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [h, mul_div_cancel_left₀ _ (by positivity)]
  rw [e, ENNReal.toReal_ofNat, div_self two_ne_zero, Real.rpow_one, inv_one, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- Orthogonality of martingale differences: `∫ (∑_j ε_j d_j)² = ∑_j ∫ d_j²` for `ε_j = ±1`. -/
private lemma integral_sq_signed {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hL : ∀ j, MemLp (X j) 2 μ) {ε : ℕ → ℝ} (hε : ∀ j, ε j = 1 ∨ ε j = -1) (J : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω) ^ 2 ∂μ =
      ∑ j ∈ Finset.range (J + 1), ∫ ω, mdiff X j ω ^ 2 ∂μ := by
  have hint : ∀ j, Integrable (X j) μ := fun j => (hL j).integrable one_le_two
  have hd : ∀ j, MemLp (mdiff X j) 2 μ := by
    intro j
    cases j with
    | zero => exact hL 0
    | succ j => exact (hL (j + 1)).sub (hL j)
  have hsq : ∀ j, ε j ^ 2 = 1 := fun j => by rcases hε j with h | h <;> rw [h] <;> norm_num
  induction J with
  | zero =>
    simp only [zero_add, Finset.sum_range_one]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [mul_pow, hsq, one_mul]
  | succ J ih =>
    obtain ⟨Y, hYdef⟩ : ∃ Y : Ω → ℝ,
        Y = fun ω => ∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω := ⟨_, rfl⟩
    have hYm : StronglyMeasurable[ℱ J] Y := by
      have h := (martingale_transform hX hint ε).stronglyAdapted J
      rw [hYdef]
      exact h
    have hYL : MemLp Y 2 μ := by
      rw [hYdef]
      exact memLp_finsetSum _ fun j _ => (hd j).const_mul (ε j)
    have hYD : Integrable (Y * mdiff X (J + 1)) μ := hYL.integrable_mul (hd (J + 1))
    have hDi : Integrable (mdiff X (J + 1)) μ := (hd (J + 1)).integrable one_le_two
    have hD0 : μ[mdiff X (J + 1) | ℱ J] =ᵐ[μ] 0 := by
      have e : mdiff X (J + 1) = X (J + 1) - X J := rfl
      rw [e]
      filter_upwards [condExp_sub (hint (J + 1)) (hint J) (ℱ J),
        hX.condExp_ae_eq (Nat.le_succ J), hX.condExp_ae_eq (le_refl J)] with ω h2 h3 h4
      rw [h2, Pi.sub_apply, h3, h4, sub_self, Pi.zero_apply]
    have hcross : ∫ ω, Y ω * mdiff X (J + 1) ω ∂μ = 0 := by
      have h1 := integral_condExp (ℱ.le J) (μ := μ) (f := Y * mdiff X (J + 1))
      have h2 : μ[Y * mdiff X (J + 1) | ℱ J] =ᵐ[μ] 0 := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left hYm hYD hDi, hD0] with ω h3 h4
        rw [h3, Pi.mul_apply, h4, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae h2] at h1
      simpa using h1.symm
    have hY2 : Integrable (fun ω => Y ω ^ 2) μ := hYL.integrable_sq
    have hD2 : Integrable (fun ω => mdiff X (J + 1) ω ^ 2) μ := (hd (J + 1)).integrable_sq
    have hYD' : Integrable (fun ω => 2 * ε (J + 1) * (Y ω * mdiff X (J + 1) ω)) μ :=
      hYD.const_mul _
    have e : ∀ ω, (∑ j ∈ Finset.range (J + 1 + 1), ε j * mdiff X j ω) ^ 2 =
        Y ω ^ 2 + 2 * ε (J + 1) * (Y ω * mdiff X (J + 1) ω) + mdiff X (J + 1) ω ^ 2 := by
      intro ω
      rw [Finset.sum_range_succ, hYdef]
      linear_combination mdiff X (J + 1) ω ^ 2 * hsq (J + 1)
    simp only [e]
    have s1 : ∫ ω, (Y ω ^ 2 + 2 * ε (J + 1) * (Y ω * mdiff X (J + 1) ω) +
        mdiff X (J + 1) ω ^ 2) ∂μ =
        ∫ ω, (Y ω ^ 2 + 2 * ε (J + 1) * (Y ω * mdiff X (J + 1) ω)) ∂μ +
          ∫ ω, mdiff X (J + 1) ω ^ 2 ∂μ := integral_add (hY2.add hYD') hD2
    rw [s1, integral_add hY2 hYD', integral_const_mul, hcross, mul_zero, add_zero,
      Finset.sum_range_succ _ (J + 1), ← ih, hYdef]

/-- Check: the Burkholder assumption holds for `p = 2` with the constant `1`, in the full generality
of the definition (orthogonality of martingale differences in `L²`). This is not a proof of the
assumption for other `p`. -/
theorem burkholderBound_two.{u} : BurkholderBound.{u} 2 1 := by
  intro Ω mΩ μ _ ℱ X hX hL J ε hε
  have hd : ∀ j, MemLp (mdiff X j) 2 μ := by
    intro j
    cases j with
    | zero => exact hL 0
    | succ j => exact (hL (j + 1)).sub (hL j)
  have h1 := integral_sq_signed hX hL hε J
  have h2 := integral_sq_signed hX hL (ε := fun _ => 1) (fun _ => .inl rfl) J
  simp only [one_mul] at h2
  have m1 : MemLp (fun ω => ∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω) 2 μ :=
    memLp_finsetSum _ fun j _ => (hd j).const_mul (ε j)
  have m2 : MemLp (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) 2 μ :=
    memLp_finsetSum _ fun j _ => hd j
  rw [ENNReal.ofReal_one, one_mul,
    m1.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    m2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [h1, h2]

end AssumptionsAtTwo

/-! ## Proposition 5.1 (`prop:main`): statement and steps 1–3 without norm estimates

In this section Proposition 5.1 is STATED (`Proposition_5_1`); the proof, conditional on three
assumptions from the literature, is in the section `MainProof`. Proved here are those parts of the
proof which do not require the assumptions from the literature:
* step 1: recentring and formula (5.1) for `H_m - ĉ_m`;
* step 2: one filtration `σ(θ_i, …, θ_n)` for all `m`, conditional expectations and martingale
  differences as multipliers;
* step 3 without estimates: every wall is a modulation of one operator `P_0`, that is, the
  decomposition into four terms `P_w`.

Coordinates are numbered from `0`, so `i` of the paper is `i + 1` here. -/

section MainEstimate

/-- The constant `v_p = 4 ρ_p b_p²` of Proposition 5.1, where `b_p = bBG p c A`. -/
def vMain (p : ℝ≥0∞) (ρ c A : ℝ) : ℝ := 4 * ρ * bBG p c A ^ 2

/-- **Proposition 5.1** (`prop:main`), the STATEMENT only, under three explicit assumptions from the
literature. For trigonometric polynomials `g_1, …, g_L` on `𝕋^n`
`‖(∑_m |T_{H_m} g_m|²)^{1/2}‖_p ≤ v_p ‖(∑_m |g_m|²)^{1/2}‖_p`, `v_p = 4 ρ b²`.
`T_{H_m}` is `mult (ind (D.H m))`, acting on trigonometric polynomials. -/
def Proposition_5_1 : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ → ∀ ρ c A : ℝ,
    RieszBound p ρ → BurkholderBound.{0} p c → KhintchineBound.{0} p A →
    ∀ (n N : ℕ), 1 ≤ n → 1 ≤ N → ∀ (D : Construction n N)
      (g : ℕ → C(Fin n → UnitAddCircle, ℂ)), (∀ m ∈ Finset.Icc 1 D.L, IsTrigPoly (g m)) →
      eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (ind (D.H m)) (g m) θ‖ ^ 2)) p
          (haarN n) ≤
        ENNReal.ofReal (vMain p ρ c A) *
          eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) p (haarN n)

/-! ### Calculus of multipliers on trigonometric polynomials -/

theorem IsTrigPoly.mult {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f)
    (σ : (Fin n → ℤ) → ℝ) : IsTrigPoly (mult σ f) := by
  obtain ⟨S, a, rfl⟩ := hf
  exact ⟨S, fun y => (σ y : ℂ) * a y, mult_sum σ S a⟩

theorem IsTrigPoly.charN_mul {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f)
    (w : Fin n → ℤ) : IsTrigPoly (charN (-w) * f) := by
  obtain ⟨S, a, rfl⟩ := hf
  exact ⟨_, _, charN_mul_sum w S a⟩

/-- The composition of multipliers has as symbol the product of the symbols. -/
theorem mult_mult {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f)
    (σ τ : (Fin n → ℤ) → ℝ) : mult σ (mult τ f) = mult (fun y => σ y * τ y) f := by
  obtain ⟨S, a, rfl⟩ := hf
  rw [mult_sum τ S a, mult_sum σ S fun y => (τ y : ℂ) * a y, mult_sum _ S a]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  rw [mul_assoc]

/-- `mult σ f` depends only on the values of `σ` on the spectrum of `f`. -/
theorem mult_congr {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} {σ τ : (Fin n → ℤ) → ℝ}
    (h : ∀ y, fhat f y ≠ 0 → σ y = τ y) : mult σ f = mult τ f := by
  refine finsum_congr fun y => ?_
  by_cases hy : fhat f y = 0
  · have hy' : ∫ x, f x * conj (charN y x) ∂haarN n = 0 := hy
    rw [hy', mul_zero, mul_zero]
  · rw [h y hy]

/-- The spectrum of `mult σ f`. -/
theorem fhat_mult {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f)
    (σ : (Fin n → ℤ) → ℝ) (y : Fin n → ℤ) : fhat (mult σ f) y = (σ y : ℂ) * fhat f y := by
  obtain ⟨S, a, rfl⟩ := hf
  rw [mult_sum σ S a, fhat_sum S (fun y => (σ y : ℂ) * a y), fhat_sum]
  split_ifs
  · rfl
  · rw [mul_zero]

/-- The multiplier with symbol `1` is the identity. -/
theorem mult_one {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) :
    mult (fun _ => 1) f = f := by
  obtain ⟨S, a, rfl⟩ := hf
  rw [mult_sum _ S a]
  simp only [Complex.ofReal_one, one_mul]

/-- `P_w` of Lemma 2.3 as a `mult`. -/
theorem lexProj_eq_mult {n : ℕ} (w : Fin n → ℤ) (f : C(Fin n → UnitAddCircle, ℂ)) :
    lexProj w f = mult (fun y => if toLex y ≥ toLex w then 1 else 0) f := by
  refine finsum_congr fun y => ?_
  by_cases h : toLex y ≥ toLex w
  · simp only [h, ite_true, Complex.ofReal_one, one_mul]
    rfl
  · simp only [h, ite_false, Complex.ofReal_zero, zero_mul]

/-- Shift of the symbol: `T_σ g = χ_w T_{σ(· + w)} (χ_{-w} g)`. -/
theorem mult_eq_charN_mul {n : ℕ} (w : Fin n → ℤ) (σ : (Fin n → ℤ) → ℝ)
    {g : C(Fin n → UnitAddCircle, ℂ)} (hg : IsTrigPoly g) :
    mult σ g =
      charN w * mult (fun y => σ (y + w)) (charN (-w) * g : C(Fin n → UnitAddCircle, ℂ)) := by
  obtain ⟨S, a, rfl⟩ := hg
  rw [charN_mul_sum, mult_sum, mult_sum, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_add_cancel]
  rw [mul_smul_comm, ← charN_add, add_sub_cancel]

/-! ### Step 1: recentring -/

/-- The set `{y ≠ 0 : i(y) = i}`: the first nonzero coordinate of `y` is `y_i`. -/
def firstAt {n : ℕ} (i : Fin n) : Set (Fin n → ℤ) := {y | (∀ l < i, y l = 0) ∧ y i ≠ 0}

/-- Every `y ≠ 0` belongs to exactly one `firstAt i`. -/
theorem existsUnique_firstAt {n : ℕ} {y : Fin n → ℤ} (hy : y ≠ 0) : ∃! i, y ∈ firstAt i := by
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | y i ≠ 0} (Function.ne_iff.mp hy)
  refine ⟨i, ⟨fun j hj => not_not.mp fun h => hmin j h hj, hi⟩, fun j hj => ?_⟩
  rcases lt_trichotomy j i with h | h | h
  · exact absurd (not_not.mp fun h' => hmin j h' h) hj.2
  · exact h
  · exact absurd (hj.1 i h) hi

namespace Construction

variable {n N : ℕ} (D : Construction n N)

/-- `ĉ_m ∈ ℤ^n`: the sequence `c_m` completed by zeros. -/
def cHat (m : ℕ) : Fin n → ℤ := fun l => ((D.c m)[(l : ℕ)]?).getD 0

/-- The set `H_m - ĉ_m`. -/
def Hc (m : ℕ) : Set (Fin n → ℤ) := {y | y + D.cHat m ∈ D.H m}

/-- The sets `J^m_i` of the formula after (5.1); `c = c_m` has length `k`:
`[-M_{c_{<i}} - c_i, -1]` for `i ≤ k`, `[-r_m, r_m] \ {0}` for `i = k + 1`, `ℤ \ {0}` for
`i > k + 1` (here `i` is numbered from `0`). -/
def JSet (m : ℕ) (i : Fin n) : Set ℤ :=
  if h : (i : ℕ) < (D.c m).length then
    Set.Icc (-(D.M ((D.c m).take i) : ℤ) - (D.c m)[(i : ℕ)]) (-1)
  else if (i : ℕ) = (D.c m).length then {a | |a| ≤ D.r m ∧ a ≠ 0} else {a | a ≠ 0}

/-- `|h_m| = |g_m|` for `h_m = χ_{-ĉ_m} g_m`. -/
theorem norm_recenter (m : ℕ) (g : C(Fin n → UnitAddCircle, ℂ)) (θ : Fin n → UnitAddCircle) :
    ‖(charN (-D.cHat m) * g) θ‖ = ‖g θ‖ := by
  rw [mul_apply, norm_mul, norm_charN_apply, one_mul]

/-- `|T_{H_m} g_m| = |T_{H_m - ĉ_m} h_m|` for `h_m = χ_{-ĉ_m} g_m`. -/
theorem norm_mult_H_eq (m : ℕ) {g : C(Fin n → UnitAddCircle, ℂ)} (hg : IsTrigPoly g)
    (θ : Fin n → UnitAddCircle) :
    ‖mult (ind (D.H m)) g θ‖ =
      ‖mult (ind (D.Hc m)) (charN (-D.cHat m) * g : C(Fin n → UnitAddCircle, ℂ)) θ‖ := by
  rw [mult_eq_charN_mul (D.cHat m) (ind (D.H m)) hg, mul_apply, norm_mul, norm_charN_apply, one_mul]
  rfl

private lemma pre_eq_take_iff (m : ℕ) (y : Fin n → ℤ) {i : ℕ} (hi : i ≤ (D.c m).length)
    (hin : i ≤ n) :
    pre (y + D.cHat m) i = (D.c m).take i ↔ ∀ l : Fin n, (l : ℕ) < i → y l = 0 := by
  constructor
  · intro h l hl
    have h2 := congrArg (fun t : List ℤ => t[(l : ℕ)]?) h
    have hlk : (l : ℕ) < (D.c m).length := hl.trans_le hi
    simp only [Construction.getElem?_pre _ hl l.isLt, List.getElem?_take, hl, ite_true,
      List.getElem?_eq_getElem hlk, Option.some_inj, Pi.add_apply, cHat, Option.getD_some] at h2
    linarith
  · intro h
    refine List.ext_getElem? fun l => ?_
    rcases Nat.lt_or_ge l i with hl | hl
    · have hlk : l < (D.c m).length := hl.trans_le hi
      have h0 := h ⟨l, hl.trans_le hin⟩ hl
      simp only [Construction.getElem?_pre _ hl (hl.trans_le hin), List.getElem?_take, hl, ite_true,
        List.getElem?_eq_getElem hlk, Pi.add_apply, cHat, Option.getD_some, h0, zero_add]
    · rw [List.getElem?_eq_none (by rw [Construction.length_pre _ hin]; exact hl),
        List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-- **Formula (5.1)**: `H_m - ĉ_m = {0} ∪ {y ≠ 0 : y_{i(y)} ∈ J^m_{i(y)}}` for `1 ≤ m ≤ L`. -/
theorem Hc_eq (hn : 1 ≤ n) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L) :
    D.Hc m = {0} ∪ {y | ∃ i, y ∈ firstAt i ∧ y i ∈ D.JSet m i} := by
  have hk : (D.c m).length < n := (Construction.isNode_spec hn (D.enum.mapsTo ⟨h1, hL⟩)).1
  have hr : D.r m = D.M (D.c m) := by simp [r, Nat.one_le_iff_ne_zero.mp h1]
  have hck : ∀ h : (D.c m).length < n, D.cHat m ⟨(D.c m).length, h⟩ = 0 := by
    intro h
    simp only [cHat, List.getElem?_eq_none le_rfl, Option.getD_none]
  have hci : ∀ (i : ℕ) (hi : i < (D.c m).length) (hin : i < n),
      D.cHat m ⟨i, hin⟩ = (D.c m)[i] := by
    intro i hi hin
    simp only [cHat, List.getElem?_eq_getElem hi, Option.getD_some]
  have hfull : pre (0 : Fin n → ℤ) 0 = [] := by simp [pre]
  ext y
  constructor
  · rintro (⟨i, hi, hin, hpre, hlow, hup⟩ | ⟨hpre, hk', hle⟩)
    · right
      have h0 := (D.pre_eq_take_iff m y hi.le hin.le).mp hpre
      rw [Pi.add_apply, hci i hi hin] at hlow hup
      refine ⟨⟨i, hin⟩, ⟨fun l hl => h0 l hl, by omega⟩, ?_⟩
      rw [JSet, dite_eq_left hi]
      exact ⟨by linarith, by omega⟩
    · have hpre' : pre (y + D.cHat m) (D.c m).length = (D.c m).take (D.c m).length := by
        rw [hpre, List.take_length]
      have h0 := (D.pre_eq_take_iff m y le_rfl hk.le).mp hpre'
      rw [Pi.add_apply, hck hk', add_zero] at hle
      by_cases hy : y = 0
      · exact .inl hy
      right
      obtain ⟨i, hi, -⟩ := existsUnique_firstAt hy
      have hik : ¬ (i : ℕ) < (D.c m).length := fun h => hi.2 (h0 i h)
      refine ⟨i, hi, ?_⟩
      rw [JSet, dite_eq_right hik]
      split_ifs with h
      · have hi' : i = ⟨(D.c m).length, hk'⟩ := Fin.ext h
        exact ⟨by rw [hi']; exact hle, hi.2⟩
      · exact hi.2
  · rintro (hy | ⟨i, hi, hJ⟩)
    · have hy : y = 0 := hy
      refine .inr ⟨?_, hk, ?_⟩
      · have h := (D.pre_eq_take_iff m y le_rfl hk.le).mpr fun l _ => by rw [hy]; rfl
        rwa [List.take_length] at h
      · rw [Pi.add_apply, hck hk, hy, hr]
        simp
    · rw [JSet] at hJ
      split_ifs at hJ with h1' h2'
      · refine .inl ⟨i, h1', i.isLt, ?_, ?_, ?_⟩
        · exact (D.pre_eq_take_iff m y h1'.le i.isLt.le).mpr fun l hl => hi.1 l hl
        · rw [Pi.add_apply, hci i h1' i.isLt]
          have := hJ.1
          simp only [Fin.eta]
          linarith
        · rw [Pi.add_apply, hci i h1' i.isLt]
          have := hJ.2
          simp only [Fin.eta]
          linarith
      all_goals
        refine .inr ⟨?_, hk, ?_⟩
        · have h := (D.pre_eq_take_iff m y le_rfl hk.le).mpr fun l hl =>
            hi.1 l (Fin.lt_def.mpr (by omega))
          rwa [List.take_length] at h
        · rw [Pi.add_apply, hck hk, add_zero]
          first
          | (have hi' : i = ⟨(D.c m).length, hk⟩ := Fin.ext h2'
             rw [← hi']; exact hJ.1)
          | (rw [hi.1 ⟨(D.c m).length, hk⟩ (Fin.lt_def.mpr (by simp only; omega)), hr]
             simp)

end Construction

/-! ### Step 2: one filtration for all `m` -/

/-- The projection `θ ↦ (θ_l)_l` onto the coordinates `l` (from `0`) with `n ≤ l + j`, that is,
onto the last `j` coordinates. -/
def tailMap (n j : ℕ) (θ : Fin n → UnitAddCircle) :
    {l : Fin n // n ≤ (l : ℕ) + j} → UnitAddCircle :=
  fun l => θ l

private lemma measurable_tailMap (n j : ℕ) : Measurable (tailMap n j) :=
  Measurable.of_eval fun l => measurable_pi_apply (l : Fin n)

/-- The filtration of step 2: `ℱ_j = σ(the last j coordinates of θ)`. In the notation of the paper
`ℱ_{n-i+1} = σ(θ_i, …, θ_n)`; it increases with `j`, that is, as `i` decreases. `ℱ_0` is trivial,
and `ℱ_n` is all coordinates. The filtration does not depend on `m`. -/
def tailFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin n → UnitAddCircle)) where
  seq j := MeasurableSpace.comap (tailMap n j) inferInstance
  mono' := by
    rintro i j hij _ ⟨B, hB, rfl⟩
    have hr : Measurable fun (u : {l : Fin n // n ≤ (l : ℕ) + j} → UnitAddCircle)
        (l : {l : Fin n // n ≤ (l : ℕ) + i}) => u ⟨l, l.property.trans (by omega)⟩ :=
      Measurable.of_eval fun l => measurable_pi_apply _
    exact ⟨_, hr hB, rfl⟩
  le' j := (measurable_tailMap n j).comap_le

/-- The symbol of the conditional expectation with respect to `ℱ_j`:
`𝟏{y_l = 0 for l < n - j}`. -/
def tailSym (n j : ℕ) : (Fin n → ℤ) → ℝ := ind {y | ∀ l : Fin n, (l : ℕ) + j < n → y l = 0}

section CondExp

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma tailSym_of (j : ℕ) {y : Fin n → ℤ} (h : ∀ l : Fin n, (l : ℕ) + j < n → y l = 0) :
    tailSym n j y = 1 := by
  simp only [tailSym, ind, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  exact ite_eq_left h

private lemma tailSym_of_not (j : ℕ) {y : Fin n → ℤ}
    (h : ¬ ∀ l : Fin n, (l : ℕ) + j < n → y l = 0) : tailSym n j y = 0 := by
  simp only [tailSym, ind, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  exact ite_eq_right h

private lemma continuous_charN_smul (y : Fin n → ℤ) (a : E) :
    Continuous fun θ => charN y θ • a := (charN y).continuous.smul continuous_const

omit [NormedSpace ℂ E] in
private lemma integrable_of_continuous {f : (Fin n → UnitAddCircle) → E} (hf : Continuous f) :
    Integrable f (haarN n) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- If `y_l ≠ 0` for some coordinate outside the last `j`, then `E[χ_y | ℱ_j] = 0`: a translation
in this coordinate preserves the measure and the sets of `ℱ_j`, and changes the sign of `χ_y`. -/
private lemma condExp_charN_zero [CompleteSpace E] {y : Fin n → ℤ} {j : ℕ} {l : Fin n}
    (hl : (l : ℕ) + j < n) (hy : y l ≠ 0) (a : E) :
    (haarN n)[fun θ => charN y θ • a | tailFiltration n j] =ᵐ[haarN n] 0 := by
  have hinv : (haarN n).IsAddRightInvariant := by unfold haarN; infer_instance
  have hf : Integrable (fun θ => charN y θ • a) (haarN n) :=
    integrable_of_continuous (continuous_charN_smul y a)
  -- translation by `t` in the `l`-th coordinate, `e^{2πi y_l t} = -1`
  obtain ⟨t, ht⟩ : ∃ t : UnitAddCircle, AddCircle.fourier (y l) t = -1 := by
    refine ⟨((1 / 2 / (y l) : ℝ) : UnitAddCircle), ?_⟩
    have h := AddCircle.fourier_add_half_inv_index (T := 1) hy one_pos 0
    rwa [zero_add, AddCircle.fourier_eval_zero] at h
  obtain ⟨g, hg⟩ : ∃ g : Fin n → UnitAddCircle,
      g = fun l' => (Pi.single l 1 : Fin n → ℤ) l' • t := ⟨_, rfl⟩
  have hshift : ∀ θ, charN y (θ + g) = -charN y θ := by
    intro θ
    have h := charN_line y (Pi.single l 1) θ t
    have e : ∑ l', y l' * (Pi.single l 1 : Fin n → ℤ) l' = y l := by
      simp [Pi.single_apply]
    rw [e, ht, mul_neg, mul_one] at h
    rw [hg]
    exact h
  have hzero : ∀ s, MeasurableSet[tailFiltration n j] s →
      ∫ θ in s, charN y θ • a ∂haarN n = 0 := by
    rintro _ ⟨B, hB, rfl⟩
    have hs : MeasurableSet (tailMap n j ⁻¹' B) := measurable_tailMap n j hB
    have hmem : ∀ θ, θ + g ∈ tailMap n j ⁻¹' B ↔ θ ∈ tailMap n j ⁻¹' B := by
      intro θ
      have e : tailMap n j (θ + g) = tailMap n j θ := by
        funext l'
        have hne : (l' : Fin n) ≠ l := by
          intro h
          have := l'.property
          rw [h] at this
          omega
        simp only [tailMap, Pi.add_apply, hg, Pi.single_eq_of_ne hne, zero_smul, add_zero]
      rw [Set.mem_preimage, Set.mem_preimage, e]
    rw [← integral_indicator hs]
    have h1 := integral_add_right_eq_self (μ := haarN n)
      ((tailMap n j ⁻¹' B).indicator fun θ => charN y θ • a) g
    have h2 : ∀ θ, (tailMap n j ⁻¹' B).indicator (fun θ => charN y θ • a) (θ + g) =
        -(tailMap n j ⁻¹' B).indicator (fun θ => charN y θ • a) θ := by
      intro θ
      by_cases h : θ ∈ tailMap n j ⁻¹' B
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem θ).mpr h), hshift, neg_smul]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((hmem θ).mp h'),
          neg_zero]
    simp only [h2, integral_neg] at h1
    have h3 := neg_eq_iff_add_eq_zero.mp h1
    rw [← two_smul ℂ] at h3
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((tailFiltration n).le j) hf
    (fun s _ _ => (integrable_zero _ _ _).integrableOn) (fun s hs _ => ?_)
    aestronglyMeasurable_zero).symm
  rw [hzero s hs]
  simp

/-- If `y` lives on the last `j` coordinates, then `χ_y` is `ℱ_j`-measurable. -/
private lemma stronglyMeasurable_charN_smul {y : Fin n → ℤ} {j : ℕ}
    (h : ∀ l : Fin n, (l : ℕ) + j < n → y l = 0) (a : E) :
    StronglyMeasurable[tailFiltration n j] fun θ => charN y θ • a := by
  classical
  have hc : Continuous fun u : {l : Fin n // n ≤ (l : ℕ) + j} → UnitAddCircle =>
      (∏ l : {l : Fin n // n ≤ (l : ℕ) + j}, AddCircle.fourier (y l) (u l)) • a := by fun_prop
  have e : (fun θ => charN y θ • a) =
      (fun u : {l : Fin n // n ≤ (l : ℕ) + j} → UnitAddCircle =>
        (∏ l : {l : Fin n // n ≤ (l : ℕ) + j}, AddCircle.fourier (y l) (u l)) • a) ∘
        tailMap n j := by
    funext θ
    simp only [Function.comp, tailMap, charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    congr 1
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun l : Fin n => n ≤ (l : ℕ) + j)
      fun l => AddCircle.fourier (y l) (θ l)]
    have h1 : ∏ l : {l : Fin n // ¬ n ≤ (l : ℕ) + j}, AddCircle.fourier (y l) (θ l) = 1 :=
      Finset.prod_eq_one fun l _ => by rw [h l (not_le.mp l.property), AddCircle.fourier_zero]
    rw [h1, mul_one]
  rw [e]
  exact hc.stronglyMeasurable.comp_measurable (comap_measurable _)

/-- `E[χ_y a | ℱ_j] = 𝟏{y_l = 0 for l < n - j} χ_y a`. -/
private lemma condExp_charN_smul [CompleteSpace E] (y : Fin n → ℤ) (j : ℕ) (a : E) :
    (haarN n)[fun θ => charN y θ • a | tailFiltration n j] =ᵐ[haarN n]
      fun θ => (tailSym n j y : ℂ) • charN y θ • a := by
  by_cases h : ∀ l : Fin n, (l : ℕ) + j < n → y l = 0
  · rw [tailSym_of j h, condExp_of_stronglyMeasurable ((tailFiltration n).le j)
      (stronglyMeasurable_charN_smul h a) (integrable_of_continuous (continuous_charN_smul y a))]
    exact .of_forall fun θ => by simp only [Complex.ofReal_one, one_smul]
  · have h0 := tailSym_of_not j h
    push Not at h
    obtain ⟨l, hl, hy⟩ := h
    filter_upwards [condExp_charN_zero hl hy a] with θ hθ
    rw [hθ, h0, Complex.ofReal_zero, zero_smul, Pi.zero_apply]

private lemma tailSym_mul {i j : ℕ} (hij : i ≤ j) (y : Fin n → ℤ) :
    tailSym n i y * tailSym n j y = tailSym n i y := by
  by_cases h : ∀ l : Fin n, (l : ℕ) + i < n → y l = 0
  · rw [tailSym_of i h, tailSym_of j fun l hl => h l (by omega), one_mul]
  · rw [tailSym_of_not i h, zero_mul]

/-- The sum `∑_{y ∈ S} 𝟏{…} χ_y A_y` with vector coefficients: a term of the martingale. -/
private def vproc (S : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → E) (j : ℕ) :
    (Fin n → UnitAddCircle) → E := fun θ => ∑ y ∈ S, (tailSym n j y : ℂ) • charN y θ • A y

private lemma continuous_vproc (S : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → E) (j : ℕ) :
    Continuous (vproc S A j) :=
  continuous_finsetSum _ fun y _ => (continuous_charN_smul y (A y)).const_smul _

private lemma stronglyMeasurable_vproc (S : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → E) (j : ℕ) :
    StronglyMeasurable[tailFiltration n j] (vproc S A j) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun y _ => ?_
  by_cases h : ∀ l : Fin n, (l : ℕ) + j < n → y l = 0
  · exact (stronglyMeasurable_charN_smul h (A y)).const_smul _
  · simp only [tailSym_of_not j h, Complex.ofReal_zero, zero_smul]
    exact stronglyMeasurable_const

private lemma condExp_vproc [CompleteSpace E] (S : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → E)
    {i j : ℕ} (hij : i ≤ j) :
    (haarN n)[vproc S A j | tailFiltration n i] =ᵐ[haarN n] vproc S A i := by
  have e : vproc S A j = ∑ y ∈ S, fun θ => charN y θ • ((tailSym n j y : ℂ) • A y) := by
    funext θ
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun y _ => smul_comm _ _ _
  rw [e]
  refine (condExp_finsetSum (fun y _ => integrable_of_continuous (continuous_charN_smul y _))
    _).trans ?_
  have h : ∀ y ∈ S, (haarN n)[fun θ => charN y θ • ((tailSym n j y : ℂ) • A y) |
      tailFiltration n i] =ᵐ[haarN n] fun θ => (tailSym n i y : ℂ) • charN y θ • A y := by
    intro y _
    filter_upwards [condExp_charN_smul y i ((tailSym n j y : ℂ) • A y)] with θ hθ
    rw [hθ, smul_comm (charN y θ), smul_smul, ← Complex.ofReal_mul, tailSym_mul hij]
  filter_upwards [(Finset.eventually_all S).mpr h] with θ hθ
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl hθ

end CondExp

private lemma ind_apply {n : ℕ} (B : Set (Fin n → ℤ)) [DecidablePred (· ∈ B)] (y : Fin n → ℤ) :
    ind B y = if y ∈ B then 1 else 0 := by
  simp only [ind, Set.indicator_apply, Pi.one_apply]

/-- A trigonometric polynomial is a sum over any finite set containing its spectrum. -/
private lemma IsTrigPoly.eq_sum {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f)
    {S : Finset (Fin n → ℤ)} (hS : ∀ y ∉ S, fhat f y = 0) : f = ∑ y ∈ S, fhat f y • charN y := by
  have h1 := mult_one hf
  have h2 : TorusBasis.mult (fun _ => 1) f = ∑ y ∈ S, fhat f y • charN y := by
    rw [TorusBasis.mult, finsum_eq_sum_of_support_subset (s := S)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.ofReal_one, one_mul]
      rfl
    · intro y hy
      by_contra hyS
      refine hy ?_
      have h3 : ∫ x, f x * conj (charN y x) ∂haarN n = 0 := hS y hyS
      simp only [h3, mul_zero]
      exact zero_smul ℂ _
  exact h1.symm.trans h2

/-- The spectrum of a trigonometric polynomial is finite. -/
theorem IsTrigPoly.exists_finset {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) :
    ∃ S : Finset (Fin n → ℤ), ∀ y ∉ S, fhat f y = 0 := by
  obtain ⟨S, a, rfl⟩ := hf
  exact ⟨S, fun y hy => by rw [fhat_sum, ite_eq_right hy]⟩

/-- **Step 2**: on trigonometric polynomials `E[· | ℱ_j]` is the multiplier with symbol
`𝟏{y_l = 0 for l < n - j}`. -/
theorem condExp_trigPoly {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) (j : ℕ) :
    (haarN n)[f | tailFiltration n j] =ᵐ[haarN n] mult (tailSym n j) f := by
  obtain ⟨S, hS⟩ := hf.exists_finset
  have hfS := hf.eq_sum hS
  have e : ∀ j, vproc S (fun y => fhat f y) j = mult (tailSym n j) f := by
    intro j
    conv_rhs => rw [hfS, mult_sum]
    funext θ
    simp only [vproc, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hn : mult (tailSym n (max n j)) f = f := by
    have h : tailSym n (max n j) = fun _ => 1 :=
      funext fun y => tailSym_of _ fun l hl => absurd hl (by omega)
    rw [h, mult_one hf]
  have h := condExp_vproc S (fun y => fhat f y) (le_max_right n j)
  rwa [e, e, hn] at h

/-- `d_∞` is integration over `𝕋^n`. -/
theorem mult_ind_zero {n : ℕ} (f : C(Fin n → UnitAddCircle, ℂ)) (θ : Fin n → UnitAddCircle) :
    mult (ind {0}) f θ = ∫ x, f x ∂haarN n := by
  classical
  have h0 : charN (0 : Fin n → ℤ) = 1 := UnitAddTorus.mFourier_zero
  rw [mult_eq_sum (S := {0}) fun y hy => by
    rw [ind_apply, ite_eq_right (by simpa using hy)]]
  rw [Finset.sum_singleton, ind_apply, ite_eq_left (Set.mem_singleton _), h0]
  simp

/-- The symbol of `d_i`: the difference of the symbols of conditional expectations, that is (in the
notation of the paper) `d_i = E[· | θ_i, …, θ_n] - E[· | θ_{i+1}, …, θ_n]`. -/
theorem tailSym_sub {n : ℕ} (i : Fin n) (y : Fin n → ℤ) :
    tailSym n (n - i) y - tailSym n (n - i - 1) y = ind (firstAt i) y := by
  classical
  have hi := i.isLt
  rw [ind_apply]
  by_cases h1 : ∀ l < i, y l = 0
  · rw [tailSym_of (n - i) fun l hl => h1 l (Fin.lt_def.mpr (by omega))]
    by_cases h2 : y i = 0
    · rw [tailSym_of (n - i - 1) fun l hl => ?_, ite_eq_right fun h => h.2 h2, sub_self]
      rcases lt_or_eq_of_le (show l ≤ i from Fin.le_def.mpr (by omega)) with h | h
      · exact h1 l h
      · rw [h, h2]
    · rw [tailSym_of_not (n - i - 1) fun h => h2 (h i (by omega)), ite_eq_left ⟨h1, h2⟩, sub_zero]
  · rw [tailSym_of_not (n - i) fun h => h1 fun l hl => h l (by have := Fin.lt_def.mp hl; omega),
      tailSym_of_not (n - i - 1) fun h => h1 fun l hl =>
        h l (by have := Fin.lt_def.mp hl; omega),
      ite_eq_right fun h => h1 h.1, sub_self]

/-- `d_∞ + d_n + … + d_1` is the identity (on trigonometric polynomials). -/
theorem sum_d_eq {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) :
    mult (ind {0}) f + ∑ i : Fin n, mult (ind (firstAt i)) f = f := by
  classical
  have hsym : ∀ y : Fin n → ℤ, ind {0} y + ∑ i : Fin n, ind (firstAt i) y = 1 := by
    intro y
    simp only [ind_apply]
    by_cases hy : y = 0
    · have h0 : ∀ i : Fin n, y ∉ firstAt i := fun i h => h.2 (by rw [hy]; rfl)
      simp only [h0, ite_false, Finset.sum_const_zero, add_zero]
      exact ite_eq_left hy
    · obtain ⟨i, hi, huniq⟩ := existsUnique_firstAt hy
      rw [ite_eq_right (show y ∉ ({0} : Set (Fin n → ℤ)) from hy), zero_add,
        Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (huniq j h))
          (fun h => absurd (Finset.mem_univ i) h), ite_eq_left hi]
  obtain ⟨S, a, rfl⟩ := hf
  rw [mult_sum]
  simp only [mult_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul]
  refine (add_smul _ _ (charN y)).symm.trans ?_
  rw [← Finset.sum_mul, ← add_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add, hsym,
    Complex.ofReal_one, one_mul]

section Process

variable {n : ℕ} {κ : Type*} [Fintype κ] (F : κ → C(Fin n → UnitAddCircle, ℂ))

/-- The martingale of step 2 generated by `F = (F_m)_m` with values in `ℓ²(κ)`: the `j`-th term is
`(E[F_m | ℱ_j])_m`, written by means of multipliers. -/
def tailProc (j : ℕ) : (Fin n → UnitAddCircle) → EuclideanSpace ℂ κ :=
  fun θ => WithLp.toLp 2 fun m => mult (tailSym n j) (F m) θ

variable {F}

private lemma exists_vproc (hF : ∀ m, IsTrigPoly (F m)) :
    ∃ (S : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → EuclideanSpace ℂ κ),
      ∀ j, tailProc F j = vproc S A j := by
  classical
  choose S hS using fun m => (hF m).exists_finset
  refine ⟨Finset.univ.biUnion S, fun y => WithLp.toLp 2 fun m => fhat (F m) y, fun j => ?_⟩
  have h : ∀ m, F m = ∑ y ∈ Finset.univ.biUnion S, fhat (F m) y • charN y := fun m =>
    (hF m).eq_sum fun y hy => hS m y fun h => hy (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, h⟩)
  funext θ
  ext m
  have h1 : mult (tailSym n j) (F m) =
      ∑ y ∈ Finset.univ.biUnion S, ((tailSym n j y : ℂ) * fhat (F m) y) • charN y := by
    conv_lhs => rw [h m, mult_sum]
  simp only [tailProc, vproc, h1, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The martingale conditions in the form needed in `square_function_finite`: measurability. -/
theorem stronglyMeasurable_tailProc (hF : ∀ m, IsTrigPoly (F m)) (j : ℕ) :
    StronglyMeasurable[tailFiltration n j] (tailProc F j) := by
  obtain ⟨S, A, h⟩ := exists_vproc hF
  rw [h]
  exact stronglyMeasurable_vproc S A j

/-- The martingale conditions in the form needed in `square_function_finite`: conditional
expectation. -/
theorem condExp_tailProc (hF : ∀ m, IsTrigPoly (F m)) {i j : ℕ} (hij : i ≤ j) :
    (haarN n)[tailProc F j | tailFiltration n i] =ᵐ[haarN n] tailProc F i := by
  obtain ⟨S, A, h⟩ := exists_vproc hF
  rw [h, h]
  exact condExp_vproc S A hij

/-- The martingale conditions in the form needed in `square_function_finite`: integrability. -/
theorem memLp_tailProc (hF : ∀ m, IsTrigPoly (F m)) (p : ℝ≥0∞) (j : ℕ) :
    MemLp (tailProc F j) p (haarN n) := by
  obtain ⟨S, A, h⟩ := exists_vproc hF
  rw [h]
  have hc := continuous_vproc S A j
  exact MemLp.of_bound hc.aestronglyMeasurable ‖(⟨_, hc⟩ : C(Fin n → UnitAddCircle, _))‖
    (.of_forall fun θ => ContinuousMap.norm_coe_le_norm ⟨_, hc⟩ θ)

omit [Fintype κ] in
/-- The last term of the martingale (index `n`) is `F`. -/
theorem tailProc_last (hF : ∀ m, IsTrigPoly (F m)) (θ : Fin n → UnitAddCircle) :
    tailProc F n θ = WithLp.toLp 2 fun m => F m θ := by
  have h : tailSym n n = fun _ => 1 :=
    funext fun y => tailSym_of _ fun l hl => absurd hl (by omega)
  simp only [tailProc, h, mult_one (hF _)]

omit [Fintype κ] in
/-- The sum of the martingale differences is `F`. -/
theorem sum_mdiff_tailProc (hF : ∀ m, IsTrigPoly (F m)) (θ : Fin n → UnitAddCircle) :
    ∑ j ∈ Finset.range (n + 1), mdiff (tailProc F) j θ = WithLp.toLp 2 fun m => F m θ := by
  rw [sum_mdiff, tailProc_last hF]

omit [Fintype κ] in
/-- The initial term of the martingale is `d_∞ F`. -/
theorem mdiff_tailProc_zero (θ : Fin n → UnitAddCircle) (m : κ) :
    mdiff (tailProc F) 0 θ m = mult (ind {0}) (F m) θ := by
  have h : tailSym n 0 = ind {0} := by
    refine congrArg ind (Set.ext fun y => ⟨fun h => funext fun l => h l (by omega), ?_⟩)
    rintro rfl l _
    rfl
  simp only [mdiff, tailProc, h]

omit [Fintype κ] in
/-- The martingale difference of index `n - i` (`i` from `0`) is `d_i F`. As `i` runs through
`0, …, n-1`, the index `n - i` runs through `n, …, 1`. -/
theorem mdiff_tailProc (hF : ∀ m, IsTrigPoly (F m)) (i : Fin n) (θ : Fin n → UnitAddCircle)
    (m : κ) : mdiff (tailProc F) (n - i) θ m = mult (ind (firstAt i)) (F m) θ := by
  obtain ⟨j, hj⟩ : ∃ j, n - (i : ℕ) = j + 1 := ⟨n - i - 1, by omega⟩
  have hsym := tailSym_sub i
  rw [hj, Nat.add_sub_cancel] at hsym
  rw [hj]
  obtain ⟨S, a, h⟩ := hF m
  simp only [mdiff, tailProc, PiLp.sub_apply]
  rw [h, mult_sum, mult_sum, mult_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, ← hsym, Complex.ofReal_sub]
  exact Finset.sum_congr rfl fun y _ => by ring

end Process

namespace Construction

variable {n N : ℕ} (D : Construction n N)

/-- `d_i F_m = Q^m_i d_i h_m` for `F_m = T_{H_m - ĉ_m} h_m`; `Q^m_i` has symbol
`𝟏{y_i ∈ J^m_i}`. -/
theorem d_mult_Hc (hn : 1 ≤ n) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L) (i : Fin n)
    {h : C(Fin n → UnitAddCircle, ℂ)} (hh : IsTrigPoly h) :
    mult (ind (firstAt i)) (mult (ind (D.Hc m)) h) =
      mult (ind {y | y i ∈ D.JSet m i}) (mult (ind (firstAt i)) h) := by
  classical
  rw [mult_mult hh, mult_mult hh]
  congr 1
  funext y
  simp only [ind_apply]
  by_cases hy : y ∈ firstAt i
  · have hy0 : y ≠ 0 := fun h0 => hy.2 (by rw [h0]; rfl)
    have hiff : y ∈ D.Hc m ↔ y ∈ {y : Fin n → ℤ | y i ∈ D.JSet m i} := by
      rw [D.Hc_eq hn h1 hL]
      constructor
      · rintro (h0 | ⟨j, hj, hJ⟩)
        · exact absurd h0 hy0
        · rwa [(existsUnique_firstAt hy0).unique hj hy] at hJ
      · exact fun hJ => .inr ⟨i, hy, hJ⟩
    simp only [hy, ite_true, one_mul, mul_one, hiff]
  · simp only [hy, ite_false, zero_mul, mul_zero]

/-- `d_∞ F_m = d_∞ h_m`, since `0 ∈ H_m - ĉ_m`. -/
theorem dInf_mult_Hc (hn : 1 ≤ n) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L)
    {h : C(Fin n → UnitAddCircle, ℂ)} (hh : IsTrigPoly h) :
    mult (ind {0}) (mult (ind (D.Hc m)) h) = mult (ind {0}) h := by
  classical
  rw [mult_mult hh]
  congr 1
  funext y
  simp only [ind_apply]
  by_cases hy : y ∈ ({0} : Set (Fin n → ℤ))
  · have : y ∈ D.Hc m := by rw [D.Hc_eq hn h1 hL]; exact .inl hy
    simp only [hy, this, ite_true, one_mul]
  · simp only [hy, ite_false, zero_mul]

end Construction

/-! ### Step 3 (without estimates): every wall is a modulation of one operator -/

/-- `w(i, α) = (0, …, 0, α, -K, …, -K)`, with `α` in position `i`. -/
def wallVec {n : ℕ} (K : ℕ) (i : Fin n) (α : ℤ) : Fin n → ℤ :=
  fun l => if l < i then 0 else if l = i then α else -(K : ℤ)

/-- `w_* = (-K, …, -K)`. -/
def wStar (n K : ℕ) : Fin n → ℤ := fun _ => -(K : ℤ)

/-- **Formula (5.3)**: if `|y| < K` and `y_l = 0` for `l < i`, then
`y_i ≥ α ⟺ y ≥_lex w(i, α)`. -/
theorem wall_iff {n K : ℕ} {y : Fin n → ℤ} (hK : ∀ l, |y l| < (K : ℤ)) {i : Fin n}
    (h0 : ∀ l < i, y l = 0) (α : ℤ) : y i ≥ α ↔ toLex y ≥ toLex (wallVec K i α) := by
  have hlt : ∀ l < i, wallVec K i α l = 0 := fun l hl => ite_eq_left hl
  have heq : wallVec K i α i = α := by
    rw [wallVec, ite_eq_right (lt_irrefl i), ite_eq_left rfl]
  have hgt : ∀ l, i < l → wallVec K i α l = -(K : ℤ) := fun l hl => by
    rw [wallVec, ite_eq_right (not_lt_of_gt hl), ite_eq_right hl.ne']
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · have : toLex (wallVec K i α) < toLex y :=
        ⟨i, fun j hj => (hlt j hj).trans (h0 j hj).symm, by rw [Pi.toLex_apply, heq]; exact h⟩
      exact this.le
    · by_cases hi : (i : ℕ) + 1 < n
      · have hil : i < ⟨(i : ℕ) + 1, hi⟩ := Fin.lt_def.mpr (Nat.lt_succ_self _)
        have : toLex (wallVec K i α) < toLex y := by
          refine ⟨⟨(i : ℕ) + 1, hi⟩, fun j hj => ?_, ?_⟩
          · rcases lt_or_eq_of_le (show j ≤ i from
              Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hj))) with h' | h'
            · exact (hlt j h').trans (h0 j h').symm
            · rw [h']; exact heq.trans h
          · have h3 := (abs_lt.mp (hK ⟨(i : ℕ) + 1, hi⟩)).1
            rw [Pi.toLex_apply, hgt _ hil]
            exact h3
        exact this.le
      · have : wallVec K i α = y := by
          funext l
          have hli : l ≤ i := Fin.le_def.mpr (by have := l.isLt; omega)
          rcases lt_or_eq_of_le hli with h' | h'
          · rw [hlt l h', h0 l h']
          · rw [h', heq, h]
        rw [this]
  · intro h
    by_contra hlt'
    push Not at hlt'
    have : toLex y < toLex (wallVec K i α) :=
      ⟨i, fun j hj => (h0 j hj).trans (hlt j hj).symm, by
        rw [Pi.toLex_apply, Pi.toLex_apply, heq]; exact hlt'⟩
    exact absurd h (not_le_of_gt this)

/-- `y ≥_lex w_*` for `|y| < K`. -/
theorem ge_wStar {n K : ℕ} {y : Fin n → ℤ} (hK : ∀ l, |y l| < (K : ℤ)) :
    toLex y ≥ toLex (wStar n K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (wStar 0 K) y]
  · have : toLex (wStar n K) < toLex y :=
      ⟨⟨0, hn⟩, fun j hj => absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero _),
        (abs_lt.mp (hK ⟨0, hn⟩)).1⟩
    exact this.le

/-- A common `K ≥ 1` larger than all coordinates of all points of the spectra of a finite family of
polynomials. -/
theorem exists_spec_bound {n : ℕ} {κ : Type*} (s : Finset κ)
    {h : κ → C(Fin n → UnitAddCircle, ℂ)} (hh : ∀ m ∈ s, IsTrigPoly (h m)) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m ∈ s, ∀ y, fhat (h m) y ≠ 0 → ∀ l, |y l| < (K : ℤ) := by
  classical
  have h1 : ∀ m : κ, ∃ S : Finset (Fin n → ℤ), m ∈ s → ∀ y ∉ S, fhat (h m) y = 0 := by
    intro m
    by_cases hm : m ∈ s
    · obtain ⟨S, hS⟩ := (hh m hm).exists_finset
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h' => absurd h' hm⟩
  choose S hS using h1
  refine ⟨(s.biUnion S).sup absMax + 1, by omega, fun m hm y hy l => ?_⟩
  have hyS : y ∈ s.biUnion S := Finset.mem_biUnion.mpr ⟨m, hm, by
    by_contra h'; exact hy (hS m hm y h')⟩
  have h2 : absMax y ≤ (s.biUnion S).sup absMax := Finset.le_sup (f := absMax) hyS
  have h3 := Construction.abs_le_absMax y l
  push_cast
  omega

/-- A combination of operators `P_w` with a given symbol on the spectrum of `u`. -/
private lemma mult_eq_sum_lexProj {n : ℕ} {u : C(Fin n → UnitAddCircle, ℂ)} (hu : IsTrigPoly u)
    {σ : (Fin n → ℤ) → ℝ} (τ : Fin 4 → ℤ) (w : Fin 4 → Fin n → ℤ)
    (h : ∀ y, fhat u y ≠ 0 →
      σ y = ∑ s, (τ s : ℝ) * (if toLex y ≥ toLex (w s) then 1 else 0)) :
    mult σ u = ∑ s, (τ s : ℂ) • lexProj (w s) u := by
  rw [mult_congr h]
  simp only [lexProj_eq_mult]
  obtain ⟨S, a, rfl⟩ := hu
  simp only [mult_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- `d_∞ h = P_{w_*} d_∞ h`. -/
theorem dInf_eq_lexProj {n K : ℕ} (hK : 1 ≤ K) {h : C(Fin n → UnitAddCircle, ℂ)}
    (hh : IsTrigPoly h) : mult (ind {0}) h = lexProj (wStar n K) (mult (ind {0}) h) := by
  classical
  rw [lexProj_eq_mult, mult_mult hh]
  congr 1
  funext y
  simp only [ind_apply]
  by_cases hy : y ∈ ({0} : Set (Fin n → ℤ))
  · have hy' : y = 0 := hy
    have : toLex y ≥ toLex (wStar n K) := ge_wStar fun l => by
      rw [hy', Pi.zero_apply, abs_zero]
      exact_mod_cast hK
    simp only [hy, this, ite_true, one_mul]
  · simp only [hy, ite_false, mul_zero]

/-- **Step 3, the decomposition into walls**: `Q^m_i d_i h = ∑_{s=1}^4 τ^s P_{w^s} d_i h`,
`τ^s ∈ {-1, 0, 1}`. The numbers `τ^s` and the vectors `w^s` depend on `(i, m)` and on `K`, but not
on `h`; `K` is larger than the coordinates of the points of the spectrum of `h`. -/
theorem Construction.exists_wall_decomposition {n N : ℕ} (D : Construction n N) (K m : ℕ)
    (i : Fin n) : ∃ (τ : Fin 4 → ℤ) (w : Fin 4 → Fin n → ℤ),
      (∀ s, τ s = -1 ∨ τ s = 0 ∨ τ s = 1) ∧
      ∀ h : C(Fin n → UnitAddCircle, ℂ), IsTrigPoly h →
        (∀ y, fhat h y ≠ 0 → ∀ l, |y l| < (K : ℤ)) →
        mult (ind {y | y i ∈ D.JSet m i}) (mult (ind (firstAt i)) h) =
          ∑ s, (τ s : ℂ) • lexProj (w s) (mult (ind (firstAt i)) h) := by
  classical
  -- it suffices that the symbols agree at the points `y` with `i(y) = i`, `|y| < K`
  suffices hsuff : ∃ (τ : Fin 4 → ℤ) (w : Fin 4 → Fin n → ℤ),
      (∀ s, τ s = -1 ∨ τ s = 0 ∨ τ s = 1) ∧ ∀ y ∈ firstAt i, (∀ l, |y l| < (K : ℤ)) →
        (if y i ∈ D.JSet m i then (1 : ℝ) else 0) =
          ∑ s, (τ s : ℝ) * (if toLex y ≥ toLex (w s) then 1 else 0) by
    obtain ⟨τ, w, hτ, hw⟩ := hsuff
    refine ⟨τ, w, hτ, fun h hh hK => mult_eq_sum_lexProj (hh.mult _) τ w fun y hy => ?_⟩
    rw [fhat_mult hh, ind_apply] at hy
    have hyi : y ∈ firstAt i := by
      by_contra h'
      rw [ite_eq_right h', Complex.ofReal_zero, zero_mul] at hy
      exact hy rfl
    rw [ind_apply]
    exact hw y hyi (hK y fun h' => hy (by rw [h', mul_zero]))
  -- two walls: `𝟏{α ≤ y_i ≤ β} = 𝟏{y_i ≥ α} - 𝟏{y_i ≥ β + 1}`
  have hz : ∀ s : Fin 4, (![0, 0, 0, 0] : Fin 4 → ℤ) s = -1 ∨ (![0, 0, 0, 0] : Fin 4 → ℤ) s = 0 ∨
      (![0, 0, 0, 0] : Fin 4 → ℤ) s = 1 := by decide
  by_cases h1 : (i : ℕ) < (D.c m).length
  · obtain ⟨α, hα⟩ : ∃ α : ℤ, α = -(D.M ((D.c m).take i) : ℤ) - (D.c m)[(i : ℕ)] := ⟨_, rfl⟩
    have hJ : D.JSet m i = Set.Icc α (-1) := by rw [JSet, dite_eq_left h1, hα]
    by_cases hα0 : α ≤ 0
    · refine ⟨![1, -1, 0, 0], ![wallVec K i α, wallVec K i 0, 0, 0], by decide,
        fun y hy hK => ?_⟩
      rw [hJ, Fin.sum_univ_four]
      simp only [Matrix.cons_val, ← wall_iff hK hy.1, Set.mem_Icc]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · refine ⟨![0, 0, 0, 0], fun _ => 0, hz, fun y hy hK => ?_⟩
      rw [hJ, Fin.sum_univ_four]
      simp only [Matrix.cons_val, Set.mem_Icc]
      rw [ite_eq_right (by omega)]
      norm_num
  · by_cases h2 : (i : ℕ) = (D.c m).length
    · obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ, ρ = D.r m := ⟨_, rfl⟩
      have hJ : D.JSet m i = {a | |a| ≤ ρ ∧ a ≠ 0} := by
        rw [JSet, dite_eq_right h1, ite_eq_left h2, hρ]
      by_cases hρ0 : 0 ≤ ρ
      · refine ⟨![1, -1, 1, -1],
          ![wallVec K i (-ρ), wallVec K i 0, wallVec K i 1, wallVec K i (ρ + 1)], by decide,
          fun y hy hK => ?_⟩
        rw [hJ, Fin.sum_univ_four]
        simp only [Matrix.cons_val, ← wall_iff hK hy.1, Set.mem_ofPred_eq, abs_le]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · refine ⟨![0, 0, 0, 0], fun _ => 0, hz, fun y hy hK => ?_⟩
        rw [hJ, Fin.sum_univ_four]
        simp only [Matrix.cons_val, Set.mem_ofPred_eq, abs_le]
        rw [ite_eq_right (by omega)]
        norm_num
    · have hJ : D.JSet m i = {a | a ≠ 0} := by rw [JSet, dite_eq_right h1, ite_eq_right h2]
      refine ⟨![1, 0, 0, 0], fun _ => wStar n K, by decide, fun y hy hK => ?_⟩
      rw [hJ, Fin.sum_univ_four]
      simp only [Matrix.cons_val, ge_wStar hK, ite_true, Set.mem_ofPred_eq]
      rw [ite_eq_left hy.2]
      norm_num

end MainEstimate

/-! ## Proposition 5.1 (`prop:main`): proof

CONDITIONALLY on three assumptions from the literature: `RieszBound p ρ`, `BurkholderBound p c`
and `KhintchineBound p A`. The proof is as in the paper: Lemma 2.2 is used once for `F` and once for
`h`, and between them Lemma 2.1 for the single operator `P_0`, separately for each of the four terms
of the decomposition into walls. -/

section MainProof

private lemma eLpNorm_sqrt_congr {n : ℕ} {p : ℝ≥0∞} {α : Type*} (S : Finset α)
    {u v : α → (Fin n → UnitAddCircle) → ℂ}
    (h : ∀ a ∈ S, ∀ᵐ θ ∂haarN n, ‖u a θ‖ = ‖v a θ‖) :
    eLpNorm (fun θ => √(∑ a ∈ S, ‖u a θ‖ ^ 2)) p (haarN n) =
      eLpNorm (fun θ => √(∑ a ∈ S, ‖v a θ‖ ^ 2)) p (haarN n) := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [(Finset.eventually_all S).mpr h] with θ hθ
  exact congrArg _ (Finset.sum_congr rfl fun a ha => by rw [hθ a ha])

/-- Step 3, estimate of one term: Lemma 2.1 for the operator `P_0` and the family
`(χ_{-w_a} u_a)_a`, in view of `|P_w u| = |P_0(χ_{-w} u)|`. -/
theorem eLpNorm_lexProj_family_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ}
    (hR : RieszBound p ρ) {α : Type*} (S : Finset α) (w : α → Fin n → ℤ)
    {u : α → C(Fin n → UnitAddCircle, ℂ)} (hu : ∀ a, IsTrigPoly (u a)) :
    eLpNorm (fun θ => √(∑ a ∈ S, ‖lexProj (w a) (u a) θ‖ ^ 2)) p (haarN n) ≤
      ENNReal.ofReal ρ * eLpNorm (fun θ => √(∑ a ∈ S, ‖u a θ‖ ^ 2)) p (haarN n) := by
  obtain ⟨Q, -, hQ, hQn⟩ := exists_lexProjLp hp hR (0 : Fin n → ℤ)
  have h := marcinkiewicz_zygmund hp Q S fun a =>
    ContinuousMap.toLp p (haarN n) ℂ (charN (-w a) * u a)
  have e1 : ∀ a ∈ S, ∀ᵐ θ ∂haarN n,
      ‖Q (ContinuousMap.toLp p (haarN n) ℂ (charN (-w a) * u a)) θ‖ =
        ‖lexProj (w a) (u a) θ‖ := by
    intro a _
    rw [hQ _ ((hu a).charN_mul (w a))]
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n)
      (lexProj 0 (charN (-w a) * u a))] with θ hθ
    rw [hθ, lexProj_eq_mul_lexProj_zero (w a) (hu a), mul_apply, norm_mul, norm_charN_apply,
      one_mul]
  have e2 : ∀ a ∈ S, ∀ᵐ θ ∂haarN n,
      ‖ContinuousMap.toLp p (haarN n) ℂ (charN (-w a) * u a) θ‖ = ‖u a θ‖ := by
    intro a _
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n)
      (charN (-w a) * u a)] with θ hθ
    rw [hθ, mul_apply, norm_mul, norm_charN_apply, one_mul]
  rw [eLpNorm_sqrt_congr S e1, eLpNorm_sqrt_congr S e2] at h
  refine h.trans (mul_le_mul' ?_ le_rfl)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hQn

private lemma isTrigPoly_zero {n : ℕ} : IsTrigPoly (0 : C(Fin n → UnitAddCircle, ℂ)) :=
  ⟨∅, 0, by simp⟩

/-- The triangle inequality in `ℓ²`:
`(∑_a |∑_s z_{s,a}|²)^{1/2} ≤ ∑_s (∑_a |z_{s,a}|²)^{1/2}`. -/
private lemma sqrt_sum_norm_sum_le {α σ : Type*} (S : Finset α) (T : Finset σ) (z : σ → α → ℂ) :
    √(∑ a ∈ S, ‖∑ s ∈ T, z s a‖ ^ 2) ≤ ∑ s ∈ T, √(∑ a ∈ S, ‖z s a‖ ^ 2) := by
  have h := norm_sum_le T fun s => (WithLp.toLp 2 fun a : S => z s a : EuclideanSpace ℂ S)
  simp only [EuclideanSpace.norm_eq, WithLp.ofLp_sum, Finset.sum_apply] at h
  rw [Finset.sum_coe_sort S fun a => ‖∑ s ∈ T, z s a‖ ^ 2] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [Finset.sum_coe_sort S fun a => ‖z s a‖ ^ 2]

namespace Construction

variable {n N : ℕ} (D : Construction n N)

/-- Steps 2 and 3 together, for one index `m` and one index `j` of a martingale difference
(`j = 0` corresponds to `d_∞`, and `j = n - i` to `d_i`): the `j`-th difference of `h` is the
polynomial `u`, and the `j`-th difference of `F_m = T_{H_m - ĉ_m} h` is
`∑_{s=1}^4 τ^s P_{w^s} u`. -/
private lemma exists_step (hn : 1 ≤ n) {κ : Type*} {h : κ → C(Fin n → UnitAddCircle, ℂ)}
    (hh : ∀ a, IsTrigPoly (h a)) (μ : κ → ℕ) (hμ : ∀ a, 1 ≤ μ a ∧ μ a ≤ D.L) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ a y, fhat (h a) y ≠ 0 → ∀ l, |y l| < (K : ℤ)) (q : ℕ × κ) :
    ∃ (u : C(Fin n → UnitAddCircle, ℂ)) (τ : Fin 4 → ℤ) (w : Fin 4 → Fin n → ℤ),
      IsTrigPoly u ∧ (∀ s, τ s = -1 ∨ τ s = 0 ∨ τ s = 1) ∧ (q.1 ≤ n →
        (∀ θ, mdiff (tailProc h) q.1 θ q.2 = u θ) ∧
        ∀ θ, mdiff (tailProc fun a => mult (ind (D.Hc (μ a))) (h a)) q.1 θ q.2 =
          ∑ s, (τ s : ℂ) * lexProj (w s) u θ) := by
  obtain ⟨j, a⟩ := q
  have hF : ∀ a, IsTrigPoly (mult (ind (D.Hc (μ a))) (h a)) := fun a => (hh a).mult _
  by_cases hj : j ≤ n
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨mult (ind {0}) (h a), ![1, 0, 0, 0], fun _ => wStar n K, (hh a).mult _, by decide,
        fun _ => ⟨fun θ => mdiff_tailProc_zero θ a, fun θ => ?_⟩⟩
      rw [mdiff_tailProc_zero, D.dInf_mult_Hc hn (hμ a).1 (hμ a).2 (hh a), Fin.sum_univ_four,
        ← dInf_eq_lexProj hK1 (hh a)]
      simp
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, j = n - i := ⟨⟨n - j, by omega⟩, by simp only; omega⟩
      obtain ⟨τ, w, hτ, hw⟩ := D.exists_wall_decomposition K (μ a) i
      refine ⟨mult (ind (firstAt i)) (h a), τ, w, (hh a).mult _, hτ,
        fun _ => ⟨fun θ => ?_, fun θ => ?_⟩⟩
      · simp only [hi]
        exact mdiff_tailProc hh i θ a
      · simp only [hi]
        rw [mdiff_tailProc hF i θ a, D.d_mult_Hc hn (hμ a).1 (hμ a).2 i (hh a),
          hw (h a) (hh a) (hK a)]
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  · exact ⟨0, 0, 0, isTrigPoly_zero, fun _ => .inr (.inl rfl), fun h' => absurd h' hj⟩

end Construction

private lemma norm_sq_eq_sum {κ : Type*} [Fintype κ] (v : EuclideanSpace ℂ κ) :
    ‖v‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- **Proposition 5.1** (`prop:main`), CONDITIONALLY: the hypotheses are `RieszBound p ρ`,
`BurkholderBound p c` and `KhintchineBound p A` (inside `Proposition_5_1`). The constant is
`v_p = 4 ρ b²`, `b = bBG p c A`. -/
theorem proposition_5_1 : Proposition_5_1 := by
  intro p _ hp1 hp ρ c A hR hB hK n N hn hN D g hg
  have hp' : p ≠ ∞ := hp.ne
  have hρ : 0 ≤ ρ := RieszBound.nonneg hp' hR
  let κ : Type := {m // m ∈ Finset.Icc 1 D.L}
  let _ : Fintype κ := inferInstanceAs (Fintype {m // m ∈ Finset.Icc 1 D.L})
  have hμ : ∀ a : κ, 1 ≤ (a : ℕ) ∧ (a : ℕ) ≤ D.L := fun a => Finset.mem_Icc.mp a.property
  -- step 1: `h_m = χ_{-ĉ_m} g_m`, `F_m = T_{H_m - ĉ_m} h_m`
  let h : κ → C(Fin n → UnitAddCircle, ℂ) := fun a => charN (-D.cHat a) * g a
  let F : κ → C(Fin n → UnitAddCircle, ℂ) := fun a => mult (ind (D.Hc a)) (h a)
  have hh : ∀ a, IsTrigPoly (h a) := fun a => (hg a a.property).charN_mul (D.cHat a)
  have hF : ∀ a, IsTrigPoly (F a) := fun a => (hh a).mult _
  have hLHS : (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (ind (D.H m)) (g m) θ‖ ^ 2)) =
      fun θ => √(∑ a : κ, ‖F a θ‖ ^ 2) := by
    funext θ
    rw [← Finset.sum_coe_sort (Finset.Icc 1 D.L) fun m => ‖mult (ind (D.H m)) (g m) θ‖ ^ 2]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by
      rw [D.norm_mult_H_eq a (hg a a.property) θ])
  have hRHS : (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) =
      fun θ => √(∑ a : κ, ‖h a θ‖ ^ 2) := by
    funext θ
    rw [← Finset.sum_coe_sort (Finset.Icc 1 D.L) fun m => ‖g m θ‖ ^ 2]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by rw [D.norm_recenter a (g a) θ])
  rw [hLHS, hRHS]
  obtain ⟨b, hb⟩ : ∃ b, b = bBG p c A := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := hb ▸ (square_function hp1 hp' hB hK).1
  -- step 2: Lemma 2.2 for the martingale generated by the family `G`
  have hsq : ∀ G : κ → C(Fin n → UnitAddCircle, ℂ), (∀ a, IsTrigPoly (G a)) →
      eLpNorm (fun θ => √(∑ a, ‖G a θ‖ ^ 2)) p (haarN n) ≤ ENNReal.ofReal b *
          eLpNorm (fun θ => √(∑ q ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset κ),
            ‖mdiff (tailProc G) q.1 θ q.2‖ ^ 2)) p (haarN n) ∧
        eLpNorm (fun θ => √(∑ q ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset κ),
            ‖mdiff (tailProc G) q.1 θ q.2‖ ^ 2)) p (haarN n) ≤
          ENNReal.ofReal b * eLpNorm (fun θ => √(∑ a, ‖G a θ‖ ^ 2)) p (haarN n) := by
    intro G hG
    have h1 := square_function_finite hp1 hp' hB hK κ (Fin n → UnitAddCircle) (haarN n) n
      (tailFiltration n) (tailProc G) (fun j _ => stronglyMeasurable_tailProc hG j)
      (fun i j hij _ => condExp_tailProc hG hij) (fun j _ => memLp_tailProc hG p j)
    have e1 : (fun θ => √(∑ j ∈ Finset.range (n + 1), ‖mdiff (tailProc G) j θ‖ ^ 2)) =
        fun θ => √(∑ q ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset κ),
          ‖mdiff (tailProc G) q.1 θ q.2‖ ^ 2) := by
      funext θ
      rw [Finset.sum_product]
      simp only [norm_sq_eq_sum]
    have e2 : eLpNorm (fun θ => ∑ j ∈ Finset.range (n + 1), mdiff (tailProc G) j θ) p (haarN n) =
        eLpNorm (fun θ => √(∑ a, ‖G a θ‖ ^ 2)) p (haarN n) := by
      have e3 : (fun θ => ∑ j ∈ Finset.range (n + 1), mdiff (tailProc G) j θ) =
          fun θ => (WithLp.toLp 2 fun a => G a θ : EuclideanSpace ℂ κ) :=
        funext fun θ => sum_mdiff_tailProc hG θ
      have hm : AEStronglyMeasurable
          (fun θ => (WithLp.toLp 2 fun a => G a θ : EuclideanSpace ℂ κ)) (haarN n) := by
        have h2 := (memLp_tailProc hG p n).aestronglyMeasurable
        rwa [show tailProc G n = fun θ => WithLp.toLp 2 fun a => G a θ from
          funext fun θ => tailProc_last hG θ] at h2
      rw [e3, ← eLpNorm_norm]
      · simp only [EuclideanSpace.norm_eq]
      · exact hm
    rw [e1, e2, ← hb] at h1
    refine ⟨?_, h1.2⟩
    have hb0 : ENNReal.ofReal b ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]
      exact zero_lt_one.trans_le hb1
    have h2 := mul_le_mul' (le_refl (ENNReal.ofReal b)) h1.1
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hb0 ENNReal.ofReal_ne_top, one_mul] at h2
  -- step 3
  obtain ⟨K, hK1, hKs⟩ := exists_spec_bound Finset.univ fun a _ => hh a
  choose u τ w hu hτ hstep using
    D.exists_step hn hh (fun a : κ => (a : ℕ)) hμ hK1 fun a => hKs a (Finset.mem_univ a)
  obtain ⟨S, hS⟩ : ∃ S, S = Finset.range (n + 1) ×ˢ (Finset.univ : Finset κ) := ⟨_, rfl⟩
  have hSn : ∀ q ∈ S, q.1 ≤ n := fun q hq => by
    rw [hS, Finset.mem_product, Finset.mem_range] at hq
    omega
  have hmid : eLpNorm (fun θ => √(∑ q ∈ S, ‖mdiff (tailProc F) q.1 θ q.2‖ ^ 2)) p (haarN n) ≤
      ENNReal.ofReal (4 * ρ) *
        eLpNorm (fun θ => √(∑ q ∈ S, ‖mdiff (tailProc h) q.1 θ q.2‖ ^ 2)) p (haarN n) := by
    have e1 : (fun θ => √(∑ q ∈ S, ‖mdiff (tailProc h) q.1 θ q.2‖ ^ 2)) =
        fun θ => √(∑ q ∈ S, ‖u q θ‖ ^ 2) :=
      funext fun θ => congrArg _ (Finset.sum_congr rfl fun q hq => by
        rw [(hstep q (hSn q hq)).1 θ])
    have e2 : (fun θ => √(∑ q ∈ S, ‖mdiff (tailProc F) q.1 θ q.2‖ ^ 2)) =
        fun θ => √(∑ q ∈ S, ‖∑ s : Fin 4, (τ q s : ℂ) * lexProj (w q s) (u q) θ‖ ^ 2) :=
      funext fun θ => congrArg _ (Finset.sum_congr rfl fun q hq => by
        rw [(hstep q (hSn q hq)).2 θ])
    rw [e1, e2]
    have hcontF : Continuous fun θ =>
        √(∑ q ∈ S, ‖∑ s : Fin 4, (τ q s : ℂ) * lexProj (w q s) (u q) θ‖ ^ 2) :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun q _ =>
        (continuous_finsetSum _ fun s _ =>
          continuous_const.mul (lexProj (w q s) (u q)).continuous).norm.pow 2)
    have hpt : ∀ θ,
        ‖√(∑ q ∈ S, ‖∑ s : Fin 4, (τ q s : ℂ) * lexProj (w q s) (u q) θ‖ ^ 2)‖ ≤
        ∑ s : Fin 4, √(∑ q ∈ S, ‖lexProj (w q s) (u q) θ‖ ^ 2) := by
      intro θ
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (sqrt_sum_norm_sum_le S Finset.univ _).trans (Finset.sum_le_sum fun s _ => ?_)
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun q _ => ?_)
      have hτ1 : ‖(τ q s : ℂ)‖ ≤ 1 := by
        rcases hτ q s with h' | h' | h' <;> rw [h'] <;> norm_num
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hτ1) 2
    calc eLpNorm (fun θ =>
          √(∑ q ∈ S, ‖∑ s : Fin 4, (τ q s : ℂ) * lexProj (w q s) (u q) θ‖ ^ 2)) p (haarN n)
        ≤ eLpNorm (fun θ => ∑ s : Fin 4, √(∑ q ∈ S, ‖lexProj (w q s) (u q) θ‖ ^ 2)) p
            (haarN n) := eLpNorm_mono_real hcontF.aestronglyMeasurable hpt
      _ ≤ ∑ s : Fin 4, eLpNorm (fun θ => √(∑ q ∈ S, ‖lexProj (w q s) (u q) θ‖ ^ 2)) p
            (haarN n) := by
          have h3 := eLpNorm_sum_le (μ := haarN n) (p := p) (s := (Finset.univ : Finset (Fin 4)))
            (f := fun s θ => √(∑ q ∈ S, ‖lexProj (w q s) (u q) θ‖ ^ 2)) hp1.le
          refine le_trans (le_of_eq (congrArg (fun f => eLpNorm f p (haarN n)) ?_)) h3
          funext θ
          rw [Finset.sum_apply]
      _ ≤ ∑ _s : Fin 4, ENNReal.ofReal ρ *
            eLpNorm (fun θ => √(∑ q ∈ S, ‖u q θ‖ ^ 2)) p (haarN n) :=
          Finset.sum_le_sum fun s _ => eLpNorm_lexProj_family_le hp' hR S (fun q => w q s) hu
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (by norm_num)]
          norm_num
  -- assembling: `b · 4ρ · b`
  rw [hS] at hmid
  calc eLpNorm (fun θ => √(∑ a : κ, ‖F a θ‖ ^ 2)) p (haarN n)
      ≤ _ := (hsq F hF).1
    _ ≤ _ := mul_le_mul' le_rfl (hmid.trans (mul_le_mul' le_rfl (hsq h hh).2))
    _ = _ := by
        have hb0 : 0 ≤ b := zero_le_one.trans hb1
        have e : vMain p ρ c A = b * (4 * ρ * b) := by rw [vMain, ← hb]; ring
        rw [e, ENNReal.ofReal_mul hb0, ENNReal.ofReal_mul (show 0 ≤ 4 * ρ by positivity),
          mul_assoc, mul_assoc]

/-- Check: for `p = 2` all three hypotheses hold simultaneously (`rieszBound_two`,
`burkholderBound_two`, `khintchineBound_two`), so the inequality of Proposition 5.1 holds without
hypotheses, with the constant `vMain 2 1 1 1 = 4`. (For `p = 2` the optimal constant is `1`; the
point here is only to check that the hypotheses are not mutually contradictory.) -/
theorem proposition_5_1_two {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (D : Construction n N)
    (g : ℕ → C(Fin n → UnitAddCircle, ℂ)) (hg : ∀ m ∈ Finset.Icc 1 D.L, IsTrigPoly (g m)) :
    eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (ind (D.H m)) (g m) θ‖ ^ 2)) 2 (haarN n) ≤
      4 * eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) 2 (haarN n) := by
  have h := proposition_5_1 2 ENNReal.one_lt_two ENNReal.ofNat_lt_top 1 1 1 rieszBound_two
    burkholderBound_two khintchineBound_two n N hn hN D g hg
  have hv : vMain 2 1 1 1 = 4 := by
    simp [vMain, bBG]
  rwa [hv, ENNReal.ofReal_ofNat] at h

end MainProof

/-! ## Lemma 4.1 (`lem:scales`): square functions of the scales

CONDITIONALLY on `BurkholderBound` and `KhintchineBound` (for `p` in the first inequality, for `p'`
in the second). `RieszBound` is not needed. All parts independent of Lemma 2.2 are proved
unconditionally: the Fejér kernel, the martingale and duality.

The proof is that of the paper written in independent variables. In the paper
`𝒢_j = σ(Z_j, ξ_{L-j}, …, ξ_1)`, where `Z_j = Z_{j-1} + ξ_{L-j+1}`. For `W = Z_L` we have
`Z_j = W - ξ_1 - … - ξ_{L-j}`, so `𝒢_j = σ(W, ξ_1, …, ξ_{L-j})`, and `W, ξ_1, …, ξ_L` are
independent. The probability space is therefore a product, and the filtration: "the first
coordinates". -/

section ScalesSquare

/-! ### The Fejér kernel -/

/-- The Fejér kernel of order `R` on `𝕋`: `K_R(s) = (1/R) |∑_{0 ≤ k < R} e^{2πiks}|²`. -/
def fejer (R : ℕ) (s : UnitAddCircle) : ℝ :=
  ‖∑ k ∈ Finset.range R, AddCircle.fourier (k : ℤ) s‖ ^ 2 / R

/-- The product of Fejér kernels on `𝕋^n`: `∏_i K_R(θ_i)`. -/
def fejerN (n R : ℕ) (θ : Fin n → UnitAddCircle) : ℝ := ∏ i, fejer R (θ i)

private lemma continuous_fejer (R : ℕ) : Continuous (fejer R) := by
  unfold fejer
  fun_prop

theorem continuous_fejerN (n R : ℕ) : Continuous (fejerN n R) :=
  continuous_finsetProd _ fun i _ => (continuous_fejer R).comp (continuous_apply i)

private lemma fejer_nonneg (R : ℕ) (s : UnitAddCircle) : 0 ≤ fejer R s := by
  unfold fejer
  positivity

/-- The kernel is nonnegative. -/
theorem fejerN_nonneg (n R : ℕ) (θ : Fin n → UnitAddCircle) : 0 ≤ fejerN n R θ :=
  Finset.prod_nonneg fun i _ => fejer_nonneg R (θ i)

private lemma fourier_neg_apply (k : ℤ) (s : UnitAddCircle) :
    AddCircle.fourier k (-s) = conj (AddCircle.fourier k s) := by
  rw [← AddCircle.fourier_neg, AddCircle.fourier_apply, AddCircle.fourier_apply, smul_neg, neg_smul]

/-- The kernel is symmetric. -/
theorem fejerN_neg (n R : ℕ) (θ : Fin n → UnitAddCircle) : fejerN n R (-θ) = fejerN n R θ := by
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [fejer, Pi.neg_apply, fourier_neg_apply, ← map_sum, RCLike.norm_conj]

/-- The number of pairs `(k, k')`, `0 ≤ k, k' < R`, with `k - k' = y` is `(R - |y|)_+`. -/
private lemma count_pairs (R : ℕ) (y : ℤ) :
    ∑ k ∈ Finset.range R, ∑ k' ∈ Finset.range R, (if (k : ℤ) = k' + y then (1 : ℝ) else 0) =
      max ((R : ℝ) - |(y : ℝ)|) 0 := by
  have h1 : ∀ k ∈ Finset.range R, ∑ k' ∈ Finset.range R,
      (if (k : ℤ) = k' + y then (1 : ℝ) else 0) =
        if 0 ≤ (k : ℤ) - y ∧ (k : ℤ) - y < R then 1 else 0 := by
    intro k _
    by_cases h : 0 ≤ (k : ℤ) - y ∧ (k : ℤ) - y < R
    · rw [ite_eq_left h, Finset.sum_eq_single ((k : ℤ) - y).toNat]
      · rw [ite_eq_left (by omega)]
      · intro k' _ hk'
        rw [ite_eq_right (by omega)]
      · intro h'
        rw [Finset.mem_range] at h'
        omega
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun k' hk' => ?_
      rw [Finset.mem_range] at hk'
      rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (Finset.range R).filter (fun k : ℕ => 0 ≤ (k : ℤ) - y ∧ (k : ℤ) - y < R) =
      Finset.Ico (max 0 y).toNat (min (R : ℤ) (R + y)).toNat := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h2, Nat.card_Ico]
  have h3 : (((min (R : ℤ) (R + y)).toNat - (max 0 y).toNat : ℕ) : ℤ) = max ((R : ℤ) - |y|) 0 := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  exact_mod_cast h3

/-- Fourier coefficients of the Fejér kernel: `(1 - |y|/R)_+`. -/
private lemma integral_fejer_mul_conj {R : ℕ} (hR : 1 ≤ R) (y : ℤ) :
    ∫ s, (fejer R s : ℂ) * conj (AddCircle.fourier y s) ∂AddCircle.haarAddCircle =
      ((max (1 - |(y : ℝ)| / (R : ℝ)) 0 : ℝ) : ℂ) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have e : ∀ s : UnitAddCircle, (fejer R s : ℂ) * conj (AddCircle.fourier y s) =
      ∑ k ∈ Finset.range R, ∑ k' ∈ Finset.range R, ((R : ℂ)⁻¹ *
        (AddCircle.fourier (k : ℤ) s * conj (AddCircle.fourier ((k' : ℤ) + y) s))) := by
    intro s
    have h1 : (fejer R s : ℂ) = (R : ℂ)⁻¹ * ((∑ k ∈ Finset.range R, AddCircle.fourier (k : ℤ) s) *
        ∑ k' ∈ Finset.range R, conj (AddCircle.fourier (k' : ℤ) s)) := by
      rw [← map_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq, fejer]
      push_cast
      ring
    rw [h1, Finset.sum_mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [AddCircle.fourier_add, map_mul]
    ring
  have hc : ∀ k k' : ℕ, Integrable (fun s : UnitAddCircle => (R : ℂ)⁻¹ *
      (AddCircle.fourier (k : ℤ) s * conj (AddCircle.fourier ((k' : ℤ) + y) s)))
      AddCircle.haarAddCircle := fun k k' =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  simp only [e]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hc k k']
  simp only [integral_finsetSum _ fun k' _ => hc _ k', integral_const_mul,
    integral_fourier_mul_conj]
  have h2 := count_pairs R y
  have h3 : max (1 - |(y : ℝ)| / (R : ℝ)) 0 = (R : ℝ)⁻¹ * max ((R : ℝ) - |(y : ℝ)|) 0 := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hR0.le), mul_zero, mul_sub, inv_mul_cancel₀ hR0.ne',
      inv_mul_eq_div]
  rw [h3, ← h2]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  split_ifs <;> simp

/-- **The symbol of convolution with the product of Fejér kernels**:
`∫ ∏_i K_R(θ_i) \overline{χ_y(θ)} dθ = ∏_i (1 - |y_i|/R)_+`. -/
theorem integral_fejerN_mul_conj {n R : ℕ} (hR : 1 ≤ R) (y : Fin n → ℤ) :
    ∫ θ, (fejerN n R θ : ℂ) * conj (charN y θ) ∂haarN n =
      ((∏ i, max (1 - |(y i : ℝ)| / (R : ℝ)) 0 : ℝ) : ℂ) := by
  have e : ∀ θ : Fin n → UnitAddCircle, (fejerN n R θ : ℂ) * conj (charN y θ) =
      ∏ i, ((fejer R (θ i) : ℂ) * conj (AddCircle.fourier (y i) (θ i))) := by
    intro θ
    simp only [fejerN, charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, map_prod,
      Complex.ofReal_prod, Finset.prod_mul_distrib]
  simp only [e, haarN]
  rw [integral_fintype_prod_eq_prod
    (fun i (s : UnitAddCircle) => (fejer R s : ℂ) * conj (AddCircle.fourier (y i) s))]
  simp only [integral_fejer_mul_conj hR, Complex.ofReal_prod]

private lemma charN_zero {n : ℕ} : charN (0 : Fin n → ℤ) = 1 := UnitAddTorus.mFourier_zero

/-- The kernel has integral `1`. Together with `fejerN_nonneg` and `fejerN_neg`: it is a symmetric
probability density ("The kernel is a symmetric probability density"). -/
theorem integral_fejerN {n R : ℕ} (hR : 1 ≤ R) : ∫ θ, fejerN n R θ ∂haarN n = 1 := by
  have h := integral_fejerN_mul_conj (n := n) hR 0
  simp only [charN_zero, one_apply, map_one, mul_one, Pi.zero_apply, Int.cast_zero,
    abs_zero, zero_div, sub_zero, max_eq_left zero_le_one, Finset.prod_const_one,
    Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

private lemma isTrigPoly_iff {n : ℕ} (f : C(Fin n → UnitAddCircle, ℂ)) :
    IsTrigPoly f ↔ f ∈ Submodule.span ℂ (Set.range (charN (n := n))) := by
  constructor
  · rintro ⟨S, a, rfl⟩
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  · intro h
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    exact ⟨c.support, c, rfl⟩

private def fejerC (n R : ℕ) : C(Fin n → UnitAddCircle, ℂ) :=
  ⟨fun θ => (fejerN n R θ : ℂ), Complex.continuous_ofReal.comp (continuous_fejerN n R)⟩

private lemma charN_sub_apply {n : ℕ} (y z : Fin n → ℤ) (θ : Fin n → UnitAddCircle) :
    charN (y - z) θ = charN y θ * conj (charN z θ) := by
  have h : charN (-z) θ = conj (charN z θ) := UnitAddTorus.mFourier_neg
  rw [sub_eq_add_neg, charN_add, mul_apply, h]

private lemma isTrigPoly_fejerC (n R : ℕ) : IsTrigPoly (fejerC n R) := by
  classical
  let P : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => Finset.range R
  have e : fejerC n R = ∑ k ∈ P, ∑ k' ∈ P, ((R : ℂ)⁻¹ ^ n) •
      charN ((fun i => (k i : ℤ)) - fun i => (k' i : ℤ)) := by
    ext θ
    have h1 : ∏ i, ∑ k ∈ Finset.range R, AddCircle.fourier (k : ℤ) (θ i) =
        ∑ k ∈ P, charN (fun i => (k i : ℤ)) θ := by
      rw [Finset.prod_univ_sum]
      rfl
    have h2 : (fejerN n R θ : ℂ) = (R : ℂ)⁻¹ ^ n *
        ((∑ k ∈ P, charN (fun i => (k i : ℤ)) θ) *
          conj (∑ k ∈ P, charN (fun i => (k i : ℤ)) θ)) := by
      rw [← h1, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_prod, ← Finset.prod_pow, fejerN]
      simp only [fejer, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    change (fejerN n R θ : ℂ) = _
    rw [h2, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    simp only [Finset.mul_sum, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, charN_sub_apply]
  rw [e, isTrigPoly_iff]
  exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun k' _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private lemma phi_eq_zero {n N : ℕ} (D : Construction n N) (hn : 1 ≤ n) (hN : 1 ≤ N) {l : ℕ}
    (h1 : 1 ≤ l) (hL : l ≤ D.L) : ∀ y ∉ Construction.ball n (D.R l), D.phi l y = 0 := by
  intro y hy
  have hR : D.R l < absMax y := not_le.mp fun h => hy (Construction.mem_ball_of_le h)
  have hR0 : (0 : ℝ) < D.R l := by exact_mod_cast Construction.R_pos D hn hN h1 hL
  have : ∃ i, (D.R l : ℝ) ≤ |(y i : ℝ)| := by
    by_contra h
    push Not at h
    have h2 : absMax y ≤ D.R l := Finset.sup_le fun i _ => by
      have h3 := h i
      have h4 : |y i| < (D.R l : ℤ) := by exact_mod_cast h3
      rw [Int.abs_eq_natAbs] at h4
      omega
    omega
  obtain ⟨i, hi⟩ := this
  refine Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right ?_)
  linarith [(one_le_div hR0).mpr hi]

/-- **`Φ_l` is convolution with the product of Fejér kernels** of order `R_l` (paper: "Let `Φ_l` be
convolution on `𝕋^n` with the product of Fejér kernels with symbol `∏_i (1 - |x_i|/R_l)_+`"):
`(Φ_l f)(θ) = ∫ ∏_i K_{R_l}(η_i) f(θ - η) dη` for every integrable function `f`. -/
theorem Construction.mult_phi_eq_conv {n N : ℕ} (D : Construction n N) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {l : ℕ} (h1 : 1 ≤ l) (hL : l ≤ D.L) {f : (Fin n → UnitAddCircle) → ℂ}
    (hf : Integrable f (haarN n)) (θ : Fin n → UnitAddCircle) :
    mult (D.phi l) f θ = ∫ η, (fejerN n (D.R l) η : ℂ) * f (θ - η) ∂haarN n := by
  have hR : 1 ≤ D.R l := Construction.R_pos D hn hN h1 hL
  have hz := phi_eq_zero D hn hN h1 hL
  have hK : ∀ y, fhat (fejerC n (D.R l)) y = (D.phi l y : ℂ) := fun y =>
    integral_fejerN_mul_conj hR y
  have hKs := IsTrigPoly.eq_sum (isTrigPoly_fejerC n (D.R l))
    (S := Construction.ball n (D.R l))
    fun y hy => by rw [hK, hz y hy, Complex.ofReal_zero]
  have hreg : (AddCircle.haarAddCircle : Measure UnitAddCircle).Regular := by
    unfold AddCircle.haarAddCircle
    infer_instance
  have hneg : (AddCircle.haarAddCircle : Measure UnitAddCircle).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  have hinv : (haarN n).IsNegInvariant := by unfold haarN; infer_instance
  have hinv2 : (haarN n).IsAddLeftInvariant := by unfold haarN; infer_instance
  have e1 : ∫ η, (fejerN n (D.R l) η : ℂ) * f (θ - η) ∂haarN n =
      ∫ x, (fejerN n (D.R l) (θ - x) : ℂ) * f x ∂haarN n := by
    rw [← integral_sub_left_eq_self (fun η => (fejerN n (D.R l) η : ℂ) * f (θ - η)) (haarN n) θ]
    simp only [sub_sub_cancel]
  have e2 : ∀ x, (fejerN n (D.R l) (θ - x) : ℂ) * f x =
      ∑ y ∈ Construction.ball n (D.R l),
        ((D.phi l y : ℂ) * charN y θ) * (f x * conj (charN y x)) := by
    intro x
    have h2 : (fejerN n (D.R l) (θ - x) : ℂ) = fejerC n (D.R l) (θ - x) := rfl
    have h3 : ∀ y : Fin n → ℤ, charN y (θ - x) = charN y θ * conj (charN y x) := by
      intro y
      simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, map_prod,
        ← Finset.prod_mul_distrib, Pi.sub_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← fourier_neg_apply, sub_eq_add_neg]
      simp only [AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
    rw [h2, hKs]
    simp only [hK, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, h3, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hi : ∀ y : Fin n → ℤ, Integrable (fun x => f x * conj (charN y x)) (haarN n) := fun y =>
    hf.mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun x => by rw [RCLike.norm_conj, norm_charN_apply])
  rw [e1]
  simp only [e2]
  rw [integral_finsetSum _ fun y _ => (hi y).const_mul _, mult_eq_sum hz]
  simp only [integral_const_mul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-! ### The martingale in independent variables

`Ω = (𝕋^n)^{L+1}` with the product measure `μ_0 ⊗ … ⊗ μ_L`; the coordinate `ω_0` is `W = Z_L`, and
`ω_l` is `ξ_l`, `1 ≤ l ≤ L`. -/

section Walk

variable {n L : ℕ}

/-- `Z_0 = W - ξ_1 - … - ξ_L`. -/
private def walkZ (ω : Fin (L + 1) → Fin n → UnitAddCircle) : Fin n → UnitAddCircle :=
  ω 0 - ∑ i : Fin L, ω i.succ

private lemma continuous_walkZ : Continuous (walkZ (n := n) (L := L)) := by
  unfold walkZ
  fun_prop

private def idxLE (L j : ℕ) : Finset (Fin (L + 1)) := Finset.univ.filter fun i => (i : ℕ) ≤ j

private def preMap (n L j : ℕ) (ω : Fin (L + 1) → Fin n → UnitAddCircle) :
    idxLE L j → Fin n → UnitAddCircle := fun i => ω i

private lemma measurable_preMap (n L j : ℕ) : Measurable (preMap n L j) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : Fin (L + 1))

/-- The filtration "first coordinates": `ℱ_j = σ(W, ξ_1, …, ξ_j)`; in the paper `𝒢_{L-j}`. -/
private def preFiltration (n L : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin (L + 1) → Fin n → UnitAddCircle)) where
  seq j := MeasurableSpace.comap (preMap n L j) inferInstance
  mono' := by
    rintro i j hij _ ⟨B, hB, rfl⟩
    have hsub : ∀ k ∈ idxLE L i, k ∈ idxLE L j := fun k hk => by
      simp only [idxLE, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
    have hr : Measurable fun (u : idxLE L j → Fin n → UnitAddCircle) (k : idxLE L i) =>
        u ⟨k, hsub k k.property⟩ := Measurable.of_eval fun k => measurable_pi_apply _
    exact ⟨_, hr hB, rfl⟩
  le' j := (measurable_preMap n L j).comap_le

variable (μ : Fin (L + 1) → Measure (Fin n → UnitAddCircle)) [∀ i, IsProbabilityMeasure (μ i)]

private lemma integrable_pi_of_continuous {E : Type*} [NormedAddCommGroup E]
    {u : (Fin (L + 1) → Fin n → UnitAddCircle) → E} (hu : Continuous u) :
    Integrable u (Measure.pi μ) :=
  hu.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The conditional expectation of a product of functions of separate variables: the later variables
are integrated out. -/
private lemma condExp_prod (F : Fin (L + 1) → C(Fin n → UnitAddCircle, ℂ)) (j : ℕ) :
    (Measure.pi μ)[fun ω => ∏ i, F i (ω i) | preFiltration n L j] =ᵐ[Measure.pi μ]
      fun ω => ∏ i : Fin (L + 1), if (i : ℕ) ≤ j then F i (ω i) else ∫ θ, F i θ ∂μ i := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = idxLE L j := ⟨_, rfl⟩
  have hmem : ∀ i : Fin (L + 1), i ∈ S ↔ (i : ℕ) ≤ j := fun i => by
    rw [hS]
    simp only [idxLE, Finset.mem_filter, Finset.mem_univ, true_and]
  let a : (Fin (L + 1) → Fin n → UnitAddCircle) → ℂ := fun ω => ∏ i ∈ S, F i (ω i)
  let b : (Fin (L + 1) → Fin n → UnitAddCircle) → ℂ := fun ω => ∏ i ∈ Sᶜ, F i (ω i)
  have hab : (fun ω => ∏ i, F i (ω i)) = fun ω => ContinuousLinearMap.mul ℝ ℂ (a ω) (b ω) := by
    funext ω
    exact (Finset.prod_mul_prod_compl S fun i => F i (ω i)).symm
  have hac : Continuous a := by fun_prop
  have hbc : Continuous b := by fun_prop
  have ham : StronglyMeasurable[preFiltration n L j] a := by
    have hc : Continuous fun u : idxLE L j → Fin n → UnitAddCircle =>
        ∏ i : idxLE L j, F i (u i) := by fun_prop
    have e : a = (fun u : idxLE L j → Fin n → UnitAddCircle => ∏ i : idxLE L j, F i (u i)) ∘
        preMap n L j := by
      funext ω
      simp only [a, hS, Function.comp, preMap]
      exact (Finset.prod_coe_sort (idxLE L j) fun i => F i (ω i)).symm
    rw [e]
    exact hc.stronglyMeasurable.comp_measurable (comap_measurable _)
  let r : (Fin (L + 1) → Fin n → UnitAddCircle) → (Sᶜ : Finset (Fin (L + 1))) →
      Fin n → UnitAddCircle := fun ω i => ω i
  have hbm : StronglyMeasurable[MeasurableSpace.comap r inferInstance] b := by
    have hc : Continuous fun u : (Sᶜ : Finset (Fin (L + 1))) → Fin n → UnitAddCircle =>
        ∏ i : (Sᶜ : Finset (Fin (L + 1))), F i (u i) := by fun_prop
    have e : b = (fun u : (Sᶜ : Finset (Fin (L + 1))) → Fin n → UnitAddCircle =>
        ∏ i : (Sᶜ : Finset (Fin (L + 1))), F i (u i)) ∘ r := by
      funext ω
      simp only [b, Function.comp, r]
      exact (Finset.prod_coe_sort Sᶜ fun i => F i (ω i)).symm
    rw [e]
    exact hc.stronglyMeasurable.comp_measurable (comap_measurable _)
  have hind : ProbabilityTheory.Indep (MeasurableSpace.comap r inferInstance)
      (preFiltration n L j) (Measure.pi μ) := by
    have h1 : ProbabilityTheory.iIndepFun
        (fun (i : Fin (L + 1)) (ω : Fin (L + 1) → Fin n → UnitAddCircle) => ω i) (Measure.pi μ) :=
      ProbabilityTheory.iIndepFun_pi (X := fun _ θ => θ) fun i => aemeasurable_id
    have h2 := h1.indepFun_finset Sᶜ (idxLE L j) (by rw [← hS]; exact disjoint_compl_left)
      fun i => measurable_pi_apply i
    exact (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mp h2
  have hrm : Measurable r := Measurable.of_eval fun i => measurable_pi_apply (i : Fin (L + 1))
  have hb1 := condExp_indep_eq (μ := Measure.pi μ) hrm.comap_le ((preFiltration n L).le j) hbm hind
  have hbint : ∫ ω, b ω ∂Measure.pi μ =
      ∏ i : Fin (L + 1), if (i : ℕ) ≤ j then (1 : ℂ) else ∫ θ, F i θ ∂μ i := by
    have e : ∀ ω, b ω = ∏ i : Fin (L + 1),
        (if (i : ℕ) ≤ j then (1 : C(Fin n → UnitAddCircle, ℂ)) else F i)
        (ω i) := by
      intro ω
      rw [← Finset.prod_mul_prod_compl S]
      rw [Finset.prod_eq_one fun i hi => ?_, one_mul]
      · exact Finset.prod_congr rfl fun i hi => by
          rw [ite_eq_right fun h => Finset.mem_compl.mp hi ((hmem i).mpr h)]
      · rw [ite_eq_left ((hmem i).mp hi)]
        rfl
    simp only [e]
    rw [integral_fintype_prod_eq_prod fun (i : Fin (L + 1)) (θ : Fin n → UnitAddCircle) =>
      (if (i : ℕ) ≤ j then (1 : C(Fin n → UnitAddCircle, ℂ)) else F i) θ]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · simp
    · rfl
  rw [hab]
  have h3 := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) ham
    (integrable_pi_of_continuous μ (hac.mul hbc)) (integrable_pi_of_continuous μ hbc)
  filter_upwards [h3, hb1] with ω h4 h5
  rw [h4, h5, hbint]
  simp only [ContinuousLinearMap.mul_apply', a]
  rw [← Finset.prod_mul_prod_compl S
      fun i : Fin (L + 1) => if (i : ℕ) ≤ j then F i (ω i) else ∫ θ, F i θ ∂μ i,
    ← Finset.prod_mul_prod_compl S
      fun i : Fin (L + 1) => if (i : ℕ) ≤ j then (1 : ℂ) else ∫ θ, F i θ ∂μ i,
    Finset.prod_eq_one (s := S) fun i hi => ite_eq_left ((hmem i).mp hi), one_mul]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => (ite_eq_left ((hmem i).mp hi)).symm
  · refine Finset.prod_congr rfl fun i hi => ?_
    have h : ¬ (i : ℕ) ≤ j := fun h => Finset.mem_compl.mp hi ((hmem i).mpr h)
    rw [ite_eq_right h, ite_eq_right h]

/-- Translation: `W := z + ξ_1 + … + ξ_L`, that is, `Z_0 = z`; this is the form of
`J^* = E[· | Z_0 = z]`. -/
private def shift (z : Fin n → UnitAddCircle) (ω : Fin (L + 1) → Fin n → UnitAddCircle) :
    Fin (L + 1) → Fin n → UnitAddCircle := Fin.cons (z + ∑ i : Fin L, ω i.succ) fun i => ω i.succ

private lemma continuous_shift :
    Continuous fun q : (Fin n → UnitAddCircle) × (Fin (L + 1) → Fin n → UnitAddCircle) =>
      shift q.1 q.2 := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [shift, Fin.cons_zero]
    fun_prop
  · simp only [shift, Fin.cons_succ]
    fun_prop

private lemma walkZ_shift (z : Fin n → UnitAddCircle) (ω : Fin (L + 1) → Fin n → UnitAddCircle) :
    walkZ (shift z ω) = z := by
  simp only [walkZ, shift, Fin.cons_zero, Fin.cons_succ, add_sub_cancel_right]

/-- `Z_0` is uniformly distributed and `J^*` preserves the integral:
`∫ (∫ Φ(shift z ω) dμ(ω)) dz = ∫ Φ dμ`. -/
private lemma lintegral_shift (h0 : μ 0 = haarN n)
    {Φ : (Fin (L + 1) → Fin n → UnitAddCircle) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ z, ∫⁻ ω, Φ (shift z ω) ∂Measure.pi μ ∂haarN n = ∫⁻ ω, Φ ω ∂Measure.pi μ := by
  have hinv : (haarN n).IsAddRightInvariant := by unfold haarN; infer_instance
  obtain ⟨ν, hν⟩ : ∃ ν, ν = Measure.pi fun i : Fin L => μ ((0 : Fin (L + 1)).succAbove i) :=
    ⟨_, rfl⟩
  have hνp : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have mp := measurePreserving_piFinSuccAbove μ 0
  rw [h0, ← hν] at mp
  let Ψ : (Fin n → UnitAddCircle) × (Fin L → Fin n → UnitAddCircle) → ℝ≥0∞ :=
    fun q => Φ (Fin.cons q.1 q.2)
  have hcons : Measurable fun q : (Fin n → UnitAddCircle) × (Fin L → Fin n → UnitAddCircle) =>
      (Fin.cons q.1 q.2 : Fin (L + 1) → Fin n → UnitAddCircle) := by
    refine Measurable.of_eval fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact measurable_fst
    · simp only [Fin.cons_succ]
      exact (measurable_pi_apply i).comp measurable_snd
  have hΨ : Measurable Ψ := hΦ.comp hcons
  have hsum : Measurable fun q : (Fin n → UnitAddCircle) × (Fin L → Fin n → UnitAddCircle) =>
      (q.1 + ∑ i, q.2 i, q.2) :=
    (measurable_fst.add (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp measurable_snd)).prodMk measurable_snd
  have hR : ∫⁻ ω, Φ ω ∂Measure.pi μ = ∫⁻ ξ, ∫⁻ z, Ψ (z, ξ) ∂haarN n ∂ν := by
    rw [← lintegral_prod_symm _ hΨ.aemeasurable, ← mp.lintegral_comp hΨ]
    refine lintegral_congr fun ω => ?_
    refine congrArg Φ ?_
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rfl
  have hLz : ∀ z, ∫⁻ ω, Φ (shift z ω) ∂Measure.pi μ = ∫⁻ ξ, Ψ (z + ∑ i, ξ i, ξ) ∂ν := by
    intro z
    have hm : Measurable fun q : (Fin n → UnitAddCircle) × (Fin L → Fin n → UnitAddCircle) =>
        Ψ (z + ∑ i, q.2 i, q.2) :=
      (hΨ.comp hsum).comp (measurable_const.prodMk measurable_snd)
    have h1 : ∫⁻ ω, Φ (shift z ω) ∂Measure.pi μ =
        ∫⁻ q, Ψ (z + ∑ i, q.2 i, q.2) ∂((haarN n).prod ν) := by
      rw [← mp.lintegral_comp hm]
      rfl
    rw [h1, lintegral_prod _ hm.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  simp only [hLz]
  have hsw := lintegral_lintegral_swap (μ := haarN n) (ν := ν)
    (f := fun z ξ => Ψ (z + ∑ i, ξ i, ξ)) (hΨ.comp hsum).aemeasurable
  rw [hR, hsw]
  refine lintegral_congr fun ξ => ?_
  exact lintegral_add_right_eq_self (fun z => Ψ (z, ξ)) (∑ i, ξ i)

/-- Contractivity of `J^*` in `L^p(ℓ²)`: for `V_j(z) = ∫ q_j(shift z ω) dμ(ω)`
`‖(∑_j |V_j|²)^{1/2}‖_p ≤ ‖(∑_j |q_j|²)^{1/2}‖_p` (Jensen's inequality and `lintegral_shift`). -/
private lemma eLpNorm_avg_le (h0 : μ 0 = haarN n) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (S : Finset ℕ) {q : ℕ → (Fin (L + 1) → Fin n → UnitAddCircle) → ℂ}
    (hq : ∀ j, Continuous (q j)) {V : ℕ → (Fin n → UnitAddCircle) → ℂ} (hVc : ∀ j, Continuous (V j))
    (hV : ∀ j ∈ S, ∀ z, V j z = ∫ ω, q j (shift z ω) ∂Measure.pi μ) :
    eLpNorm (fun z => √(∑ j ∈ S, ‖V j z‖ ^ 2)) p (haarN n) ≤
      eLpNorm (fun ω => √(∑ j ∈ S, ‖q j ω‖ ^ 2)) p (Measure.pi μ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hP1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp hp1
  let Q : (Fin (L + 1) → Fin n → UnitAddCircle) → EuclideanSpace ℂ S := fun ω =>
    WithLp.toLp 2 fun j => q j ω
  have hQc : Continuous Q := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => hq j)
  have hnorm : ∀ ω, ‖Q ω‖ = √(∑ j ∈ S, ‖q j ω‖ ^ 2) := by
    intro ω
    rw [EuclideanSpace.norm_eq]
    exact congrArg _ (Finset.sum_coe_sort S fun j => ‖q j ω‖ ^ 2)
  have hsc : ∀ z, Continuous fun ω : Fin (L + 1) → Fin n → UnitAddCircle => shift z ω := fun z =>
    continuous_shift.comp (continuous_const.prodMk continuous_id)
  have hpt : ∀ z, ‖√(∑ j ∈ S, ‖V j z‖ ^ 2)‖ₑ ^ p.toReal ≤
      ∫⁻ ω, ‖Q (shift z ω)‖ₑ ^ p.toReal ∂Measure.pi μ := by
    intro z
    have hint : Integrable (fun ω => Q (shift z ω)) (Measure.pi μ) :=
      integrable_pi_of_continuous μ (hQc.comp (hsc z))
    have hI : √(∑ j ∈ S, ‖V j z‖ ^ 2) = ‖∫ ω, Q (shift z ω) ∂Measure.pi μ‖ := by
      rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort S fun j => ‖V j z‖ ^ 2]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      have h1 := (EuclideanSpace.proj (𝕜 := ℂ) j).integral_comp_comm hint
      have h2 : (∫ ω, Q (shift z ω) ∂Measure.pi μ) j =
          ∫ ω, q j (shift z ω) ∂Measure.pi μ := h1.symm
      rw [h2, hV j j.property z]
    rw [hI, eNorm_norm]
    have h3 : eLpNorm' (fun ω => Q (shift z ω)) 1 (Measure.pi μ) ≤
        eLpNorm' (fun ω => Q (shift z ω)) p.toReal (Measure.pi μ) :=
      eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hP1 _ hint.aestronglyMeasurable
    rw [eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at h3
    simp only [ENNReal.rpow_one, one_div, inv_one] at h3
    have h4 := (eNorm_integral_le_lintegral_eNorm fun ω => Q (shift z ω)).trans h3
    have h5 := ENNReal.rpow_le_rpow h4 hP.le
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hP.ne', ENNReal.rpow_one] at h5
  have hVm : AEStronglyMeasurable (fun z => √(∑ j ∈ S, ‖V j z‖ ^ 2)) (haarN n) :=
    Continuous.aestronglyMeasurable (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun j _ => (hVc j).norm.pow 2))
  have hqm : AEStronglyMeasurable (fun ω => √(∑ j ∈ S, ‖q j ω‖ ^ 2)) (Measure.pi μ) :=
    Continuous.aestronglyMeasurable (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun j _ => (hq j).norm.pow 2))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hVm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hqm]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_shift μ h0 (Φ := fun ω => ‖Q ω‖ₑ ^ p.toReal)
    (hQc.measurable.eNorm.pow_const _)]
  exact lintegral_congr fun ω => by rw [← eNorm_norm, hnorm]

variable (a : ℕ → (Fin n → ℤ) → ℝ)

/-- The term of the martingale corresponding to the character `χ_y`: the variables `ω_0, …, ω_j`
remain, and the later ones are replaced by the factors `φ_l(y)`. -/
private def pterm (y : Fin n → ℤ) (j : ℕ) (ω : Fin (L + 1) → Fin n → UnitAddCircle) : ℂ :=
  charN y (ω 0) * ∏ i : Fin L, if (i : ℕ) + 1 ≤ j then charN (-y) (ω i.succ) else (a (i + 1) y : ℂ)

/-- The martingale `N_j = E[f(Z_0) | ℱ_j]` for `f = ∑_{y ∈ S} b_y χ_y`. -/
private def nproc (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) (j : ℕ)
    (ω : Fin (L + 1) → Fin n → UnitAddCircle) : ℂ := ∑ y ∈ S, b y * pterm a y j ω

private lemma continuous_pterm (y : Fin n → ℤ) (j : ℕ) : Continuous (pterm (L := L) a y j) := by
  unfold pterm
  refine Continuous.mul (by fun_prop) (continuous_finsetProd _ fun i _ => ?_)
  split_ifs
  · fun_prop
  · exact continuous_const

private lemma continuous_nproc (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) (j : ℕ) :
    Continuous (nproc (L := L) a S b j) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_pterm a y j)

private lemma charN_add_apply (y : Fin n → ℤ) (θ η : Fin n → UnitAddCircle) :
    charN y (θ + η) = charN y θ * charN y η := by
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma charN_sum_apply (y : Fin n → ℤ) (ξ : Fin L → Fin n → UnitAddCircle) :
    charN y (∑ i, ξ i) = ∏ i, charN y (ξ i) := by
  classical
  have h : ∀ s : Finset (Fin L), charN y (∑ i ∈ s, ξ i) = ∏ i ∈ s, charN y (ξ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [charN, UnitAddTorus.mFourier]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, charN_add_apply, ih]
  exact h Finset.univ

private lemma charN_mul_charN_neg (y : Fin n → ℤ) (θ : Fin n → UnitAddCircle) :
    charN y θ * charN (-y) θ = 1 := by
  have h : charN (y + -y) θ = charN y θ * charN (-y) θ := by rw [charN_add]; rfl
  rw [← h, add_neg_cancel, charN_zero]
  rfl

private lemma charN_neg_arg (y : Fin n → ℤ) (θ : Fin n → UnitAddCircle) :
    charN y (-θ) = charN (-y) θ := by
  have h1 := charN_add_apply y θ (-θ)
  have h2 := charN_mul_charN_neg y θ
  have h3 : charN y (0 : Fin n → UnitAddCircle) = 1 := by simp [charN, UnitAddTorus.mFourier]
  rw [add_neg_cancel, h3] at h1
  have h4 : charN y θ ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact zero_ne_one h2
  exact mul_left_cancel₀ h4 (h1.symm.trans h2.symm)

/-- The last term of the martingale is `f(Z_0)`. -/
private lemma nproc_last (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ)
    (ω : Fin (L + 1) → Fin n → UnitAddCircle) :
    nproc a S b L ω = (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) (walkZ ω) := by
  simp only [nproc, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [walkZ, sub_eq_add_neg, charN_add_apply, charN_neg_arg, charN_sum_apply, pterm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => ite_eq_left (by omega)

variable {a}

/-- `E[N_L | ℱ_j] = N_j`. -/
private lemma condExp_nproc_last
    (ha : ∀ i : Fin L, ∀ y, ∫ θ, charN y θ ∂μ i.succ = (a (i + 1) y : ℂ))
    (hs : ∀ l y, a l (-y) = a l y) (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) (j : ℕ) :
    (Measure.pi μ)[nproc a S b L | preFiltration n L j] =ᵐ[Measure.pi μ] nproc a S b j := by
  have hterm : ∀ y, (Measure.pi μ)[pterm a y L | preFiltration n L j] =ᵐ[Measure.pi μ]
      pterm a y j := by
    intro y
    let F : Fin (L + 1) → C(Fin n → UnitAddCircle, ℂ) := Fin.cons (charN y) fun _ => charN (-y)
    have h := condExp_prod μ F j
    have e1 : (fun ω => ∏ i, F i (ω i)) = pterm a y L := by
      funext ω
      rw [Fin.prod_univ_succ, pterm]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (by omega)).symm
    have e2 : (fun ω : Fin (L + 1) → Fin n → UnitAddCircle => ∏ i : Fin (L + 1),
        if (i : ℕ) ≤ j then F i (ω i) else ∫ θ, F i θ ∂μ i) = pterm a y j := by
      funext ω
      rw [Fin.prod_univ_succ, pterm]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, F, Fin.cons_succ, ha, hs]
    rwa [e1, e2] at h
  have e : nproc a S b L = ∑ y ∈ S, b y • pterm (L := L) a y L := by
    funext ω
    simp only [nproc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  refine (condExp_finsetSum (fun y _ => (integrable_pi_of_continuous μ
    (continuous_pterm a y L)).smul (b y)) _).trans ?_
  have h2 : ∀ y ∈ S, (Measure.pi μ)[b y • pterm (L := L) a y L | preFiltration n L j]
      =ᵐ[Measure.pi μ] b y • pterm a y j := fun y _ =>
    (condExp_smul (b y) _ _).trans ((hterm y).const_smul (b y))
  filter_upwards [(Finset.eventually_all S).mpr h2] with ω hω
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl hω

private lemma stronglyMeasurable_nproc (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) (j : ℕ) :
    StronglyMeasurable[preFiltration n L j] (nproc a S b j) := by
  have hmem : ∀ i : Fin (L + 1), (i : ℕ) ≤ j →
      Measurable[preFiltration n L j] fun ω : Fin (L + 1) → Fin n → UnitAddCircle => ω i := by
    intro i hi
    have hi' : i ∈ idxLE L j := by
      simp only [idxLE, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi
    exact (measurable_pi_apply (⟨i, hi'⟩ : idxLE L j)).comp (comap_measurable (preMap n L j))
  refine Finset.stronglyMeasurable_fun_sum _ fun y _ => ?_
  refine StronglyMeasurable.const_mul ?_ _
  refine StronglyMeasurable.mul ?_ (Finset.stronglyMeasurable_fun_prod _ fun i _ => ?_)
  · exact (charN y).continuous.stronglyMeasurable.comp_measurable (hmem 0 (by simp))
  · split_ifs with h
    · exact (charN (-y)).continuous.stronglyMeasurable.comp_measurable
        (hmem i.succ (by rw [Fin.val_succ]; exact h))
    · exact stronglyMeasurable_const

/-- `J^* N_j`: the multiplier with symbol `∏_{l > j} φ_l²`. -/
private lemma integral_nproc_shift
    (ha : ∀ i : Fin L, ∀ y, ∫ θ, charN y θ ∂μ i.succ = (a (i + 1) y : ℂ))
    (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) (j : ℕ) (z : Fin n → UnitAddCircle) :
    ∫ ω, nproc a S b j (shift z ω) ∂Measure.pi μ =
      mult (fun y => ∏ i : Fin L, if (i : ℕ) + 1 ≤ j then 1 else a (i + 1) y ^ 2)
        (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) z := by
  have hsc : Continuous fun ω : Fin (L + 1) → Fin n → UnitAddCircle => shift z ω :=
    continuous_shift.comp (continuous_const.prodMk continuous_id)
  have hterm : ∀ y, ∫ ω, pterm a y j (shift z ω) ∂Measure.pi μ =
      charN y z * ((∏ i : Fin L, if (i : ℕ) + 1 ≤ j then 1 else a (i + 1) y ^ 2 : ℝ) : ℂ) := by
    intro y
    let G : Fin (L + 1) → C(Fin n → UnitAddCircle, ℂ) := Fin.cons 1 fun i =>
      if (i : ℕ) + 1 ≤ j then 1 else (a (i + 1) y : ℂ) • charN y
    have e : ∀ ω : Fin (L + 1) → Fin n → UnitAddCircle,
        pterm a y j (shift z ω) = charN y z * ∏ i, G i (ω i) := by
      intro ω
      simp only [pterm, shift, Fin.cons_zero, Fin.cons_succ]
      rw [charN_add_apply, charN_sum_apply, mul_assoc, ← Finset.prod_mul_distrib,
        Fin.prod_univ_succ]
      congr 1
      have h0 : G 0 (ω 0) = 1 := rfl
      rw [h0, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [G, Fin.cons_succ]
      split_ifs
      · rw [charN_mul_charN_neg]
        rfl
      · rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp only [e]
    rw [integral_const_mul, integral_fintype_prod_eq_prod fun i => G i, Fin.prod_univ_succ]
    have h0 : ∫ θ, G 0 θ ∂μ 0 = 1 := by simp [G]
    rw [h0, one_mul, Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [G, Fin.cons_succ]
    split_ifs
    · simp
    · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, ha]
      push_cast
      ring
  have hc : ∀ y, Integrable (fun ω => b y * pterm a y j (shift z ω)) (Measure.pi μ) := fun y =>
    integrable_pi_of_continuous μ (continuous_const.mul ((continuous_pterm a y j).comp hsc))
  simp only [nproc]
  rw [integral_finsetSum _ fun y _ => hc y, mult_sum]
  simp only [integral_const_mul, hterm, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Lemma 2.2 with `M = 1` for the martingale `N_0, …, N_L`. -/
private lemma eLpNorm_mdiff_nproc_le (h0 : μ 0 = haarN n)
    (ha : ∀ i : Fin L, ∀ y, ∫ θ, charN y θ ∂μ i.succ = (a (i + 1) y : ℂ))
    (hs : ∀ l y, a l (-y) = a l y) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {c A : ℝ}
    (hB : BurkholderBound.{0} p c) (hK : KhintchineBound.{0} p A) (S : Finset (Fin n → ℤ))
    (b : (Fin n → ℤ) → ℂ) :
    eLpNorm (fun ω => √(∑ j ∈ Finset.range (L + 1), ‖mdiff (nproc a S b) j ω‖ ^ 2)) p
        (Measure.pi μ) ≤
      ENNReal.ofReal (bBG p c A) *
        eLpNorm (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) p (haarN n) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℂ Unit, ‖v‖ = 1 :=
    ⟨EuclideanSpace.single () 1, by simp⟩
  let ℓ : ℂ →L[ℝ] EuclideanSpace ℂ Unit :=
    (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  let X : ℕ → (Fin (L + 1) → Fin n → UnitAddCircle) → EuclideanSpace ℂ Unit := fun j ω =>
    ℓ (nproc a S b j ω)
  have hℓ : ∀ z : ℂ, ‖ℓ z‖ = ‖z‖ := fun z => by
    change ‖z • v‖ = ‖z‖
    rw [norm_smul, hv, mul_one]
  have hint : ∀ j, Integrable (nproc a S b j) (Measure.pi μ) := fun j =>
    integrable_pi_of_continuous μ (continuous_nproc a S b j)
  have hXc : ∀ j, Continuous (X j) := fun j => ℓ.continuous.comp (continuous_nproc a S b j)
  have h1 := square_function_finite hp1 hp hB hK Unit (Fin (L + 1) → Fin n → UnitAddCircle)
    (Measure.pi μ) L (preFiltration n L) X
    (fun j _ => ℓ.continuous.comp_stronglyMeasurable (stronglyMeasurable_nproc S b j))
    (fun i j hij _ => by
      have h2 : (Measure.pi μ)[nproc a S b j | preFiltration n L i] =ᵐ[Measure.pi μ]
          nproc a S b i :=
        (condExp_congr_ae (condExp_nproc_last μ ha hs S b j).symm).trans
          ((condExp_condExp_of_le ((preFiltration n L).mono hij) ((preFiltration n L).le j)).trans
            (condExp_nproc_last μ ha hs S b i))
      exact (ℓ.comp_condExp_comm (hint j)).symm.trans (h2.fun_comp ℓ))
    (fun j _ => MemLp.of_bound (hXc j).aestronglyMeasurable
      ‖(⟨_, hXc j⟩ : C(Fin (L + 1) → Fin n → UnitAddCircle, _))‖
      (.of_forall fun ω => ContinuousMap.norm_coe_le_norm ⟨_, hXc j⟩ ω))
  have e1 : ∀ j ω, ‖mdiff X j ω‖ = ‖mdiff (nproc a S b) j ω‖ := by
    intro j ω
    cases j with
    | zero => exact hℓ _
    | succ j =>
      simp only [mdiff, X]
      rw [← map_sub, hℓ]
  simp only [e1, sum_mdiff] at h1
  refine h1.2.trans (mul_le_mul' le_rfl (le_of_eq ?_))
  have hf := (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)).continuous
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hXc L).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable]
  congr 1
  have e2 : ∀ ω, ‖X L ω‖ₑ =
      ‖(∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) (walkZ ω)‖ₑ := by
    intro ω
    rw [← eNorm_norm, hℓ, nproc_last, eNorm_norm]
  simp only [e2]
  rw [← lintegral_shift μ h0 (Φ := fun ω =>
    ‖(∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) (walkZ ω)‖ₑ ^ p.toReal)
    ((hf.comp continuous_walkZ).measurable.eNorm.pow_const _)]
  simp only [walkZ_shift, lintegral_const, measure_univ, mul_one]

end Walk

/-! ### The first inequality -/

/-- The distribution of `ξ_l`: the measure with density `∏_i K_R(θ_i)` with respect to Haar
measure. -/
def fejerMeasure (n R : ℕ) : Measure (Fin n → UnitAddCircle) :=
  (haarN n).withDensity fun θ => ENNReal.ofReal (fejerN n R θ)

private lemma isProbabilityMeasure_fejer {n R : ℕ} (hR : 1 ≤ R) :
    IsProbabilityMeasure (fejerMeasure n R) := by
  constructor
  rw [fejerMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous (continuous_fejerN n R))
      (.of_forall (fejerN_nonneg n R)), integral_fejerN hR, ENNReal.ofReal_one]

private lemma integral_charN_fejer {n R : ℕ} (hR : 1 ≤ R) (y : Fin n → ℤ) :
    ∫ θ, charN y θ ∂fejerMeasure n R =
      ((∏ i, max (1 - |(y i : ℝ)| / (R : ℝ)) 0 : ℝ) : ℂ) := by
  have hm : Measurable fun θ => ENNReal.ofReal (fejerN n R θ) :=
    (continuous_fejerN n R).measurable.ennreal_ofReal
  rw [fejerMeasure, integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := integral_fejerN_mul_conj hR (-y)
  simp only [Pi.neg_apply, Int.cast_neg, abs_neg] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  have h2 : conj (charN (-y) θ) = charN y θ := by
    have h3 : charN (-y) θ = conj (charN y θ) := UnitAddTorus.mFourier_neg
    rw [h3, Complex.conj_conj]
  simp only [h2, ENNReal.toReal_ofReal (fejerN_nonneg n R θ), Complex.real_smul]

private lemma mult_congr_ae {n : ℕ} (σ : (Fin n → ℤ) → ℝ) {f g : (Fin n → UnitAddCircle) → ℂ}
    (h : f =ᵐ[haarN n] g) : mult σ f = mult σ g := by
  refine finsum_congr fun y => ?_
  have : ∫ x, f x * conj (charN y x) ∂haarN n = ∫ x, g x * conj (charN y x) ∂haarN n :=
    integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])
  rw [this]

namespace Construction

variable {n N : ℕ} (D : Construction n N)

private lemma prod_eq_symU {j : ℕ} (y : Fin n → ℤ) :
    ∏ i : Fin D.L, (if (i : ℕ) + 1 ≤ j then 1 else D.phi (i + 1) y ^ 2) = D.symU (j + 1) y := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i + 1 ≤ j then 1 else D.phi (i + 1) y ^ 2) D.L,
    Finset.range_eq_Ico, Finset.prod_Ico_add' (fun l => if l ≤ j then 1 else D.phi l y ^ 2) 0 D.L 1,
    symU, ite_eq_right (Nat.succ_ne_zero j)]
  have h : ∀ l, (if l ≤ j then (1 : ℝ) else D.phi l y ^ 2) =
      if ¬ l ≤ j then D.phi l y ^ 2 else 1 := fun l => by split_ifs <;> rfl
  simp only [h]
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  omega

private lemma phi_neg (l : ℕ) (y : Fin n → ℤ) : D.phi l (-y) = D.phi l y := by
  simp only [phi, Pi.neg_apply, Int.cast_neg, abs_neg]

/-- The first inequality of Lemma 4.1 for the polynomial `f = ∑_{y ∈ S} b_y χ_y`. -/
private lemma square_function_D_trig {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {c A : ℝ}
    (hB : BurkholderBound.{0} p c) (hK : KhintchineBound.{0} p A) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) :
    eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L,
        ‖mult (D.symD m) (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) θ‖ ^ 2)) p
        (haarN n) ≤
      ENNReal.ofReal (bBG p c A) *
        eLpNorm (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) p (haarN n) := by
  have hR : ∀ i : Fin D.L, 1 ≤ D.R (i + 1) := fun i =>
    Construction.R_pos D hn hN (by omega) (by omega)
  let μ : Fin (D.L + 1) → Measure (Fin n → UnitAddCircle) :=
    Fin.cons (haarN n) fun i => fejerMeasure n (D.R (i + 1))
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact inferInstanceAs (IsProbabilityMeasure (haarN n))
    · exact isProbabilityMeasure_fejer (hR i)
  have h0 : μ 0 = haarN n := rfl
  have ha : ∀ i : Fin D.L, ∀ y, ∫ θ, charN y θ ∂μ i.succ = (D.phi (i + 1) y : ℂ) := fun i y =>
    integral_charN_fejer (hR i) y
  let f : C(Fin n → UnitAddCircle, ℂ) := ∑ y ∈ S, b y • charN y
  let q : ℕ → (Fin (D.L + 1) → Fin n → UnitAddCircle) → ℂ := mdiff (nproc D.phi S b)
  have hNc : ∀ j, Continuous (nproc (L := D.L) D.phi S b j) := continuous_nproc D.phi S b
  have hq : ∀ j, Continuous (q j) := by
    intro j
    cases j with
    | zero => exact hNc 0
    | succ j => exact (hNc (j + 1)).sub (hNc j)
  have hsc : ∀ z, Continuous fun ω : Fin (D.L + 1) → Fin n → UnitAddCircle => shift z ω := fun z =>
    continuous_shift.comp (continuous_const.prodMk continuous_id)
  -- `J^* N_j = U_{j+1} f`
  have hU : ∀ j z, ∫ ω, nproc D.phi S b j (shift z ω) ∂Measure.pi μ =
      mult (D.symU (j + 1)) f z := by
    intro j z
    rw [integral_nproc_shift μ ha S b j z]
    simp only [prod_eq_symU]
    rfl
  -- `J^* δ_m = D_m f`
  have hV : ∀ j ∈ Finset.range D.L, ∀ z, mult (D.symD (j + 1)) f z =
      ∫ ω, q j (shift z ω) ∂Measure.pi μ := by
    intro j hj z
    rw [Finset.mem_range] at hj
    cases j with
    | zero =>
      have e : D.symD (0 + 1) = D.symU (0 + 1) := by
        funext y
        rw [symD, ite_eq_left ⟨le_rfl, hj⟩, Nat.add_sub_cancel, Construction.symU_zero, sub_zero]
      rw [e]
      exact (hU 0 z).symm
    | succ j =>
      have e : ∫ ω, q (j + 1) (shift z ω) ∂Measure.pi μ =
          mult (D.symU (j + 1 + 1)) f z - mult (D.symU (j + 1)) f z := by
        rw [← hU, ← hU]
        exact integral_sub (integrable_pi_of_continuous μ ((hNc (j + 1)).comp (hsc z)))
          (integrable_pi_of_continuous μ ((hNc j).comp (hsc z)))
      rw [e]
      simp only [f]
      rw [mult_sum, mult_sum, mult_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [symD, ite_eq_left ⟨by omega, hj⟩, Nat.add_sub_cancel]
      push_cast
      ring
  have h1 := eLpNorm_avg_le μ h0 hp1.le hp (Finset.range D.L) hq
    (V := fun j z => mult (D.symD (j + 1)) f z)
    (fun j => (mult (D.symD (j + 1)) f).continuous) hV
  have h2 := eLpNorm_mdiff_nproc_le μ h0 ha (D.phi_neg) hp1 hp hB hK S b
  have e1 : (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2)) =
      fun θ => √(∑ j ∈ Finset.range D.L, ‖mult (D.symD (j + 1)) f θ‖ ^ 2) := by
    funext θ
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun m => ‖mult (D.symD m) f θ‖ ^ 2) 0 D.L 1]
    refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have h3 : eLpNorm (fun ω => √(∑ j ∈ Finset.range D.L, ‖q j ω‖ ^ 2)) p (Measure.pi μ) ≤
      eLpNorm (fun ω => √(∑ j ∈ Finset.range (D.L + 1), ‖q j ω‖ ^ 2)) p (Measure.pi μ) := by
    refine eLpNorm_mono_real (Continuous.aestronglyMeasurable (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun j _ => (hq j).norm.pow 2))) fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ _)) fun _ _ _ => sq_nonneg _)
  change eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2)) p (haarN n) ≤ _
  rw [e1]
  exact h1.trans (h3.trans h2)

/-- **Lemma 4.1** (`lem:scales`), the first inequality, CONDITIONALLY on `BurkholderBound p c`
and `KhintchineBound p A`: `‖(∑_{m=1}^L |D_m f|²)^{1/2}‖_p ≤ b_p ‖f‖_p` for every `f ∈ L^p(𝕋^n)`,
`1 < p < ∞`, `b_p = bBG p c A`. -/
theorem square_function_D_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p < ∞) {c A : ℝ}
    (hB : BurkholderBound.{0} p c) (hK : KhintchineBound.{0} p A) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (f : Lp ℂ p (haarN n)) :
    eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2)) p (haarN n) ≤
      ENNReal.ofReal (bBG p c A) * eLpNorm f p (haarN n) := by
  obtain ⟨B, -, hBD, -⟩ := Construction.exists_finset D hn hN
  -- the left side is the norm of a finite-rank operator `Λ`, so it depends continuously on `f`
  let v : (Fin n → ℤ) → C(Fin n → UnitAddCircle, EuclideanSpace ℂ (Finset.Icc 1 D.L)) := fun y =>
    ⟨fun θ => WithLp.toLp 2 fun m => (D.symD m y : ℂ) * charN y θ,
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m =>
        continuous_const.mul (charN y).continuous)⟩
  let G : Lp ℂ p (haarN n) → C(Fin n → UnitAddCircle, EuclideanSpace ℂ (Finset.Icc 1 D.L)) :=
    fun f => ∑ y ∈ B, coeff (haarN n) p (charN y) f • v y
  let Λ : Lp ℂ p (haarN n) → Lp (EuclideanSpace ℂ (Finset.Icc 1 D.L)) p (haarN n) := fun f =>
    ContinuousMap.toLp p (haarN n) ℂ (G f)
  have hΛ : Continuous Λ := (ContinuousMap.toLp p (haarN n) ℂ).continuous.comp
    (continuous_finsetSum _ fun y _ =>
      (coeff (haarN n) p (charN y)).continuous.smul continuous_const)
  have hG : ∀ (f : Lp ℂ p (haarN n)) θ,
      ‖G f θ‖ = √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2) := by
    intro f θ
    rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort (Finset.Icc 1 D.L)
      fun m => ‖mult (D.symD m) f θ‖ ^ 2]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    congr 2
    rw [mult_eq_sum (hBD m)]
    simp only [G, v, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousMap.coe_mk, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, coeff_apply]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hLHS : ∀ f : Lp ℂ p (haarN n),
      eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2)) p
      (haarN n) = ‖Λ f‖ₑ := by
    intro f
    rw [Lp.eNorm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (haarN n) (G f))]
    simp only [← hG]
    rw [eLpNorm_norm]
    exact (G f).continuous.aestronglyMeasurable
  rw [hLHS, ← Lp.eNorm_def]
  have hcl : IsClosed {f : Lp ℂ p (haarN n) | ‖Λ f‖ₑ ≤ ENNReal.ofReal (bBG p c A) * ‖f‖ₑ} :=
    isClosed_le (continuous_eNorm.comp hΛ)
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp continuous_eNorm)
  have hspan : ∀ f ∈ Submodule.span ℂ (Set.range fun y : Fin n → ℤ =>
      ContinuousMap.toLp p (haarN n) ℂ (charN y)),
      ‖Λ f‖ₑ ≤ ENNReal.ofReal (bBG p c A) * ‖f‖ₑ := by
    intro f hf
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    have e : (a.sum fun y z => z • ContinuousMap.toLp p (haarN n) ℂ (charN y)) =
        ContinuousMap.toLp p (haarN n) ℂ (∑ y ∈ a.support, a y • charN y) := by
      simp only [Finsupp.sum, map_sum, map_smul]
    have hae := ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n)
      (∑ y ∈ a.support, a y • charN y)
    rw [e, ← hLHS, Lp.eNorm_def, eLpNorm_congr_ae hae]
    simp only [mult_congr_ae _ hae]
    exact D.square_function_D_trig hp1 hp.ne hB hK hn hN a.support a
  have hmem : f ∈ (Submodule.span ℂ (Set.range fun y : Fin n → ℤ =>
      ContinuousMap.toLp p (haarN n) ℂ (charN y))).topologicalClosure := by
    rw [span_charN_topologicalClosure hp.ne n]
    exact Submodule.mem_top
  exact closure_minimal (fun g hg => hspan g hg) hcl hmem

end Construction

/-! ### The second inequality: duality -/

/-- A multiplier with a real symbol is self-adjoint: `∫ (T_σ u) \bar w = ∫ u \overline{T_σ w}`. -/
private lemma integral_mult_mul_conj {n : ℕ} {σ : (Fin n → ℤ) → ℝ} {B : Finset (Fin n → ℤ)}
    (hσ : ∀ y ∉ B, σ y = 0) {u w : (Fin n → UnitAddCircle) → ℂ} (hu : Integrable u (haarN n))
    (hw : Integrable w (haarN n)) :
    ∫ θ, mult σ u θ * conj (w θ) ∂haarN n = ∫ θ, u θ * conj (mult σ w θ) ∂haarN n := by
  have hw' : Integrable (fun θ => conj (w θ)) (haarN n) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hw
  have i1 : ∀ y : Fin n → ℤ, Integrable (fun θ => charN y θ * conj (w θ)) (haarN n) := fun y =>
    hw'.bdd_mul (c := 1) (by fun_prop) (.of_forall fun θ => (norm_charN_apply y θ).le)
  have i2 : ∀ y : Fin n → ℤ, Integrable (fun θ => u θ * conj (charN y θ)) (haarN n) := fun y =>
    hu.mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun θ => by rw [RCLike.norm_conj, norm_charN_apply])
  have h3 : ∀ y : Fin n → ℤ, conj (∫ x, w x * conj (charN y x) ∂haarN n) =
      ∫ θ, charN y θ * conj (w θ) ∂haarN n := by
    intro y
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [map_mul, Complex.conj_conj, mul_comm]
  rw [mult_eq_sum hσ, mult_eq_sum hσ]
  have e1 : ∀ θ, (∑ y ∈ B, ((σ y : ℂ) * ∫ x, u x * conj (charN y x) ∂haarN n) • charN y :
      C(Fin n → UnitAddCircle, ℂ)) θ * conj (w θ) =
      ∑ y ∈ B, ((σ y : ℂ) * ∫ x, u x * conj (charN y x) ∂haarN n) *
        (charN y θ * conj (w θ)) := by
    intro θ
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, mul_assoc]
  have e2 : ∀ θ, u θ * conj ((∑ y ∈ B, ((σ y : ℂ) * ∫ x, w x * conj (charN y x) ∂haarN n) •
      charN y : C(Fin n → UnitAddCircle, ℂ)) θ) =
      ∑ y ∈ B, ((σ y : ℂ) * conj (∫ x, w x * conj (charN y x) ∂haarN n)) *
        (u θ * conj (charN y θ)) := by
    intro θ
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [e1, e2]
  rw [integral_finsetSum _ fun y _ => (i1 y).const_mul _,
    integral_finsetSum _ fun y _ => (i2 y).const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_const_mul, h3]
  ring

/-- **Lemma 4.1** (`lem:scales`), the second inequality, CONDITIONALLY on `BurkholderBound p' c'`
and `KhintchineBound p' A'`, where `1/p + 1/p' = 1`:
`‖∑_{m=1}^L D_m g_m‖_p ≤ b_{p'} ‖(∑_{m=1}^L |g_m|²)^{1/2}‖_p` for all
`g_1, …, g_L ∈ L^p(𝕋^n)`, `1 < p < ∞`, `b_{p'} = bBG p' c' A'`. -/
theorem Construction.norm_sum_D_le {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p p']
    (hp1 : 1 < p) (hp : p < ∞) {c' A' : ℝ} (hB : BurkholderBound.{0} p' c')
    (hK : KhintchineBound.{0} p' A') {n N : ℕ} (D : Construction n N) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (g : ℕ → Lp ℂ p (haarN n)) :
    eLpNorm (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) θ) p (haarN n) ≤
      ENNReal.ofReal (bBG p' c' A') *
        eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) p (haarN n) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hPt : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.ne).mpr hp1
  have hc := ENNReal.HolderConjugate.toReal (p := p) (q := p') hPt
  have hPt' : 1 < p'.toReal := hc.symm.lt
  have hp'top : p' ≠ ∞ := fun h => by
    rw [h, ENNReal.toReal_top] at hPt'
    linarith
  have hp1' : 1 < p' := by
    rw [← ENNReal.toReal_one] at hPt'
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp'top).mp hPt'
  have hp0' : p' ≠ 0 := (zero_lt_one.trans hp1').ne'
  have hfact : Fact (1 ≤ p') := ⟨hp1'.le⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = p.toReal := ⟨_, rfl⟩
  obtain ⟨P', hPdef'⟩ : ∃ P', P' = p'.toReal := ⟨_, rfl⟩
  rw [← hPdef, ← hPdef'] at hc
  have hP1 : 1 < P := hPdef ▸ hPt
  have hP0 : 0 < P := zero_lt_one.trans hP1
  have hP0' : 0 < P' := zero_lt_one.trans hc.symm.lt
  obtain ⟨B, -, hBD, -⟩ := Construction.exists_finset D hn hN
  -- `S = ∑_m D_m g_m` is a trigonometric polynomial
  let S : C(Fin n → UnitAddCircle, ℂ) := ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m)
  have hS : (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) θ) = S := by
    funext θ
    simp only [S, FunLike.coe_sum, Finset.sum_apply]
  -- the test function `h = |S|^{p-2} S`, `|h| = |S|^{p-1}`
  let h : (Fin n → UnitAddCircle) → ℂ := fun θ => ((‖S θ‖ ^ (P - 2) : ℝ) : ℂ) * S θ
  have hhn : ∀ θ, ‖h θ‖ = ‖S θ‖ ^ (P - 1) := by
    intro θ
    simp only [h]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases (norm_nonneg (S θ)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · nth_rewrite 2 [← Real.rpow_one ‖S θ‖]
      rw [← Real.rpow_add h0]
      congr 1
      ring
  have hSh : ∀ θ, S θ * conj (h θ) = ((‖S θ‖ ^ P : ℝ) : ℂ) := by
    intro θ
    simp only [h, map_mul, Complex.conj_ofReal]
    rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    congr 1
    rcases (norm_nonneg (S θ)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hP0.ne']
      ring
    · rw [← Real.rpow_two, ← Real.rpow_add h0]
      congr 1
      ring
  have hhm : AEStronglyMeasurable h (haarN n) := by
    have h1 : Measurable h := (Complex.measurable_ofReal.comp
      (S.continuous.norm.measurable.pow_const (P - 2))).mul S.continuous.measurable
    exact h1.aestronglyMeasurable
  have hhL : MemLp h p' (haarN n) := by
    refine MemLp.of_bound hhm (‖S‖ ^ (P - 1)) (.of_forall fun θ => ?_)
    rw [hhn]
    exact Real.rpow_le_rpow (norm_nonneg _) (S.norm_coe_le_norm θ) (by linarith)
  have hhi : Integrable h (haarN n) := hhL.integrable hp1'.le
  have hgi : ∀ m, Integrable (g m) (haarN n) := fun m => (Lp.memLp (g m)).integrable hp1.le
  -- the first inequality for `h` and the exponent `p'`
  have hDh : eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) h θ‖ ^ 2)) p'
      (haarN n) ≤ ENNReal.ofReal (bBG p' c' A') * eLpNorm h p' (haarN n) := by
    have h1 := D.square_function_D_le hp1' hp'top.lt_top hB hK hn hN (hhL.toLp h)
    simp only [mult_congr_ae _ hhL.coeFn_toLp] at h1
    rwa [eLpNorm_congr_ae hhL.coeFn_toLp] at h1
  -- `I = ‖S‖_p^p`
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ θ, ‖S θ‖ₑ ^ P ∂haarN n := ⟨_, rfl⟩
  have hSm : AEStronglyMeasurable S (haarN n) := S.continuous.aestronglyMeasurable
  have hSn : eLpNorm S p (haarN n) = I ^ (1 / P) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp.ne hSm, ← hPdef, hI]
  have hIt : I ≠ ∞ := by
    have h1 : eLpNorm S p (haarN n) < ∞ := (MemLp.of_bound (p := p) hSm ‖S‖
      (.of_forall fun θ => S.norm_coe_le_norm θ)).eLpNorm_lt_top
    rw [hSn] at h1
    intro h2
    rw [h2, ENNReal.top_rpow_of_pos (by positivity)] at h1
    exact lt_irrefl _ h1
  have hhI : eLpNorm h p' (haarN n) = I ^ (1 / P') := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0' hp'top hhm, ← hPdef', hI]
    congr 1
    refine lintegral_congr fun θ => ?_
    rw [← ofReal_norm (h θ), hhn, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
      ofReal_norm, ← ENNReal.rpow_mul, hc.sub_one_mul_conj]
  -- `I = |∫ S \bar h| ≤ ∫ (∑ |g_m|²)^{1/2} (∑ |D_m h|²)^{1/2}`
  let u : (Fin n → UnitAddCircle) → ℝ := fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)
  let w : (Fin n → UnitAddCircle) → ℝ := fun θ =>
    √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) h θ‖ ^ 2)
  have hum : AEStronglyMeasurable u (haarN n) :=
    (memLp_sqrt_sum_sq (Finset.Icc 1 D.L) g).aestronglyMeasurable
  have hwm : AEStronglyMeasurable w (haarN n) :=
    Continuous.aestronglyMeasurable (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun m _ => (mult (D.symD m) h).continuous.norm.pow 2))
  have hgw : ∀ m, Integrable (fun θ => g m θ * conj (mult (D.symD m) h θ)) (haarN n) := fun m =>
    (hgi m).mul_bdd (c := ‖mult (D.symD m) h‖) (by fun_prop)
      (.of_forall fun θ => by
        rw [RCLike.norm_conj]
        exact (mult (D.symD m) h).norm_coe_le_norm θ)
  have hhc : Integrable (fun θ => conj (h θ)) (haarN n) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hhi
  have hdual : ∫ θ, S θ * conj (h θ) ∂haarN n =
      ∫ θ, ∑ m ∈ Finset.Icc 1 D.L, g m θ * conj (mult (D.symD m) h θ) ∂haarN n := by
    rw [integral_finsetSum _ fun m _ => hgw m]
    have e : ∀ θ, S θ * conj (h θ) =
        ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) θ * conj (h θ) := by
      intro θ
      simp only [S, FunLike.coe_sum, Finset.sum_apply, Finset.sum_mul]
    simp only [e]
    rw [integral_finsetSum _ fun m _ => hhc.bdd_mul (c := ‖mult (D.symD m) (g m)‖)
      (mult (D.symD m) (g m)).continuous.aestronglyMeasurable
      (.of_forall fun θ => (mult (D.symD m) (g m)).norm_coe_le_norm θ)]
    exact Finset.sum_congr rfl fun m _ => integral_mult_mul_conj (hBD m) (hgi m) hhi
  have hI1 : I = ‖∫ θ, S θ * conj (h θ) ∂haarN n‖ₑ := by
    have hSP : Integrable (fun θ => ‖S θ‖ ^ P) (haarN n) :=
      integrable_of_continuous (S.continuous.norm.rpow_const fun _ => .inr hP0.le)
    simp only [hSh]
    rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun θ => Real.rpow_nonneg (norm_nonneg _) _),
      ofReal_integral_eq_lintegral_ofReal hSP
        (.of_forall fun θ => Real.rpow_nonneg (norm_nonneg _) _), hI]
    refine lintegral_congr fun θ => ?_
    rw [← ofReal_norm (S θ), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP0.le]
  have hI2 : I ≤ ∫⁻ θ, (fun θ => ‖u θ‖ₑ) θ * (fun θ => ‖w θ‖ₑ) θ ∂haarN n := by
    rw [hI1, hdual]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun θ => ?_)
    have h1 : ‖∑ m ∈ Finset.Icc 1 D.L, g m θ * conj (mult (D.symD m) h θ)‖ ≤ u θ * w θ := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, RCLike.norm_conj]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have hu0 : 0 ≤ u θ := Real.sqrt_nonneg _
    have hw0 : 0 ≤ w θ := Real.sqrt_nonneg _
    simp only
    rw [← ofReal_norm, ← ofReal_norm (u θ), ← ofReal_norm (w θ), Real.norm_of_nonneg hu0,
      Real.norm_of_nonneg hw0, ← ENNReal.ofReal_mul hu0]
    exact ENNReal.ofReal_le_ofReal h1
  have hI3 : I ≤ eLpNorm u p (haarN n) * (ENNReal.ofReal (bBG p' c' A') * I ^ (1 / P')) := by
    refine hI2.trans
      ((ENNReal.lintegral_mul_le_Lp_mul_Lq (haarN n) hc hum.eNorm hwm.eNorm).trans ?_)
    have e1 : (∫⁻ θ, ‖u θ‖ₑ ^ P ∂haarN n) ^ (1 / P) = eLpNorm u p (haarN n) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp.ne hum, ← hPdef]
    have e2 : (∫⁻ θ, ‖w θ‖ₑ ^ P' ∂haarN n) ^ (1 / P') = eLpNorm w p' (haarN n) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0' hp'top hwm, ← hPdef']
    rw [e1, e2, ← hhI]
    exact mul_le_mul' le_rfl hDh
  rw [hS, hSn]
  rcases eq_or_ne I 0 with hI0 | hI0
  · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  · have hq0 : I ^ (1 / P') ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hIt).ne'
    have hqt : I ^ (1 / P') ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hIt
    have hsplit : I ^ (1 / P) * I ^ (1 / P') = I := by
      rw [← ENNReal.rpow_add _ _ hI0 hIt, one_div, one_div, hc.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    have h1 : I ^ (1 / P) * I ^ (1 / P') ≤
        ENNReal.ofReal (bBG p' c' A') * eLpNorm u p (haarN n) * I ^ (1 / P') := by
      rw [hsplit]
      refine hI3.trans (le_of_eq ?_)
      ring
    have h2 := mul_le_mul' h1 (le_refl (I ^ (1 / P'))⁻¹)
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hq0 hqt, mul_one, mul_one] at h2

/-! ### Checks -/

/-- Check: the right side of the second inequality is finite, and the left side is the norm of a
continuous function, so both inequalities of Lemma 4.1 concern finite numbers. -/
theorem Construction.memLp_scales {p : ℝ≥0∞} {n N : ℕ} (D : Construction n N)
    (f : Lp ℂ p (haarN n)) (g : ℕ → Lp ℂ p (haarN n)) :
    MemLp (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2)) p (haarN n) ∧
      MemLp (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) θ) p (haarN n) ∧
      MemLp (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) p (haarN n) := by
  have hcont : ∀ {E : Type} [NormedAddCommGroup E] {u : (Fin n → UnitAddCircle) → E},
      Continuous u → MemLp u p (haarN n) := fun {E} _ {u} hu =>
    MemLp.of_bound hu.aestronglyMeasurable ‖(⟨u, hu⟩ : C(Fin n → UnitAddCircle, E))‖
      (.of_forall fun θ => ContinuousMap.norm_coe_le_norm ⟨u, hu⟩ θ)
  exact ⟨hcont (Real.continuous_sqrt.comp (continuous_finsetSum _ fun m _ =>
      (mult (D.symD m) f).continuous.norm.pow 2)),
    hcont (continuous_finsetSum _ fun m _ => (mult (D.symD m) (g m)).continuous),
    memLp_sqrt_sum_sq _ g⟩

/-- Check: for `p = p' = 2` both inequalities of Lemma 4.1 without any hypotheses, with the constant
`bBG 2 1 1 = 1`. -/
theorem Construction.scales_two {n N : ℕ} (D : Construction n N) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (f : Lp ℂ 2 (haarN n)) (g : ℕ → Lp ℂ 2 (haarN n)) :
    eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2)) 2 (haarN n) ≤
        eLpNorm f 2 (haarN n) ∧
      eLpNorm (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) θ) 2 (haarN n) ≤
        eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) 2 (haarN n) := by
  have hb : bBG 2 1 1 = 1 := by simp [bBG]
  have h1 := D.square_function_D_le ENNReal.one_lt_two ENNReal.ofNat_lt_top burkholderBound_two
    khintchineBound_two hn hN f
  have h2 := D.norm_sum_D_le (p := 2) (p' := 2) ENNReal.one_lt_two ENNReal.ofNat_lt_top
    burkholderBound_two khintchineBound_two hn hN g
  rw [hb, ENNReal.ofReal_one, one_mul] at h1 h2
  exact ⟨h1, h2⟩

end ScalesSquare

/-! ## Theorem 1.2 (`thm:sets`): proof

CONDITIONALLY on two theorems from the literature, written below as `RieszTheorem`
and `BurkholderTheorem` (`theorem_1_2`). The third cited fact, `KhintchineTheorem`, is proved;
the version in which it is a hypothesis is `theorem_1_2_of_khintchine`. Each of these facts says
that the corresponding constant exists for every `1 < p < ∞`; it says nothing about `p = 1`
and `p = ∞`. -/

section ProofOfTheoremSets

/-- **Assumption from the literature (M. Riesz), not proved in this file**: for every `1 < p < ∞`
the Riesz projection onto the frequencies `≥ 0` is bounded on `L^p(𝕋)`. In the paper: the
Hollenbeck–Verbitsky theorem, cited after Fu–Li, with the sharp constant `ρ_p = 1/sin(π/p)`; here
only finiteness. -/
def RieszTheorem : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ → ∃ ρ : ℝ, RieszBound p ρ

/-- **Assumption from the literature (Burkholder), not proved in this file**: for every `1 < p < ∞`
the transforms of real martingales by constant signs are bounded in `L^p`, with a constant depending
only on `p`. Cited in the paper after Bañuelos, Theorem 1.1.1. Probability spaces in `Type`. -/
def BurkholderTheorem : Prop :=
  ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∃ c : ℝ, BurkholderBound.{0} p c

/-- **The Kahane–Khintchine inequality for `ℓ²`**: for every `1 < p < ∞` there is a constant `A`
in `KhintchineBound p A`. Cited in the paper after van Neerven, Proposition 2.7; proved here,
see `khintchineTheorem`. -/
def KhintchineTheorem : Prop :=
  ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∃ A : ℝ, KhintchineBound.{0} p A

/-- `KhintchineTheorem` is true (unconditionally): a corollary of `exists_khintchineBound`. -/
theorem khintchineTheorem : KhintchineTheorem := fun _ hp1 hp =>
  exists_khintchineBound (zero_lt_one.trans hp1).ne' hp.ne

/-- The constant from the proof of Theorem 1.2: `C_p = 1 + 12 ρ_p b_{p'} b_p³`. -/
def cSets (p p' : ℝ≥0∞) (ρ c A c' A' : ℝ) : ℝ :=
  1 + 12 * ρ * bBG p' c' A' * bBG p c A ^ 3

private lemma sum_shift_down_eq {M : Type*} [AddCommMonoid M] (a : ℕ → M) (L : ℕ) (h0 : a 0 = 0) :
    ∑ m ∈ Finset.Icc 1 L, a (m - 1) = ∑ m ∈ Finset.Icc 1 L, if m + 1 ≤ L then a m else 0 := by
  have h1 : Finset.Icc 1 L = Finset.Ico (0 + 1) (L + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [← Finset.sum_filter]
  conv_lhs => rw [h1, ← Finset.sum_Ico_add' (fun m => a (m - 1)) 0 L 1]
  simp only [Nat.add_sub_cancel]
  symm
  refine Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hm hm'
    rw [show m = 0 by omega, h0]

private lemma sum_shift_up_eq {M : Type*} [AddCommMonoid M] (a : ℕ → M) (L : ℕ)
    (h0 : a (L + 1) = 0) :
    ∑ m ∈ Finset.Icc 1 L, a (m + 1) = ∑ m ∈ Finset.Icc 1 L, if 2 ≤ m then a m else 0 := by
  have h1 : Finset.Icc 1 L = Finset.Ico 1 (L + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [← Finset.sum_filter]
  conv_lhs => rw [h1, Finset.sum_Ico_add' a 1 (L + 1) 1]
  symm
  refine Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hm hm'
    rw [show m = L + 1 by omega, h0]

private lemma sum_down_le (c : ℕ → ℝ) (hc : ∀ m, 0 ≤ c m) (L : ℕ) :
    ∑ m ∈ Finset.Icc 1 L, (if m + 1 ≤ L then c (m + 1) else 0) ≤ ∑ m ∈ Finset.Icc 1 L, c m := by
  rw [← Finset.sum_filter]
  have h : (Finset.Icc 1 L).filter (fun m => m + 1 ≤ L) = Finset.Ico 1 L := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, Finset.sum_Ico_add' c 1 L 1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => hc m
  simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
  omega

private lemma sum_up_le (c : ℕ → ℝ) (hc : ∀ m, 0 ≤ c m) (L : ℕ) :
    ∑ m ∈ Finset.Icc 1 L, (if 2 ≤ m then c (m - 1) else 0) ≤ ∑ m ∈ Finset.Icc 1 L, c m := by
  rw [← Finset.sum_filter]
  have h : (Finset.Icc 1 L).filter (fun m => 2 ≤ m) = Finset.Ico (1 + 1) (L + 1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, ← Finset.sum_Ico_add' (fun m => c (m - 1)) 1 L 1]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => hc m
  simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
  omega

private lemma mult_zero_fun {n : ℕ} (σ : (Fin n → ℤ) → ℝ) {p : ℝ≥0∞} :
    mult σ (0 : Lp ℂ p (haarN n)) = 0 := by
  rw [mult_congr_ae σ (Lp.coeFn_zero ℂ p (haarN n)), mult]
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero]
  exact zero_smul ℂ (charN y)

private lemma mult_zero_symbol {n : ℕ} (f : (Fin n → UnitAddCircle) → ℂ) :
    mult (fun _ => 0) f = 0 := by
  rw [mult_eq_sum (S := ∅) fun _ _ => rfl, Finset.sum_empty]

namespace Construction

variable {n N : ℕ} (D : Construction n N)

private lemma symD_zero : D.symD 0 = fun _ => 0 := by
  funext x
  rw [symD, ite_eq_right (by omega)]

private lemma symD_succ_L : D.symD (D.L + 1) = fun _ => 0 := by
  funext x
  rw [symD, ite_eq_right (by omega)]

/-- **A step of the proof of Theorem 1.2**:
`‖∑_m D̃_m g_m‖_p ≤ 3 b_{p'} ‖(∑_m |g_m|²)^{1/2}‖_p`, from the second inequality of Lemma 4.1
applied to the three parts `D̃_m = D_{m-1} + D_m + D_{m+1}`. -/
theorem norm_sum_Dt_le {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p p'] (hp1 : 1 < p)
    (hp : p < ∞) {c' A' : ℝ} (hB : BurkholderBound.{0} p' c') (hK : KhintchineBound.{0} p' A')
    (hn : 1 ≤ n) (hN : 1 ≤ N) (g : ℕ → Lp ℂ p (haarN n)) :
    eLpNorm (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symDt m) (g m) θ) p (haarN n) ≤
      ENNReal.ofReal (3 * bBG p' c' A') *
        eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) p (haarN n) := by
  obtain ⟨B, -, hBD, -⟩ := Construction.exists_finset D hn hN
  -- shifted families, completed by zeros
  let g₁ : ℕ → Lp ℂ p (haarN n) := fun m => if m + 1 ≤ D.L then g (m + 1) else 0
  let g₃ : ℕ → Lp ℂ p (haarN n) := fun m => if 2 ≤ m then g (m - 1) else 0
  have hsplit : ∀ m, mult (D.symDt m) (g m) = mult (D.symD (m - 1)) (g m) +
      mult (D.symD m) (g m) + mult (D.symD (m + 1)) (g m) := by
    intro m
    have hDt : ∀ y ∉ B, D.symDt m y = 0 := fun y hy => by
      rw [symDt, hBD _ y hy, hBD _ y hy, hBD _ y hy, add_zero, add_zero]
    rw [mult_eq_sum hDt, mult_eq_sum (hBD (m - 1)), mult_eq_sum (hBD m), mult_eq_sum (hBD (m + 1)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Eq.trans ?_ ((add_smul _ _ (charN y)).trans
      (congrArg (· + _) (add_smul _ _ (charN y))))
    congr 1
    rw [symDt]
    push_cast
    ring
  have h1 : ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD (m - 1)) (g m) =
      ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g₁ m) := by
    have h := sum_shift_down_eq (fun m => mult (D.symD m) (g (m + 1))) D.L
      (by simp only [symD_zero]; exact mult_zero_symbol _)
    refine Eq.trans (Finset.sum_congr rfl fun m hm => ?_) (h.trans
      (Finset.sum_congr rfl fun m _ => ?_))
    · rw [Finset.mem_Icc] at hm
      rw [Nat.sub_add_cancel hm.1]
    · by_cases hm : m + 1 ≤ D.L
      · simp only [g₁, hm, ite_true]
      · simp only [g₁, hm, ite_false]
        exact (mult_zero_fun _).symm
  have h3 : ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD (m + 1)) (g m) =
      ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g₃ m) := by
    have h := sum_shift_up_eq (fun m => mult (D.symD m) (g (m - 1))) D.L
      (by simp only [symD_succ_L]; exact mult_zero_symbol _)
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (h.trans
      (Finset.sum_congr rfl fun m _ => ?_))
    · rw [Nat.add_sub_cancel]
    · by_cases hm : 2 ≤ m
      · simp only [g₃, hm, ite_true]
      · simp only [g₃, hm, ite_false]
        exact (mult_zero_fun _).symm
  have hsum : (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symDt m) (g m) θ) =
      ((fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g₁ m) θ) +
        fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) θ) +
        fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g₃ m) θ := by
    have e : ∑ m ∈ Finset.Icc 1 D.L, mult (D.symDt m) (g m) =
        ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g₁ m) +
          ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) +
          ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g₃ m) := by
      rw [← h1, ← h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => hsplit m
    funext θ
    have e2 := congrArg (fun F : C(Fin n → UnitAddCircle, ℂ) => F θ) e
    simpa only [FunLike.coe_add, FunLike.coe_sum, Pi.add_apply, Finset.sum_apply] using e2
  -- the square function of a shifted family is not larger
  have hle : ∀ g' : ℕ → Lp ℂ p (haarN n),
      (∀ᵐ θ ∂haarN n, ∑ m ∈ Finset.Icc 1 D.L, ‖g' m θ‖ ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2) →
      eLpNorm (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g' m) θ) p (haarN n) ≤
        ENNReal.ofReal (bBG p' c' A') *
          eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) p (haarN n) := by
    intro g' hg'
    refine (D.norm_sum_D_le hp1 hp hB hK hn hN g').trans (mul_le_mul' le_rfl ?_)
    refine eLpNorm_mono_ae_real (memLp_sqrt_sum_sq _ g').aestronglyMeasurable ?_
    filter_upwards [hg'] with θ hθ
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hθ
  have hz : ∀ᵐ θ ∂haarN n, (0 : Lp ℂ p (haarN n)) θ = 0 := Lp.coeFn_zero ℂ p (haarN n)
  have b1 := hle g₁ (by
    filter_upwards [hz] with θ hθ
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
      (sum_down_le (fun m => ‖g m θ‖ ^ 2) (fun _ => sq_nonneg _) D.L)
    by_cases hm : m + 1 ≤ D.L
    · simp only [g₁, hm, ite_true]
    · simp only [g₁, hm, ite_false, hθ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow])
  have b2 := hle g (.of_forall fun θ => le_rfl)
  have b3 := hle g₃ (by
    filter_upwards [hz] with θ hθ
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
      (sum_up_le (fun m => ‖g m θ‖ ^ 2) (fun _ => sq_nonneg _) D.L)
    by_cases hm : 2 ≤ m
    · simp only [g₃, hm, ite_true]
    · simp only [g₃, hm, ite_false, hθ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow])
  rw [hsum]
  refine (eLpNorm_add_le hp1.le).trans ((add_le_add (eLpNorm_add_le hp1.le) le_rfl).trans ?_)
  refine (add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

/-- **Theorem 1.2, quantitative version for fixed `p`** (CONDITIONALLY). For EVERY construction `D`
of Section 3 and `1 < p < ∞`, `1/p + 1/p' = 1`:
`‖A‖_p ≤ 1 + 12 ρ b_{p'} b_p³`, under the hypotheses `RieszBound p ρ` and `BurkholderBound`
and `KhintchineBound` for `p` and for `p'`. The constant does not depend on `n, N, D`. -/
theorem norm_T_A_le {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p p'] (hp1 : 1 < p)
    (hp : p < ∞) {ρ c A c' A' : ℝ} (hR : RieszBound p ρ) (hB : BurkholderBound.{0} p c)
    (hK : KhintchineBound.{0} p A) (hB' : BurkholderBound.{0} p' c')
    (hK' : KhintchineBound.{0} p' A') (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ‖T p (D.finite_A hn hN).toFinset‖ ≤ cSets p p' ρ c A c' A' := by
  have hρ : 0 ≤ ρ := RieszBound.nonneg hp.ne hR
  have hb : 1 ≤ bBG p c A := le_max_left _ _
  have hb' : 1 ≤ bBG p' c' A' := le_max_left _ _
  have hC : 0 ≤ cSets p p' ρ c A c' A' := by
    unfold cSets
    positivity
  obtain ⟨B, -, hBD, -⟩ := Construction.exists_finset D hn hN
  refine (norm_T_le_iff p hp.ne _ hC).mpr fun f _ => ?_
  -- `D_m f` and `T_{H_m} D_m f`
  let u : ℕ → C(Fin n → UnitAddCircle, ℂ) := fun m => mult (D.symD m) f
  let G : ℕ → C(Fin n → UnitAddCircle, ℂ) := fun m => mult (ind (D.H m)) (u m)
  let g : ℕ → Lp ℂ p (haarN n) := fun m => ContinuousMap.toLp p (haarN n) ℂ (G m)
  have hgG : ∀ m, g m =ᵐ[haarN n] G m := fun m => ContinuousMap.coeFn_toLp (haarN n) (G m)
  have hu : ∀ m, IsTrigPoly (u m) := fun m => ⟨B, _, mult_eq_sum (hBD m) f⟩
  let S : C(Fin n → UnitAddCircle, ℂ) := ∑ m ∈ Finset.Icc 1 D.L, mult (D.symDt m) (G m)
  have hT : T p (D.finite_A hn hN).toFinset f =
      ContinuousMap.toLp p (haarN n) ℂ S + D.remainder p f := by
    rw [D.T_A_eq hn hN p f, map_sum]
  have hS : ‖ContinuousMap.toLp p (haarN n) ℂ S‖ ≤
      12 * ρ * bBG p' c' A' * bBG p c A ^ 3 * ‖f‖ := by
    have e1 : (S : (Fin n → UnitAddCircle) → ℂ) =
        fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symDt m) (g m) θ := by
      funext θ
      simp only [S, FunLike.coe_sum, Finset.sum_apply, mult_congr_ae _ (hgG _)]
    have e2 : eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) p (haarN n) =
        eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (ind (D.H m)) (u m) θ‖ ^ 2)) p
          (haarN n) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [(Finset.eventually_all (Finset.Icc 1 D.L)).mpr fun m _ => hgG m] with θ hθ
      exact congrArg _ (Finset.sum_congr rfl fun m hm => by rw [hθ m hm])
    have s1 := D.norm_sum_Dt_le hp1 hp hB' hK' hn hN g
    have s2 := proposition_5_1 p hp1 hp ρ c A hR hB hK n N hn hN D u fun m _ => hu m
    have s3 := D.square_function_D_le hp1 hp hB hK hn hN f
    rw [e2] at s1
    have s4 := s1.trans (mul_le_mul' le_rfl (s2.trans (mul_le_mul' le_rfl s3)))
    rw [← e1, ← eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n) S),
      ← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm f] at s4
    have hv : 0 ≤ vMain p ρ c A := by
      unfold vMain
      positivity
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hb), ← ENNReal.ofReal_mul hv,
      ← ENNReal.ofReal_mul (by positivity)] at s4
    have hr : 0 ≤ 3 * bBG p' c' A' * (vMain p ρ c A * (bBG p c A * ‖f‖)) := by positivity
    refine ((ENNReal.ofReal_le_ofReal_iff hr).mp s4).trans (le_of_eq ?_)
    rw [vMain]
    ring
  rw [hT]
  calc ‖ContinuousMap.toLp p (haarN n) ℂ S + D.remainder p f‖
      ≤ ‖ContinuousMap.toLp p (haarN n) ℂ S‖ + ‖D.remainder p f‖ := norm_add_le _ _
    _ ≤ 12 * ρ * bBG p' c' A' * bBG p c A ^ 3 * ‖f‖ + 1 * ‖f‖ :=
        add_le_add hS ((D.remainder p).le_of_opNorm_le (D.norm_remainder_le hn hN p) f)
    _ = cSets p p' ρ c A c' A' * ‖f‖ := by
        rw [cSets]
        ring

/-- Check: for `p = 2` the quantitative version without any hypotheses, with the constant
`cSets 2 2 1 1 1 1 1 = 13`. (The optimal constant for `p = 2` is `1`.) -/
theorem norm_T_A_two (hn : 1 ≤ n) (hN : 1 ≤ N) : ‖T 2 (D.finite_A hn hN).toFinset‖ ≤ 13 := by
  have h := D.norm_T_A_le (p := 2) (p' := 2) ENNReal.one_lt_two ENNReal.ofNat_lt_top rieszBound_two
    burkholderBound_two khintchineBound_two burkholderBound_two khintchineBound_two hn hN
  have hc : cSets 2 2 1 1 1 1 1 = 13 := by
    simp only [cSets, bBG, max_self, mul_one, Real.one_rpow, one_pow, zero_le_one, max_eq_left]
    norm_num
  rwa [hc] at h

end Construction

/-- The exponent conjugate to `p ∈ (1, ∞)` also lies in `(1, ∞)`. -/
private lemma exists_conj {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) :
    ∃ p' : ℝ≥0∞, ENNReal.HolderConjugate p p' ∧ 1 < p' ∧ p' < ∞ := by
  have hPt : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.ne).mpr hp1
  have hinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp1.le
  have hc : ENNReal.HolderConjugate p (1 - p⁻¹)⁻¹ := by
    rw [ENNReal.holderConjugate_iff, inv_inv]
    exact add_tsub_cancel_of_le hinv
  have hr := ENNReal.HolderConjugate.toReal (p := p) (q := (1 - p⁻¹)⁻¹) hPt
  have hPt' := hr.symm.lt
  have htop : (1 - p⁻¹)⁻¹ ≠ ∞ := fun h => by
    rw [h, ENNReal.toReal_top] at hPt'
    linarith
  refine ⟨_, hc, ?_, htop.lt_top⟩
  rw [← ENNReal.toReal_one] at hPt'
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mp hPt'

/-- **Theorem 1.2** (`thm:sets`), CONDITIONALLY on `RieszTheorem`, `BurkholderTheorem`
and `KhintchineTheorem`. `C_p = 1 + 12 ρ_p b_{p'} b_p³` is chosen before `n, N`; the set `A` comes
from the construction of Section 3, which does not depend on `p`. -/
theorem theorem_1_2_of_khintchine (hR : RieszTheorem) (hB : BurkholderTheorem)
    (hK : KhintchineTheorem) : Theorem_1_2 := by
  -- the constant `C_p` for each `p` separately
  have hC : ∀ p : ℝ≥0∞, ∃ C : ℝ, ∀ [Fact (1 ≤ p)], 1 < p → p < ∞ → ∀ (n N : ℕ) (hn : 1 ≤ n)
      (hN : 1 ≤ N) (D : Construction n N), ‖T p (D.finite_A hn hN).toFinset‖ ≤ C := by
    intro p
    by_cases h : 1 < p ∧ p < ∞
    · obtain ⟨hp1, hp⟩ := h
      have hfact : Fact (1 ≤ p) := ⟨hp1.le⟩
      obtain ⟨p', hpp, hp1', hp'⟩ := exists_conj hp1 hp
      obtain ⟨ρ, hρ⟩ := hR p hp1 hp
      obtain ⟨c, hc⟩ := hB p hp1 hp
      obtain ⟨A, hA⟩ := hK p hp1 hp
      obtain ⟨c', hc'⟩ := hB p' hp1' hp'
      obtain ⟨A', hA'⟩ := hK p' hp1' hp'
      exact ⟨cSets p p' ρ c A c' A', fun _ _ n N hn hN D =>
        D.norm_T_A_le hp1 hp hρ hc hA hc' hA' hn hN⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose C hC using hC
  refine ⟨C, fun n N hn hN => ?_⟩
  obtain ⟨D⟩ := Construction.exists_construction hn N
  refine ⟨(D.finite_A hn hN).toFinset, fun y hy => ?_, fun p _ hp1 hp => hC p hp1 hp n N hn hN D⟩
  exact (D.finite_A hn hN).mem_toFinset.mpr (D.mem_A_of_abs_le hn hN hy)

/-- **Theorem 1.2** (`thm:sets`), CONDITIONALLY on TWO theorems from the literature:
`RieszTheorem` and `BurkholderTheorem`. The Kahane–Khintchine inequality is proved
(`khintchineTheorem`). -/
theorem theorem_1_2 (hR : RieszTheorem) (hB : BurkholderTheorem) : Theorem_1_2 :=
  theorem_1_2_of_khintchine hR hB khintchineTheorem

end ProofOfTheoremSets

/-! ## Theorem 1.1 (`thm:basis`): analysis on `𝕋^∞`

The steps of the proof of Theorem 1.1 which do not depend on the enumeration. -/

section InfiniteTorus

/-! ### Transfer of the norm of a multiplier to a torus with more variables -/

/-- A common form of the averaging `E_n` from the proof of Theorem 1.1. Let `π : X → Y` carry the
measure `μ` to `ν`, and let the characters `χX (ι i)` be the compositions `χY i ∘ π`. Then the norm
of `T_F` on `L^p(X)` is `≤` the norm on `L^p(Y)`. Proof: `T_F = T_F E`, where `E = E[· | π]` is a
contraction on `L^p`. (In the paper the norms are equal; here the upper estimate suffices.) -/
theorem norm_multiplier_map_le {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : X → Y} (hπ : MeasurePreserving π μ ν) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {I J : Type*} {χX : J → C(X, ℂ)} {χY : I → C(Y, ℂ)} (ι : I ↪ J)
    (hχ : ∀ i x, χX (ι i) x = χY i (π x)) (F : Finset I) :
    ‖multiplier μ p χX (F.map ι)‖ ≤ ‖multiplier ν p χY F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  have hp1 : 1 ≤ p := Fact.out
  have hle : MeasurableSpace.comap π inferInstance ≤ (inferInstance : MeasurableSpace X) :=
    hπ.measurable.comap_le
  have hfi : Integrable f μ := (Lp.memLp f).integrable hp1
  -- `E f = E[f | π] = g ∘ π`
  obtain ⟨g, hgm, hg⟩ := (stronglyMeasurable_condExp (μ := μ) (f := f)
    (m := MeasurableSpace.comap π inferInstance)).exists_eq_measurable_comp
  have hnorm : eLpNorm g p ν ≤ eLpNorm f p μ := by
    rw [← eLpNorm_comp_measurePreserving hgm.aestronglyMeasurable hπ, ← hg]
    exact eLpNorm_condExp_le_eLpNorm f hp1
  have hgL : MemLp g p ν := by
    rw [← hπ.map_eq]
    refine (memLp_map_measure_iff hgm.aestronglyMeasurable hπ.measurable.aemeasurable).mpr ?_
    rw [← hg]
    exact (Lp.memLp f).condExp hp1
  -- the Fourier coefficients do not change
  have hcoeff : ∀ i, coeff μ p (χX (ι i)) f = coeff ν p (χY i) (hgL.toLp g) := by
    intro i
    have hsm : StronglyMeasurable[MeasurableSpace.comap π inferInstance]
        fun x => conj (χX (ι i) x) := by
      have e : (fun x => conj (χX (ι i) x)) = (fun y => conj (χY i y)) ∘ π := by
        funext x
        simp only [Function.comp, hχ]
      rw [e]
      exact (Measurable.stronglyMeasurable (by fun_prop)).comp_measurable (comap_measurable π)
    have hprod : Integrable (fun x => ContinuousLinearMap.mul ℝ ℂ (conj (χX (ι i) x)) (f x)) μ :=
      hfi.bdd_mul (c := ‖χX (ι i)‖) (by fun_prop)
        (.of_forall fun x => by
          rw [RCLike.norm_conj]
          exact (χX (ι i)).norm_coe_le_norm x)
    have h1 := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hsm hprod hfi
    have h2 := integral_condExp hle (μ := μ)
      (f := fun x => ContinuousLinearMap.mul ℝ ℂ (conj (χX (ι i) x)) (f x))
    rw [integral_congr_ae h1] at h2
    have h3 : ∫ x, (fun y => g y * conj (χY i y)) (π x) ∂μ = ∫ y, g y * conj (χY i y) ∂ν := by
      rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable]
      exact (hgm.mul (Measurable.stronglyMeasurable (by fun_prop))).aestronglyMeasurable
    calc coeff μ p (χX (ι i)) f = ∫ x, f x * conj (χX (ι i) x) ∂μ := rfl
      _ = ∫ x, ContinuousLinearMap.mul ℝ ℂ (conj (χX (ι i) x)) (f x) ∂μ :=
          integral_congr_ae (.of_forall fun x => mul_comm _ _)
      _ = ∫ x, (fun y => g y * conj (χY i y)) (π x) ∂μ := by
          rw [← h2]
          refine integral_congr_ae (.of_forall fun x => ?_)
          have h4 := congrFun hg x
          simp only [Function.comp] at h4
          simp only [ContinuousLinearMap.mul_apply', h4, hχ]
          exact mul_comm _ _
      _ = ∫ y, g y * conj (χY i y) ∂ν := h3
      _ = coeff ν p (χY i) (hgL.toLp g) := by
          rw [coeff_apply]
          refine integral_congr_ae ?_
          filter_upwards [hgL.coeFn_toLp] with y hy
          rw [hy]
  -- `T_F f = (T_F g) ∘ π`
  let GX : C(X, ℂ) := ∑ i ∈ F, coeff ν p (χY i) (hgL.toLp g) • χX (ι i)
  let GY : C(Y, ℂ) := ∑ i ∈ F, coeff ν p (χY i) (hgL.toLp g) • χY i
  have e1 : multiplier μ p χX (F.map ι) f = ContinuousMap.toLp p μ ℂ GX := by
    simp only [multiplier_apply, Finset.sum_map, hcoeff, GX, map_sum, map_smul]
  have e2 : multiplier ν p χY F (hgL.toLp g) = ContinuousMap.toLp p ν ℂ GY := by
    simp only [multiplier_apply, GY, map_sum, map_smul]
  have e3 : (GX : X → ℂ) = GY ∘ π := by
    funext x
    simp only [GX, GY, Function.comp, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, hχ]
  have e4 : ‖ContinuousMap.toLp p μ ℂ GX‖ = ‖ContinuousMap.toLp p ν ℂ GY‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp μ GX),
      eLpNorm_congr_ae (ContinuousMap.coeFn_toLp ν GY), e3,
      eLpNorm_comp_measurePreserving GY.continuous.aestronglyMeasurable hπ]
  rw [e1, e4, ← e2]
  refine ((multiplier ν p χY F).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hnorm

/-! ### `ℤ^n ⊂ ℤ^(∞)` -/

/-- `ℤ^n` as a subgroup of `ℤ^(∞)`: completion by zeros ("by adding zeros"). -/
def emb (n : ℕ) : (Fin n → ℤ) ↪ (ℕ →₀ ℤ) where
  toFun y := Finsupp.onFinset (Finset.range n) (fun j => if h : j < n then y ⟨j, h⟩ else 0)
    fun j hj => by
      by_contra h
      rw [Finset.mem_range] at h
      exact hj (dite_eq_right h)
  inj' y z h := by
    funext i
    have h1 := DFunLike.congr_fun h (i : ℕ)
    simpa only [Finsupp.onFinset_apply, i.isLt, dite_true, Fin.eta] using h1

theorem emb_apply {n : ℕ} (y : Fin n → ℤ) (j : ℕ) :
    emb n y j = if h : j < n then y ⟨j, h⟩ else 0 := rfl

private lemma emb_apply_fin {n : ℕ} (y : Fin n → ℤ) (i : Fin n) : emb n y i = y i := by
  rw [emb_apply, dite_eq_left i.isLt]

/-- `y ∈ ℤ^(∞)` belongs to `ℤ^n` if and only if `y_j = 0` for `j ≥ n`. -/
theorem mem_range_emb {n : ℕ} (y : ℕ →₀ ℤ) : y ∈ Set.range (emb n) ↔ ∀ j, n ≤ j → y j = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ j hj
    rw [emb_apply, dite_eq_right (not_lt.mpr hj)]
  · intro h
    refine ⟨fun i => y i, Finsupp.ext fun j => ?_⟩
    rw [emb_apply]
    split_ifs with hj
    · rfl
    · exact (h j (not_lt.mp hj)).symm

/-- The projection `𝕋^∞ → 𝕋^n` onto the first `n` variables. -/
def projT (n : ℕ) (θ : ℕ → UnitAddCircle) : Fin n → UnitAddCircle := fun i => θ i

private lemma continuous_projT (n : ℕ) : Continuous (projT n) :=
  continuous_pi fun i => continuous_apply (i : ℕ)

theorem measurePreserving_projT (n : ℕ) : MeasurePreserving (projT n) haarInf (haarN n) := by
  refine ⟨(continuous_projT n).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (continuous_projT n).measurable (MeasurableSet.univ_pi hs)]
  have e : projT n ⁻¹' Set.univ.pi s =
      Set.pi (Finset.range n) fun j => if h : j < n then s ⟨j, h⟩ else Set.univ := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, projT, Finset.coe_range,
      Set.mem_Iio]
    constructor
    · intro h j hj
      rw [dite_eq_left hj]
      exact h ⟨j, hj⟩
    · intro h i
      have := h i i.isLt
      rwa [dite_eq_left i.isLt] at this
  rw [e, haarInf, Measure.infinitePi_pi _ fun j _ => by
    split_ifs
    · exact hs _
    · exact MeasurableSet.univ, Finset.prod_range]
  exact Finset.prod_congr rfl fun i _ => by rw [dite_eq_left i.isLt]

/-- The character `χ_y`, `y ∈ ℤ^n`, on `𝕋^∞` depends only on the first `n` variables. -/
theorem charInf_emb {n : ℕ} (y : Fin n → ℤ) (θ : ℕ → UnitAddCircle) :
    charInf (emb n y) θ = charN y (projT n θ) := by
  have hs : (emb n y).support ⊆ Finset.range n := fun j hj => by
    rw [Finsupp.mem_support_iff, emb_apply] at hj
    by_contra h
    rw [Finset.mem_range] at h
    exact hj (dite_eq_right h)
  rw [charInf_eq_prod _ hs, Finset.prod_range]
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, projT, emb_apply_fin]

/-- `T_F` on `L^p(𝕋^∞)` for a finite `F ⊂ ℤ^(∞)`: `T_F f = ∑_{y ∈ F} \hat f(y) χ_y`. -/
def TInf (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Finset (ℕ →₀ ℤ)) :
    Lp ℂ p haarInf →L[ℂ] Lp ℂ p haarInf := multiplier haarInf p charInf F

/-- **Transfer of the norm from `𝕋^n` to `𝕋^∞`**: for a finite `F ⊂ ℤ^n` the norm of `T_F` on
`L^p(𝕋^∞)` is `≤ ‖F‖_p`. (The paper states equality; only `≤` is used in the proof.) -/
theorem norm_TInf_emb_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (F : Finset (Fin n → ℤ)) :
    ‖TInf p (F.map (emb n))‖ ≤ ‖T p F‖ :=
  norm_multiplier_map_le (measurePreserving_projT n) (emb n) charInf_emb F

/-! ### Lexicographic segments -/

private lemma isNegInvariant_haarN (n : ℕ) : (haarN n).IsNegInvariant := by
  have hreg : (AddCircle.haarAddCircle : Measure UnitAddCircle).Regular := by
    unfold AddCircle.haarAddCircle
    infer_instance
  have hneg : (AddCircle.haarAddCircle : Measure UnitAddCircle).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  unfold haarN
  infer_instance

/-- **The multiplier `𝟏{x ≤_lex a}`** has norm `≤ ρ` on `L^p(𝕋^n)` (CONDITIONALLY:
`RieszBound p ρ`). As in the paper: from Lemma 2.3 by the reflection `θ ↦ -θ`. -/
theorem exists_lexLe {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ} (hR : RieszBound p ρ) {n : ℕ}
    (a : Fin n → ℤ) : ∃ Q : Lp ℂ p (haarN n) →L[ℂ] Lp ℂ p (haarN n),
      (∀ x, Q (ContinuousMap.toLp p (haarN n) ℂ (charN x)) =
        if toLex x ≤ toLex a then ContinuousMap.toLp p (haarN n) ℂ (charN x) else 0) ∧
      ‖Q‖ ≤ ρ := by
  have hinv := isNegInvariant_haarN n
  obtain ⟨Q, hQ, -, hQn⟩ := exists_lexProjLp hp hR (-a)
  -- reflection
  let R : Lp ℂ p (haarN n) →ₗᵢ[ℂ] Lp ℂ p (haarN n) :=
    Lp.compMeasurePreservingₗᵢ ℂ (fun θ => -θ) (Measure.measurePreserving_neg (haarN n))
  have hRχ : ∀ x, R (ContinuousMap.toLp p (haarN n) ℂ (charN x)) =
      ContinuousMap.toLp p (haarN n) ℂ (charN (-x)) := by
    intro x
    refine Lp.ext ?_
    have h1 : R (ContinuousMap.toLp p (haarN n) ℂ (charN x)) =ᵐ[haarN n]
        (ContinuousMap.toLp p (haarN n) ℂ (charN x)) ∘ fun θ => -θ :=
      Lp.coeFn_compMeasurePreserving _ (Measure.measurePreserving_neg (haarN n))
    have h2 := (Measure.measurePreserving_neg (haarN n)).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n) (charN x))
    filter_upwards [h1, h2, ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n) (charN (-x))]
      with θ h3 h4 h5
    rw [h3, h4, h5]
    exact charN_neg_arg x θ
  refine ⟨R.toContinuousLinearMap ∘L Q ∘L R.toContinuousLinearMap, fun x => ?_, ?_⟩
  · have hiff : toLex (-x) ≥ toLex (-a) ↔ toLex x ≤ toLex a := by
      rw [toLex_neg, toLex_neg, ge_iff_le, neg_le_neg_iff]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hRχ, hQ,
      hiff]
    split_ifs
    · rw [hRχ, neg_neg]
    · exact map_zero R
  · refine ContinuousLinearMap.opNorm_le_bound _ (RieszBound.nonneg hp hR) fun f => ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]
    refine (Q.le_of_opNorm_le hQn _).trans (le_of_eq ?_)
    rw [LinearIsometry.norm_map]

/-- **Partial sums inside a block, on `𝕋^n`**: for `G ⊂ G' ⊂ ℤ^n` and `a ∈ ℤ^n` the set
`G ∪ {x ∈ G' ∖ G : x ≤_lex a}` has symbol `𝟏_G + (𝟏_{G'} - 𝟏_G) 𝟏{x ≤_lex a}`, so its norm is
`≤ ‖G‖_p + (‖G'‖_p + ‖G‖_p) ρ`. -/
theorem norm_T_block_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ} (hR : RieszBound p ρ)
    {n : ℕ} [DecidableEq (Fin n → ℤ)] {G G' : Finset (Fin n → ℤ)} (hG : G ⊆ G') (a : Fin n → ℤ) :
    ‖T p (G ∪ (G' \ G).filter fun x => toLex x ≤ toLex a)‖ ≤
      ‖T p G‖ + (‖T p G'‖ + ‖T p G‖) * ρ := by
  obtain ⟨Q, hQ, hQn⟩ := exists_lexLe hp hR a
  have e : T p (G ∪ (G' \ G).filter fun x => toLex x ≤ toLex a) =
      T p G + (T p G' - T p G) ∘L Q := by
    refine eq_of_eq_on_charN hp fun y => ?_
    rw [T_char, add_apply, ContinuousLinearMap.comp_apply, hQ, T_char]
    by_cases h1 : y ∈ G
    · have h2 := hG h1
      by_cases h3 : toLex y ≤ toLex a
      · simp only [h3, ite_true, sub_apply, T_char, h1, h2, sub_self, add_zero,
          Finset.mem_union, true_or]
      · simp only [h3, ite_false, map_zero, add_zero, h1, ite_true, Finset.mem_union, true_or]
    · by_cases h3 : toLex y ≤ toLex a
      · by_cases h2 : y ∈ G' <;>
        simp [h3, sub_apply, T_char, h1, h2]
      · simp [h3, h1]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_sub_le _ _) hQn (norm_nonneg _) (by positivity))

/-! ### Density of trigonometric polynomials in `L^p(𝕋^∞)` -/

private lemma charInf_add (y z : ℕ →₀ ℤ) : charInf (y + z) = charInf y * charInf z := by
  classical
  ext θ
  rw [mul_apply, charInf_eq_prod (y + z) Finsupp.support_add,
    charInf_eq_prod y Finset.subset_union_left, charInf_eq_prod z Finset.subset_union_right,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [add_apply, AddCircle.fourier_add]

private lemma charInf_neg (y : ℕ →₀ ℤ) (θ : ℕ → UnitAddCircle) :
    charInf (-y) θ = conj (charInf y θ) := by
  rw [charInf_eq_prod (-y) (Finsupp.support_neg y).le]
  simp only [charInf, ContinuousMap.coe_mk, map_prod, neg_apply, AddCircle.fourier_neg]

private lemma charInf_zero : charInf 0 = 1 := by
  ext θ
  simp [charInf]

/-- Trigonometric polynomials are uniformly dense in `C(𝕋^∞)` (Stone–Weierstrass). -/
theorem span_charInf_dense : (Submodule.span ℂ (Set.range charInf)).topologicalClosure = ⊤ := by
  let A : StarSubalgebra ℂ C(ℕ → UnitAddCircle, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (Set.range charInf)
      star_mem' := by
        change Algebra.adjoin ℂ (Set.range charInf) ≤ star (Algebra.adjoin ℂ (Set.range charInf))
        refine Algebra.adjoin_le ?_
        rintro _ ⟨y, rfl⟩
        refine Algebra.subset_adjoin ⟨-y, ?_⟩
        ext θ
        exact charInf_neg y θ }
  have hA : A.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range charInf) := by
    change Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range charInf)) = _
    refine Algebra.adjoin_eq_span_of_subset (R := ℂ) (A := C(ℕ → UnitAddCircle, ℂ)) ?_
    refine Set.Subset.trans (fun x hx => ?_) Submodule.subset_span
    refine Submonoid.closure_induction (fun _ h => h) ⟨0, charInf_zero⟩ ?_ hx
    rintro _ _ _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨y + z, charInf_add y z⟩
  have hsep : A.SeparatesPoints := by
    intro θ η hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    refine ⟨_, ⟨charInf (Finsupp.single j 1),
      Algebra.subset_adjoin ⟨Finsupp.single j 1, rfl⟩, rfl⟩, ?_⟩
    have h : ∀ ξ : ℕ → UnitAddCircle,
        charInf (Finsupp.single j 1) ξ = AddCircle.toCircle (ξ j) := by
      intro ξ
      rw [charInf_eq_prod _ Finsupp.support_single_subset, Finset.prod_singleton,
        Finsupp.single_eq_same, AddCircle.fourier_one]
    simp only [h, ne_eq]
    exact fun h' => hj (AddCircle.injective_toCircle one_ne_zero (Circle.ext h'))
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  rw [← hA]
  exact congrArg (fun B : StarSubalgebra ℂ C(ℕ → UnitAddCircle, ℂ) =>
    Subalgebra.toSubmodule B.toSubalgebra) h

/-- **Trigonometric polynomials are dense in `L^p(𝕋^∞)`**, `1 ≤ p < ∞`. -/
theorem span_charInfLp_dense {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (Submodule.span ℂ (Set.range (charInfLp p))).topologicalClosure = ⊤ := by
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def, charInfLp] using!
    (ContinuousMap.toLp_denseRange ℂ haarInf ℂ hp).topologicalClosure_map_submodule
      span_charInf_dense

/-! ### A basis criterion -/

/-- `S_j = T_{G_j}`, where `G_j` consists of the first `j` elements of the enumeration `e`. -/
def partialSum (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ℕ ≃ (ℕ →₀ ℤ)) (j : ℕ) :
    Lp ℂ p haarInf →L[ℂ] Lp ℂ p haarInf := TInf p ((Finset.range j).map e.toEmbedding)

/-- `S_j f = ∑_{l < j} \hat f(e_l) χ_{e_l}`. -/
theorem partialSum_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ℕ ≃ (ℕ →₀ ℤ)) (j : ℕ)
    (f : Lp ℂ p haarInf) : partialSum p e j f =
      ∑ l ∈ Finset.range j, coeff haarInf p (charInf (e l)) f • charInfLp p (e l) := by
  rw [partialSum, TInf, multiplier_apply, Finset.sum_map]
  rfl

private lemma partialSum_char (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ℕ ≃ (ℕ →₀ ℤ)) (y : ℕ →₀ ℤ) {j : ℕ}
    (hj : e.symm y < j) : partialSum p e j (charInfLp p y) = charInfLp p y := by
  rw [partialSum_apply]
  simp only [charInfLp, coeff_toLp, integral_charInf_mul_conj, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro l _ hl
    exact ite_eq_right fun h => hl (by rw [h, e.symm_apply_apply])
  · exact fun h => absurd (Finset.mem_range.mpr hj) h

/-- **Basis criterion**: if the partial sum operators in the enumeration `e` are uniformly bounded
on `L^p(𝕋^∞)`, `p < ∞`, then the characters in this order form a Schauder basis. -/
theorem isSchauderBasis_of_partialSum_bounded {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (e : ℕ ≃ (ℕ →₀ ℤ)) {B : ℝ} (hB : ∀ j, ‖partialSum p e j‖ ≤ B) :
    IsSchauderBasis fun l => charInfLp p (e l) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  -- convergence on polynomials
  have hpoly : ∀ g ∈ Submodule.span ℂ (Set.range (charInfLp p)),
      Tendsto (fun j => partialSum p e j g) atTop (𝓝 g) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (e.symm y)] with j hj
      exact (partialSum_char p e y hj).symm
    | zero => simp only [map_zero]; exact tendsto_const_nhds
    | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
    | smul c x _ hx => simp only [map_smul]; exact hx.const_smul c
  -- density and the uniform bound
  have hall : ∀ f : Lp ℂ p haarInf, Tendsto (fun j => partialSum p e j f) atTop (𝓝 f) := by
    intro f
    have hf : f ∈ closure (Submodule.span ℂ (Set.range (charInfLp p)) : Set (Lp ℂ p haarInf)) := by
      have h : f ∈ (Submodule.span ℂ (Set.range (charInfLp p))).topologicalClosure := by
        rw [span_charInfLp_dense hp]
        exact Submodule.mem_top
      exact h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / (2 * (B + 1))) (by positivity)
    obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.mp (hpoly g hg) (ε / 2) (by positivity)
    refine ⟨j₀, fun j hj => ?_⟩
    have h1 := hj₀ j hj
    rw [dist_eq_norm] at h1 hfg ⊢
    have h2 : ‖partialSum p e j (f - g)‖ ≤ B * ‖f - g‖ :=
      (partialSum p e j).le_of_opNorm_le (hB j) _
    have h3 : partialSum p e j f - f = partialSum p e j (f - g) + (partialSum p e j g - g) -
        (f - g) := by
      rw [map_sub]
      abel
    have h4 : (B + 1) * ‖f - g‖ < ε / 2 := by
      have h5 := mul_lt_mul_of_pos_left hfg (show 0 < B + 1 by linarith)
      refine h5.trans_le (le_of_eq ?_)
      field_simp
    rw [h3]
    calc ‖partialSum p e j (f - g) + (partialSum p e j g - g) - (f - g)‖
        ≤ ‖partialSum p e j (f - g)‖ + ‖partialSum p e j g - g‖ + ‖f - g‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε := by nlinarith
  intro f
  refine ⟨fun l => coeff haarInf p (charInf (e l)) f, ?_, fun a ha => ?_⟩
  · have h := hall f
    simp only [partialSum_apply] at h
    exact h
  · funext l
    exact coeff_of_tendsto p e f a ha l

end InfiniteTorus

/-! ## Theorem 1.1 (`thm:basis`): enumeration and proof

CONDITIONALLY: from Theorem 1.2 and M. Riesz's theorem (`basis_of_sets`), and hence altogether from
two theorems from the literature, M. Riesz and Burkholder (`theorem_1_1`). The sets `F_k` and the
enumeration do not depend on `p`. -/

section ProofOfTheoremBasis

/-! ### Block enumeration -/

/-- **Enumeration block by block** (pure combinatorics). Let `∅ = F_0 ⊂ F_1 ⊂ …` be finite sets
whose union is the whole infinite type `α`, and `ord : α → β` an injective map into a linearly
ordered set. There is a bijection `e : ℕ ≃ α` which lists successively the blocks `F_{k+1} ∖ F_k`,
each increasingly with respect to `ord`: if `a = e l` lies in the block `F_{k+1} ∖ F_k`,
then `{e 0, …, e l} = F_k ∪ {x ∈ F_{k+1} ∖ F_k : ord x ≤ ord a}`. -/
theorem exists_block_enumeration {α β : Type*} [Infinite α] [DecidableEq α] [LinearOrder β]
    (ord : α → β) (hord : Function.Injective ord) (F : ℕ → Finset α) (h0 : F 0 = ∅)
    (hmono : ∀ k, F k ⊆ F (k + 1)) (hcov : ∀ x, ∃ k, x ∈ F k) :
    ∃ e : ℕ ≃ α, ∀ l, ∃ k, e l ∈ F (k + 1) \ F k ∧
      (Finset.range (l + 1)).map e.toEmbedding =
        F k ∪ (F (k + 1) \ F k).filter fun x => ord x ≤ ord (e l) := by
  classical
  have hmono' : ∀ {j k}, j ≤ k → F j ⊆ F k := by
    intro j k h
    induction k, h using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ k _ ih => exact ih.trans (hmono k)
  -- `κ x`: the smallest `k` with `x ∈ F_k`
  let κ : α → ℕ := fun x => Nat.find (hcov x)
  have hκ : ∀ x, x ∈ F (κ x) := fun x => Nat.find_spec (hcov x)
  have hκle : ∀ x k, x ∈ F k ↔ κ x ≤ k := fun x k =>
    ⟨fun h => Nat.find_min' (hcov x) h, fun h => hmono' h (hκ x)⟩
  have hκpos : ∀ x, 1 ≤ κ x := by
    intro x
    by_contra h
    have h1 : x ∈ F 0 := (hκle x 0).mpr (by omega)
    rw [h0] at h1
    exact absurd h1 (Finset.notMem_empty x)
  -- the order: first the number of the block, then `ord`
  let lt : α → α → Prop := fun x y => κ x < κ y ∨ (κ x = κ y ∧ ord x < ord y)
  have htri : ∀ x y, lt x y ∨ x = y ∨ lt y x := by
    intro x y
    rcases lt_trichotomy (κ x) (κ y) with h | h | h
    · exact .inl (.inl h)
    · rcases lt_trichotomy (ord x) (ord y) with h' | h' | h'
      · exact .inl (.inr ⟨h, h'⟩)
      · exact .inr (.inl (hord h'))
      · exact .inr (.inr (.inr ⟨h.symm, h'⟩))
    · exact .inr (.inr (.inl h))
  have htrans : ∀ x y z, lt x y → lt y z → lt x z := by
    rintro x y z (h1 | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩)
    · exact .inl (h1.trans h2)
    · exact .inl (h2 ▸ h1)
    · exact .inl (h1 ▸ h2)
    · exact .inr ⟨h1.trans h2, h1'.trans h2'⟩
  have hirr : ∀ x, ¬ lt x x := by
    rintro x (h | ⟨-, h⟩)
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
  -- the set of predecessors is finite; the number of an element is the number of its predecessors
  let P : α → Finset α := fun y => (F (κ y)).filter fun x => lt x y
  have hP : ∀ x y, x ∈ P y ↔ lt x y := by
    intro x y
    simp only [P, Finset.mem_filter, and_iff_right_iff_imp]
    rintro (h | ⟨h, -⟩)
    · exact (hκle x _).mpr h.le
    · exact (hκle x _).mpr h.le
  let idx : α → ℕ := fun y => (P y).card
  have hidx : ∀ x y, lt x y → idx x < idx y := by
    intro x y h
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).mpr
      ⟨x, (hP x y).mpr h, fun h' => hirr x ((hP x x).mp h')⟩)
    exact (hP z y).mpr (htrans z x y ((hP z x).mp hz) h)
  have hidx' : ∀ x y, idx x < idx y ↔ lt x y := by
    refine fun x y => ⟨fun h => ?_, hidx x y⟩
    rcases htri x y with h' | h' | h'
    · exact h'
    · rw [h'] at h
      exact absurd h (lt_irrefl _)
    · exact absurd (hidx y x h') (not_lt_of_gt h)
  have hinj : Function.Injective idx := by
    intro x y h
    rcases htri x y with h' | h' | h'
    · exact absurd (hidx x y h') (by omega)
    · exact h'
    · exact absurd (hidx y x h') (by omega)
  have hsurj : Function.Surjective idx := by
    intro m
    -- there is an element with number `≥ m`, and then all smaller numbers are taken
    obtain ⟨y, hy⟩ : ∃ y, m ≤ idx y := by
      by_contra h
      push Not at h
      exact not_injective_infinite_finite (fun x : α => (⟨idx x, h x⟩ : Fin m))
        fun x x' hx => hinj (Fin.mk.inj_iff.mp hx)
    rcases hy.eq_or_lt with hy | hy
    · exact ⟨y, hy.symm⟩
    · have himg : (P y).image idx = Finset.range (idx y) := by
        refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_range.mpr (hidx x y ((hP x y).mp hx))
        · rw [Finset.card_range, Finset.card_image_of_injective _ hinj]
      have h1 : m ∈ (P y).image idx := by
        rw [himg]
        exact Finset.mem_range.mpr hy
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h1
      exact ⟨x, hx⟩
  let E : α ≃ ℕ := Equiv.ofBijective idx ⟨hinj, hsurj⟩
  refine ⟨E.symm, fun l => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = E.symm l := ⟨_, rfl⟩
  have hal : idx a = l := by
    rw [ha]
    exact E.apply_symm_apply l
  have hκa := hκpos a
  obtain ⟨k, hk⟩ : ∃ k, κ a = k + 1 := ⟨κ a - 1, by omega⟩
  have hblock : ∀ x, x ∈ F (k + 1) \ F k ↔ κ x = k + 1 := by
    intro x
    rw [Finset.mem_sdiff, hκle, hκle]
    omega
  rw [← ha]
  refine ⟨k, (hblock a).mpr hk, ?_⟩
  ext x
  have h1 : x ∈ (Finset.range (l + 1)).map E.symm.toEmbedding ↔ idx x ≤ idx a := by
    rw [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_range, hal]
    exact Nat.lt_succ_iff
  have h2 : idx x ≤ idx a ↔ κ x ≤ k ∨ (κ x = k + 1 ∧ ord x ≤ ord a) := by
    rw [← not_lt, hidx']
    simp only [lt, hk]
    constructor
    · intro h
      push Not at h
      obtain ⟨h3, h4⟩ := h
      rcases Nat.lt_or_ge k (κ x) with h5 | h5
      · have h6 : κ x = k + 1 := by omega
        exact .inr ⟨h6, h4 h6.symm⟩
      · exact .inl h5
    · rintro (h | ⟨h, h'⟩)
      · push Not
        exact ⟨by omega, fun h3 => by omega⟩
      · push Not
        exact ⟨by omega, fun _ => h'⟩
  rw [h1, h2, Finset.mem_union, Finset.mem_filter, hblock, hκle]

/-! ### The sets `F_k` -/

/-- `ℤ^n ⊂ ℤ^{n+1}` by appending a zero. -/
private def pad (n : ℕ) : (Fin n → ℤ) ↪ (Fin (n + 1) → ℤ) where
  toFun y := fun i => if h : (i : ℕ) < n then y ⟨i, h⟩ else 0
  inj' y z h := by
    funext i
    have h1 := congrFun h i.castSucc
    simpa only [Fin.val_castSucc, i.isLt, dite_true, Fin.eta] using h1

private lemma emb_pad {n : ℕ} (y : Fin n → ℤ) : emb (n + 1) (pad n y) = emb n y := by
  ext j
  rw [emb_apply, emb_apply]
  by_cases h : j < n
  · rw [dite_eq_left h, dite_eq_left (h.trans (Nat.lt_succ_self n))]
    exact dite_eq_left h
  · rw [dite_eq_right h]
    split_ifs with h'
    · exact dite_eq_right h
    · rfl

/-- On `ℤ^n` the lexicographic order of `ℤ^(∞)` coincides with the lexicographic order of
`ℤ^n`. -/
theorem toLex_emb_le_iff {n : ℕ} (x a : Fin n → ℤ) :
    toLex (emb n x) ≤ toLex (emb n a) ↔ toLex x ≤ toLex a := by
  have hlt : ∀ x a : Fin n → ℤ, toLex x < toLex a → toLex (emb n x) < toLex (emb n a) := by
    rintro x a ⟨i, h1, h2⟩
    refine Finsupp.Lex.lt_iff.mpr ⟨i, fun j hj => ?_, ?_⟩
    · have hjn : j < n := hj.trans i.isLt
      have h3 : x ⟨j, hjn⟩ = a ⟨j, hjn⟩ := h1 ⟨j, hjn⟩ (Fin.lt_def.mpr hj)
      change emb n x j = emb n a j
      rw [emb_apply, emb_apply, dite_eq_left hjn, dite_eq_left hjn, h3]
    · change emb n x i < emb n a i
      rw [emb_apply_fin, emb_apply_fin]
      exact h2
  constructor
  · intro h
    by_contra h'
    exact absurd h (not_le_of_gt (hlt a x (not_le.mp h')))
  · intro h
    rcases h.eq_or_lt with h | h
    · rw [toLex.injective h]
    · exact (hlt x a h).le

/-- **The sets `F_k`** from the proof of Theorem 1.1: `F_0 = ∅`, `F_k ⊂ ℤ^k`, `F_{k+1} ⊃ F_k`,
`F_{k+1} ⊃ [-k-1, k+1]^{k+1} ∩ ℤ^{k+1}` and `‖F_{k+1}‖_p ≤ C_p` for all `1 < p < ∞`. The set
`F_k` is given here as `G k ⊂ ℤ^k`. The choice is made without reference to `p`. -/
theorem exists_sets (h : Theorem_1_2) : ∃ (C : ℝ≥0∞ → ℝ) (G : ∀ k : ℕ, Finset (Fin k → ℤ)),
    G 0 = ∅ ∧ (∀ k, (G k).map (emb k) ⊆ (G (k + 1)).map (emb (k + 1))) ∧
    (∀ k, ∀ y : Fin (k + 1) → ℤ, (∀ i, |y i| ≤ ((k + 1 : ℕ) : ℤ)) → y ∈ G (k + 1)) ∧
    ∀ k, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ → ‖T p (G (k + 1))‖ ≤ C p := by
  classical
  obtain ⟨C, hC⟩ := h
  choose A hAbox hAnorm using hC
  -- `N` so large that `F_k ⊂ [-N, N]^{k+1}`
  let N : ∀ k, Finset (Fin k → ℤ) → ℕ := fun k S => max (k + 1) (S.sup absMax)
  have hN : ∀ k S, 1 ≤ N k S := fun k S => (Nat.le_add_left 1 k).trans (le_max_left _ _)
  let G : ∀ k, Finset (Fin k → ℤ) := fun k =>
    Nat.rec (motive := fun k => Finset (Fin k → ℤ)) ∅
      (fun k S => A (k + 1) (N k S) (Nat.le_add_left 1 k) (hN k S)) k
  have hG : ∀ k, G (k + 1) =
      A (k + 1) (N k (G k)) (Nat.le_add_left 1 k) (hN k (G k)) := fun _ => rfl
  refine ⟨C, G, rfl, fun k => ?_, fun k y hy => ?_, fun k p _ hp1 hp => ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    refine Finset.mem_map.mpr ⟨pad k y, ?_, emb_pad y⟩
    rw [hG]
    refine hAbox _ _ _ _ _ fun i => ?_
    change |if h : (i : ℕ) < k then y ⟨i, h⟩ else 0| ≤ _
    split_ifs with h
    · have h1 : (y ⟨i, h⟩).natAbs ≤ absMax y :=
        Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ _)
      have h2 : absMax y ≤ (G k).sup absMax := Finset.le_sup (f := absMax) hy
      have h3 : (G k).sup absMax ≤ N k (G k) := le_max_right _ _
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans (h2.trans h3)
    · rw [abs_zero]
      exact Int.natCast_nonneg _
  · rw [hG]
    refine hAbox _ _ _ _ _ fun i => (hy i).trans ?_
    exact_mod_cast le_max_left _ _
  · rw [hG]
    exact hAnorm _ _ _ _ p hp1 hp

/-! ### Partial sums -/

/-- **Estimate of the partial sums**: on `L^p(𝕋^∞)` we have `‖S_j‖ ≤ C_p + 2 C_p ρ_p` for every
`j`, if the initial segments of the enumeration `e` have the form
`F_k ∪ {x ∈ F_{k+1} ∖ F_k : x ≤_lex a}`, `F_k = G k ⊂ ℤ^k`, and `‖F_k‖_p ≤ C_p`. -/
theorem norm_partialSum_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ C : ℝ}
    (hR : RieszBound p ρ) [DecidableEq (ℕ →₀ ℤ)] {G : ∀ k : ℕ, Finset (Fin k → ℤ)} (h0 : G 0 = ∅)
    (hmono : ∀ k, (G k).map (emb k) ⊆ (G (k + 1)).map (emb (k + 1)))
    (hC : ∀ k, ‖T p (G (k + 1))‖ ≤ C) {e : ℕ ≃ (ℕ →₀ ℤ)}
    (he : ∀ l, ∃ k, e l ∈ (G (k + 1)).map (emb (k + 1)) \ (G k).map (emb k) ∧
      (Finset.range (l + 1)).map e.toEmbedding = (G k).map (emb k) ∪
        ((G (k + 1)).map (emb (k + 1)) \ (G k).map (emb k)).filter
          fun x => toLex x ≤ toLex (e l)) (j : ℕ) :
    ‖partialSum p e j‖ ≤ C + 2 * C * ρ := by
  classical
  have hρ : 0 ≤ ρ := RieszBound.nonneg hp hR
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  cases j with
  | zero =>
    have h1 : partialSum p e 0 = 0 := by
      simp [partialSum, TInf, multiplier]
    rw [h1, norm_zero]
    positivity
  | succ l =>
    obtain ⟨k, hmem, hseg⟩ := he l
    obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hmem).1
    -- everything happens in `ℤ^{k+1}`; `H` is `F_k` viewed in `ℤ^{k+1}`
    obtain ⟨H, hH⟩ : ∃ H, H = (G k).map (pad k) := ⟨_, rfl⟩
    have hHmap : H.map (emb (k + 1)) = (G k).map (emb k) := by
      rw [hH, Finset.map_map]
      exact congrArg (fun f => (G k).map f) (Function.Embedding.ext fun y => emb_pad y)
    have hHsub : H ⊆ G (k + 1) := by
      rw [← Finset.map_subset_map (f := emb (k + 1)), hHmap]
      exact hmono k
    have hHnorm : ‖T p H‖ ≤ C := by
      have hproj : MeasurePreserving (fun (θ : Fin (k + 1) → UnitAddCircle) (i : Fin k) =>
          θ i.castSucc) (haarN (k + 1)) (haarN k) := by
        refine ⟨by fun_prop, ?_⟩
        have h1 := (measurePreserving_projT (k + 1)).map_eq
        rw [← h1, Measure.map_map (by fun_prop) (measurePreserving_projT (k + 1)).measurable]
        exact (measurePreserving_projT k).map_eq
      have h1 : ‖T p H‖ ≤ ‖T p (G k)‖ := by
        rw [hH]
        refine norm_multiplier_map_le hproj (pad k) (fun y θ => ?_) (G k)
        simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
        rw [Fin.prod_univ_castSucc]
        have h2 : pad k y (Fin.last k) = 0 := dite_eq_right (by simp)
        have h3 : ∀ i : Fin k, pad k y i.castSucc = y i := fun i => dite_eq_left i.isLt
        simp only [h2, h3, AddCircle.fourier_zero, mul_one]
      refine h1.trans ?_
      cases k with
      | zero =>
        have h2 : T p (G 0) = 0 := by
          rw [h0]
          simp [T, multiplier]
        rw [h2, norm_zero]
        exact hC0
      | succ k => exact hC k
    have hset : (Finset.range (l + 1)).map e.toEmbedding =
        (H ∪ (G (k + 1) \ H).filter fun x => toLex x ≤ toLex a).map (emb (k + 1)) := by
      rw [hseg, Finset.map_union, hHmap, ← hHmap, ← Finset.map_sdiff, Finset.filter_map, ← hae]
      congr 2
      refine Finset.filter_congr fun x _ => ?_
      exact toLex_emb_le_iff x a
    rw [partialSum, hset]
    refine (norm_TInf_emb_le p _).trans ((norm_T_block_le hp hR hHsub a).trans ?_)
    have h1 : (‖T p (G (k + 1))‖ + ‖T p H‖) * ρ ≤ (C + C) * ρ :=
      mul_le_mul_of_nonneg_right (add_le_add (hC k) hHnorm) hρ
    linarith

/-! ### Proof of Theorem 1.1 -/

/-- **Theorem 1.1 from Theorem 1.2** ("Theorem 1.1 is deduced from the following
dimension-free statement"), CONDITIONALLY on M. Riesz's theorem, used for the lexicographic
segments. The sets `F_k` and the enumeration `e` are chosen before `p`. -/
theorem basis_of_sets (hR : RieszTheorem) (h : Theorem_1_2) : Theorem_1_1 := by
  classical
  obtain ⟨C, G, h0, hmono, hbox, hC⟩ := exists_sets h
  -- `⋃_k F_k = ℤ^(∞)`
  have hcov : ∀ x : ℕ →₀ ℤ, ∃ k, x ∈ (G k).map (emb k) := by
    intro x
    obtain ⟨k, hk1, hk2⟩ : ∃ k, (∀ j ∈ x.support, j < k + 1) ∧ ∀ j, (x j).natAbs ≤ k + 1 := by
      refine ⟨x.support.sup id + x.support.sup fun j => (x j).natAbs, fun j hj => ?_, fun j => ?_⟩
      · have h1 : j ≤ x.support.sup id := Finset.le_sup (f := id) hj
        omega
      · by_cases hj : j ∈ x.support
        · have h1 : (x j).natAbs ≤ x.support.sup fun j => (x j).natAbs :=
            Finset.le_sup (f := fun j => (x j).natAbs) hj
          omega
        · rw [Finsupp.notMem_support_iff.mp hj]
          simp
    obtain ⟨y, hy⟩ := (mem_range_emb (n := k + 1) x).mpr fun j hj => by
      by_contra h1
      exact absurd (hk1 j (Finsupp.mem_support_iff.mpr h1)) (not_lt.mpr hj)
    refine ⟨k + 1, Finset.mem_map.mpr ⟨y, hbox k y fun i => ?_, hy⟩⟩
    have h1 := hk2 i
    rw [← hy, emb_apply_fin] at h1
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  obtain ⟨e, he⟩ := exists_block_enumeration (fun x : ℕ →₀ ℤ => toLex x) toLex.injective
    (fun k => (G k).map (emb k)) (by simp only [h0, Finset.map_empty]) hmono hcov
  refine ⟨e, fun p _ hp1 hp => ?_⟩
  obtain ⟨ρ, hρ⟩ := hR p hp1 hp
  exact isSchauderBasis_of_partialSum_bounded hp.ne e
    (norm_partialSum_le hp.ne hρ h0 hmono (fun k => hC k p hp1 hp) he)

/-- **Theorem 1.1** (`thm:basis`), CONDITIONALLY on three theorems from the literature:
`RieszTheorem`, `BurkholderTheorem`, `KhintchineTheorem`. There is an enumeration of all characters
of `𝕋^∞` which is a Schauder basis of `L^p(𝕋^∞)` for every `1 < p < ∞`. -/
theorem theorem_1_1_of_khintchine (hR : RieszTheorem) (hB : BurkholderTheorem)
    (hK : KhintchineTheorem) : Theorem_1_1 :=
  basis_of_sets hR (theorem_1_2_of_khintchine hR hB hK)

/-- **Theorem 1.1** (`thm:basis`), CONDITIONALLY on TWO theorems from the literature:
`RieszTheorem` and `BurkholderTheorem`. There is an enumeration of all characters of `𝕋^∞` which is
a Schauder basis of `L^p(𝕋^∞)` for every `1 < p < ∞`. The Kahane–Khintchine inequality is proved
(`khintchineTheorem`). -/
theorem theorem_1_1 (hR : RieszTheorem) (hB : BurkholderTheorem) : Theorem_1_1 :=
  basis_of_sets hR (theorem_1_2 hR hB)

end ProofOfTheoremBasis

end TorusBasis

#print axioms TorusBasis.coeff_apply
#print axioms TorusBasis.charN_apply
#print axioms TorusBasis.haarInf_map_add
#print axioms TorusBasis.charInf_apply
#print axioms TorusBasis.integral_charN_mul_conj
#print axioms TorusBasis.integral_charInf_mul_conj
#print axioms TorusBasis.charInf_injective
#print axioms TorusBasis.multiplier_apply
#print axioms TorusBasis.T_char
#print axioms TorusBasis.norm_T_le_iff
#print axioms TorusBasis.isSchauderBasis_of_mathlib
#print axioms TorusBasis.coeff_of_tendsto
#print axioms TorusBasis.isSchauderBasis_iff_mathlib
#print axioms TorusBasis.Theorem_1_1
#print axioms TorusBasis.Theorem_1_2
#print axioms TorusBasis.sign_sum_mul_lexVec
#print axioms TorusBasis.toLex_pos_iff
#print axioms TorusBasis.toLex_nonneg_iff_sum_mul_lexVec_nonneg
#print axioms TorusBasis.Construction.mem_A_iff_mem_H
#print axioms TorusBasis.Construction.M_lt_M
#print axioms TorusBasis.Construction.precedes_iff_lex
#print axioms TorusBasis.Construction.c_one
#print axioms TorusBasis.Construction.N_le_M
#print axioms TorusBasis.Construction.mem_A_of_abs_le
#print axioms TorusBasis.Construction.absMax_le_of_mem_A
#print axioms TorusBasis.Construction.ofOne
#print axioms TorusBasis.Construction.exists_construction
#print axioms TorusBasis.Construction.finite_A
#print axioms TorusBasis.Construction.exists_construction_spec
#print axioms TorusBasis.lexProj_charN
#print axioms TorusBasis.lexProj_eq_mul_lexProj_zero
#print axioms TorusBasis.norm_lexProj_le
#print axioms TorusBasis.exists_lexProjLp
#print axioms TorusBasis.eq_of_eq_on_charN
#print axioms TorusBasis.Construction.two_mul_R_le
#print axioms TorusBasis.Construction.symD_mem_Icc
#print axioms TorusBasis.Construction.symDt_eq
#print axioms TorusBasis.Construction.symDt_mem_Icc
#print axioms TorusBasis.Construction.symU_eq_zero_and_symD_eq_zero
#print axioms TorusBasis.Construction.one_sub_symU_le
#print axioms TorusBasis.Construction.symE_eq
#print axioms TorusBasis.Construction.symE_finite_and_sum_le_one
#print axioms TorusBasis.Construction.mult_ind_A_eq
#print axioms TorusBasis.Construction.T_A_eq
#print axioms TorusBasis.Construction.norm_remainder_le
#print axioms TorusBasis.mult_charN
#print axioms TorusBasis.norm_multLp_le
#print axioms TorusBasis.marcinkiewicz_zygmund
#print axioms TorusBasis.memLp_sqrt_sum_sq
#print axioms TorusBasis.marcinkiewicz_zygmund_toReal
#print axioms TorusBasis.map_sum_gaussian
#print axioms TorusBasis.marcinkiewicz_zygmund_general
#print axioms TorusBasis.kahane_khintchine
#print axioms TorusBasis.exists_khintchineBound
#print axioms TorusBasis.square_function
#print axioms TorusBasis.square_function_finite
#print axioms TorusBasis.sum_mdiff
#print axioms TorusBasis.memLp_square_function
#print axioms TorusBasis.rieszBound_two
#print axioms TorusBasis.burkholderBound_two
#print axioms TorusBasis.khintchineBound_two
#print axioms TorusBasis.Proposition_5_1
#print axioms TorusBasis.mult_mult
#print axioms TorusBasis.mult_congr
#print axioms TorusBasis.fhat_mult
#print axioms TorusBasis.lexProj_eq_mult
#print axioms TorusBasis.mult_eq_charN_mul
#print axioms TorusBasis.existsUnique_firstAt
#print axioms TorusBasis.Construction.norm_recenter
#print axioms TorusBasis.Construction.norm_mult_H_eq
#print axioms TorusBasis.Construction.Hc_eq
#print axioms TorusBasis.condExp_trigPoly
#print axioms TorusBasis.mult_ind_zero
#print axioms TorusBasis.tailSym_sub
#print axioms TorusBasis.sum_d_eq
#print axioms TorusBasis.stronglyMeasurable_tailProc
#print axioms TorusBasis.condExp_tailProc
#print axioms TorusBasis.memLp_tailProc
#print axioms TorusBasis.tailProc_last
#print axioms TorusBasis.sum_mdiff_tailProc
#print axioms TorusBasis.mdiff_tailProc_zero
#print axioms TorusBasis.mdiff_tailProc
#print axioms TorusBasis.Construction.d_mult_Hc
#print axioms TorusBasis.Construction.dInf_mult_Hc
#print axioms TorusBasis.wall_iff
#print axioms TorusBasis.ge_wStar
#print axioms TorusBasis.exists_spec_bound
#print axioms TorusBasis.dInf_eq_lexProj
#print axioms TorusBasis.Construction.exists_wall_decomposition
#print axioms TorusBasis.proposition_5_1
#print axioms TorusBasis.eLpNorm_lexProj_family_le
#print axioms TorusBasis.proposition_5_1_two
#print axioms TorusBasis.fejerN_nonneg
#print axioms TorusBasis.fejerN_neg
#print axioms TorusBasis.integral_fejerN
#print axioms TorusBasis.integral_fejerN_mul_conj
#print axioms TorusBasis.Construction.mult_phi_eq_conv
#print axioms TorusBasis.Construction.square_function_D_le
#print axioms TorusBasis.Construction.norm_sum_D_le
#print axioms TorusBasis.Construction.memLp_scales
#print axioms TorusBasis.Construction.scales_two
#print axioms TorusBasis.Construction.norm_sum_Dt_le
#print axioms TorusBasis.Construction.norm_T_A_le
#print axioms TorusBasis.Construction.norm_T_A_two
#print axioms TorusBasis.khintchineTheorem
#print axioms TorusBasis.theorem_1_2_of_khintchine
#print axioms TorusBasis.theorem_1_2
#print axioms TorusBasis.norm_multiplier_map_le
#print axioms TorusBasis.mem_range_emb
#print axioms TorusBasis.measurePreserving_projT
#print axioms TorusBasis.charInf_emb
#print axioms TorusBasis.norm_TInf_emb_le
#print axioms TorusBasis.exists_lexLe
#print axioms TorusBasis.norm_T_block_le
#print axioms TorusBasis.span_charInf_dense
#print axioms TorusBasis.span_charInfLp_dense
#print axioms TorusBasis.partialSum_apply
#print axioms TorusBasis.isSchauderBasis_of_partialSum_bounded
#print axioms TorusBasis.exists_block_enumeration
#print axioms TorusBasis.toLex_emb_le_iff
#print axioms TorusBasis.exists_sets
#print axioms TorusBasis.norm_partialSum_le
#print axioms TorusBasis.basis_of_sets
#print axioms TorusBasis.theorem_1_1_of_khintchine
#print axioms TorusBasis.theorem_1_1
