import CharacterBasis.Basic

/-!
# The Marcinkiewicz–Zygmund inequality

Lemma 2.1 of the paper: the `ℓ²`-valued extension of a bounded operator on `L^p`, with the same
norm.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-! ## Lemma 2.1 (`lem:MZ`): the Marcinkiewicz–Zygmund inequality

The proof is as in the paper, via independent standard complex Gaussian variables `γ_a`: the
distribution of `∑_a γ_a z_a` is the same as that of `(∑_a |z_a|²)^{1/2} γ_1`. The lemma is
UNCONDITIONAL. -/

section MarcinkiewiczZygmund

/-- `∑_a γ_a z_a` has the same distribution as `(∑_a |z_a|²)^{1/2} γ_1`, where the `γ_a` are
independent standard complex Gaussian variables (here: the coordinates on a product of copies of
`ℂ` with the measure `stdGaussian ℂ`). Proof: both sides have the same characteristic
function. -/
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
complex `L^p(μ)`, `μ` σ-finite, `1 ≤ p < ∞`. Then for every finite family `(f_a)_{a ∈ S}` in
`L^p(μ)`
`‖(∑_a |W f_a|²)^{1/2}‖_p ≤ ‖W‖ ‖(∑_a |f_a|²)^{1/2}‖_p`.
The norms are written as `eLpNorm` in `[0, ∞]`; both are finite, see `memLp_sqrt_sum_sq`. -/
theorem marcinkiewicz_zygmund {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (W : Lp ℂ p μ →L[ℂ] Lp ℂ p μ)
    {ι : Type*} (S : Finset ι) (f : ι → Lp ℂ p μ) :
    eLpNorm (fun x => √(∑ a ∈ S, ‖W (f a) x‖ ^ 2)) p μ ≤
      ‖W‖ₑ * eLpNorm (fun x => √(∑ a ∈ S, ‖f a x‖ ^ 2)) p μ := by
  exact marcinkiewicz_zygmund_general hp W S f

/-- Sanity check: the square function `(∑_a |f_a|²)^{1/2}` of a finite family in `L^p(μ)` belongs
to `L^p(μ)`, so both sides in `marcinkiewicz_zygmund` are finite. -/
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

end CharacterBasis
