import VariationCompactGroups.TorusBasis.CharacterBasis
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.MeanValue

/-!
# M. Riesz's theorem (`TorusBasis.RieszTheorem`)

Goal: `theorem TorusBasis.rieszTheorem : TorusBasis.RieszTheorem`, that is, discharging the
literature assumption `RieszTheorem` of `TorusBasis/CharacterBasis.lean` (the definitions
`RieszBound`, `RieszTheorem` are there; here we only refer to them). This is the classical theorem
of M. Riesz used in Lemma 2.3 (`lem:lex`) of the paper `character-basis`.

`TorusBasis.rieszTheorem` is proved with no `sorry` and no additional assumptions. At the end of the
file, `#print axioms TorusBasis.rieszTheorem` (only `propext`, `Classical.choice`, `Quot.sound`).
The constant `ρ` is not optimal; it depends only on `p`.

METHOD (the classical proof via `F^p`, without interpolation):
1. `1 < p < 2`. For `Re z > 0`: `|z|^p ≤ A (Re z)^p - B Re(z^p)` (`cpow_pointwise`).
2. Let `Q` be a polynomial (analytic part) with `Re Q > 0` on the circle and `Q(0) ∈ ℝ`. Then
   `Re Q > 0` in the disc (maximum principle for `exp(-Q)`, `re_eval_pos_of_circle`), `Q^p` is
   holomorphic in the disc, so the mean of `Q^p` over the circle is `Q(0)^p > 0`
   (`integral_comp_fourier_one`). Integrating 1.: `∫|Q|^p ≤ A ∫ (Re Q)^p` and
   `Q(0)^p ≤ (A/B) ∫ (Re Q)^p` (`integral_norm_rpow_le`).
3. Arbitrary `Q` with `Q(0) ∈ ℝ`: `Q = Q₁ - Q₂`, `Re Q_j > 0` on the circle,
   `|Re Q_j| ≤ |Re Q| + 3ε` (Stone--Weierstrass, `exists_poly_re_approx`), hence
   `‖Q‖_p ≤ 2C ‖Re Q‖_p` (`norm_polyCirc_le`).
4. Complex coefficients: for `f = ∑_{k ∈ S} a_k e_k` the polynomials `Q₁ = rePoly S a`,
   `Q₂ = rePoly S (-i a)` satisfy `Re Q₁ = Re f`, `Re Q₂ = Im f` on the circle and
   `2 ∑_{k ∈ S, k ≥ 0} a_k e_k = Q₁ + i Q₂ + Q₁(0) + i Q₂(0)` (the frequency `0` is on the side of
   the projection).
5. `p = 2`: `rieszBound_two`. `p > 2`: duality with the conjugate exponent `q < 2`
   (`rieszBound_of_conj`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusBasis

namespace Riesz

/-! ## Notation -/

/-- `t ↦ Q(e^{2πit})` as a continuous function on the circle. -/
def polyCirc (Q : Polynomial ℂ) : C(UnitAddCircle, ℂ) :=
  ⟨fun t => Q.eval ((AddCircle.fourier 1 : C(UnitAddCircle, ℂ)) t),
    Q.continuous.comp (map_continuous _)⟩

/-- The real part of a continuous function, as a function with values in `ℂ`. -/
def reMap (g : C(UnitAddCircle, ℂ)) : C(UnitAddCircle, ℂ) :=
  ⟨fun t => (((g t).re : ℝ) : ℂ), Complex.continuous_ofReal.comp
    (Complex.continuous_re.comp (map_continuous g))⟩

/-- The polynomial `Q` with `Re Q(e^{2πit}) = Re ∑_{k ∈ S} a_k e^{2πikt}` and `Q(0) ∈ ℝ`: a term
`a_k e_k` with `k > 0` stays, a term with `k < 0` is replaced by the conjugate `conj(a_k) e_{-k}`,
and of `a_0` we take the real part. -/
def rePoly (S : Finset ℤ) (a : ℤ → ℂ) : Polynomial ℂ :=
  ∑ k ∈ S, if 0 < k then Polynomial.C (a k) * Polynomial.X ^ k.toNat
    else if k < 0 then Polynomial.C (conj (a k)) * Polynomial.X ^ (-k).toNat
    else Polynomial.C (((a k).re : ℝ) : ℂ)

/-! ## Auxiliary lemmas -/


local notation "μ₁" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

private lemma integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {F : UnitAddCircle → E} (hF : Continuous F) : Integrable F μ₁ :=
  hF.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _))

private lemma memLp_cm (r : ℝ≥0∞) (g : C(UnitAddCircle, ℂ)) : MemLp g r μ₁ :=
  MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖ (ae_of_all _ g.norm_coe_le_norm)

private lemma cont_rpow (g : C(UnitAddCircle, ℂ)) {P : ℝ} (hP : 0 ≤ P) :
    Continuous fun t => ‖g t‖ ^ P :=
  (continuous_norm.comp g.continuous).rpow_const fun _ => Or.inr hP

private lemma toReal_pos' {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp

/-- `‖g‖_p^p = ∫ |g|^p` for a continuous function `g` (a repetition of a private lemma of the basic
file). -/
private lemma norm_toLp_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : C(UnitAddCircle, ℂ)) :
    ‖ContinuousMap.toLp p μ₁ ℂ g‖ ^ p.toReal = ∫ x, ‖g x‖ ^ p.toReal ∂μ₁ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hae := ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ₁ g
  have hint : 0 ≤ ∫ x, ‖g x‖ ^ p.toReal ∂μ₁ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, eLpNorm_congr_ae hae,
    MemLp.eLpNorm_eq_integral_rpow_norm hp0 hp ((memLp_congr_ae hae).1 (Lp.memLp _)),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint _), Real.rpow_inv_rpow hint hP.ne']

private lemma norm_toLp_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : C(UnitAddCircle, ℂ)) :
    ‖ContinuousMap.toLp p μ₁ ℂ g‖ = (∫ x, ‖g x‖ ^ p.toReal ∂μ₁) ^ (1 / p.toReal) := by
  rw [← norm_toLp_rpow hp, one_div, Real.rpow_rpow_inv (norm_nonneg _) (toReal_pos' hp).ne']

private lemma norm_toLp_mono {p : ℝ≥0∞} [Fact (1 ≤ p)] (g h : C(UnitAddCircle, ℂ))
    (hgh : ∀ t, ‖g t‖ ≤ ‖h t‖) :
    ‖ContinuousMap.toLp p μ₁ ℂ g‖ ≤ ‖ContinuousMap.toLp p μ₁ ℂ h‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ₁ g,
    ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ₁ h] with t h1 h2
  rw [h1, h2]
  exact hgh t

private lemma norm_toLp_le_of_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (g : C(UnitAddCircle, ℂ)) {c : ℝ} (hc : 0 ≤ c) (hg : ∀ t, ‖g t‖ ≤ c) :
    ‖ContinuousMap.toLp p μ₁ ℂ g‖ ≤ c := by
  have hP := toReal_pos' hp
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) hc hP, norm_toLp_rpow hp]
  calc ∫ x, ‖g x‖ ^ p.toReal ∂μ₁ ≤ ∫ _x, c ^ p.toReal ∂μ₁ :=
        integral_mono (integrable_of_continuous (cont_rpow g hP.le)) (integrable_const _)
          fun x => Real.rpow_le_rpow (norm_nonneg _) (hg x) hP.le
    _ = c ^ p.toReal := by simp

/-- The constant in `RieszBound` is nonnegative. -/
private lemma rieszBound_nonneg {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) {ρ : ℝ}
    (h : RieszBound q ρ) : 0 ≤ ρ := by
  have h0 := h {0} (fun _ => 1)
  have e : (∑ k ∈ ({0} : Finset ℤ) with 0 ≤ k,
        (1 : ℂ) • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) =
      ∑ k ∈ ({0} : Finset ℤ), (1 : ℂ) • (AddCircle.fourier k : C(UnitAddCircle, ℂ)) := by
    rw [Finset.filter_true_of_mem (by simp)]
  rw [e] at h0
  have hX : ‖ContinuousMap.toLp q μ₁ ℂ
      (∑ k ∈ ({0} : Finset ℤ), (1 : ℂ) • (AddCircle.fourier k : C(UnitAddCircle, ℂ)))‖ ^
        q.toReal = 1 := by
    rw [norm_toLp_rpow hq]
    simp
  by_contra hneg
  push Not at hneg
  have hX0 : ‖ContinuousMap.toLp q μ₁ ℂ
      (∑ k ∈ ({0} : Finset ℤ), (1 : ℂ) • (AddCircle.fourier k : C(UnitAddCircle, ℂ)))‖ = 0 := by
    nlinarith [norm_nonneg (ContinuousMap.toLp q μ₁ ℂ
      (∑ k ∈ ({0} : Finset ℤ), (1 : ℂ) • (AddCircle.fourier k : C(UnitAddCircle, ℂ))))]
  rw [hX0, Real.zero_rpow (toReal_pos' hq).ne'] at hX
  exact zero_ne_one hX

/-- Stone--Weierstrass: trigonometric polynomials are dense in `C(𝕋, ℂ)`. -/
private lemma exists_trigPoly_approx (g0 : C(UnitAddCircle, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S' : Finset ℤ) (b : ℤ → ℂ), ∀ t : UnitAddCircle,
      ‖(∑ j ∈ S', b j • (AddCircle.fourier j : C(UnitAddCircle, ℂ))) t - g0 t‖ < δ := by
  have hmem : g0 ∈
      (Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1)))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]
    trivial
  change g0 ∈ closure ((Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1))) : Set _)) at hmem
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨b, hb, hd⟩ := hmem δ hδ
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hb
  refine ⟨c.support, c, fun t => ?_⟩
  rw [dist_comm, dist_eq_norm] at hd
  exact (ContinuousMap.norm_coe_le_norm _ t).trans_lt hd

/-- `∫ e_n = 𝟏_{n = 0}`. -/
private lemma integral_fourier (n : ℤ) :
    ∫ t : UnitAddCircle, (AddCircle.fourier n : C(UnitAddCircle, ℂ)) t ∂μ₁ =
      if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (AddCircle.fourier_add_half_inv_index h one_pos)

/-! ## Step 1: the pointwise inequality -/

/-- For `1 < P < 2` and `Re z > 0`: `|z|^P ≤ A (Re z)^P - B Re(z^P)`.
Proof: `z = r e^{iφ}`, `|φ| < π/2`, `Re(z^P) = r^P cos(Pφ)` (`Complex.cpow_ofReal_re`). Let
`φ₁ = π(1+P)/(4P) ∈ (0, π/2)`, `κ = -cos(π(1+P)/4) > 0`, `B = 1/κ`, `A = (1+B)/cos^P φ₁`.
For `|φ| ≥ φ₁`: `P|φ| ∈ [Pφ₁, π)`, so `cos(Pφ) ≤ -κ` and `-B cos(Pφ) ≥ 1`.
For `|φ| < φ₁`: `cos φ > cos φ₁`, so `A cos^P φ - B cos(Pφ) ≥ (1 + B) - B = 1`. -/
theorem cpow_pointwise {P : ℝ} (h1 : 1 < P) (h2 : P < 2) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧ ∀ z : ℂ, 0 < z.re →
      ‖z‖ ^ P ≤ A * z.re ^ P - B * (z ^ (P : ℂ)).re := by
  have hπ := Real.pi_pos
  have hφ₁_lt : Real.pi * (1 + P) / (4 * P) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hφ₁_pos : 0 < Real.pi * (1 + P) / (4 * P) := by positivity
  have hPφ : P * (Real.pi * (1 + P) / (4 * P)) = Real.pi * (1 + P) / 4 := by
    field_simp
  generalize Real.pi * (1 + P) / (4 * P) = φ₁ at hφ₁_lt hφ₁_pos hPφ
  have hκpos : 0 < -Real.cos (P * φ₁) := by
    rw [neg_pos]
    apply Real.cos_neg_of_pi_div_two_lt_of_lt
    · rw [hPφ]
      nlinarith
    · rw [hPφ]
      nlinarith
  generalize hκ : -Real.cos (P * φ₁) = κ at hκpos
  have hγpos : 0 < Real.cos φ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁_lt⟩
  generalize hγ : Real.cos φ₁ = γ at hγpos
  have hγP : 0 < γ ^ P := Real.rpow_pos_of_pos hγpos _
  refine ⟨(1 + 1 / κ) / γ ^ P, 1 / κ, by positivity, by positivity, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hφabs : |Complex.arg z| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  have hre : z.re = ‖z‖ * Real.cos (Complex.arg z) := (Complex.norm_mul_cos_arg z).symm
  have hcosφ : 0 < Real.cos (Complex.arg z) :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 hφabs).1, (abs_lt.1 hφabs).2⟩
  rw [Complex.cpow_ofReal_re, hre, Real.mul_rpow hr.le hcosφ.le]
  have hrP : 0 < ‖z‖ ^ P := Real.rpow_pos_of_pos hr _
  have hcabs : Real.cos (Complex.arg z * P) = Real.cos (|Complex.arg z| * P) := by
    rw [← Real.cos_abs (Complex.arg z * P), abs_mul, abs_of_pos (by linarith : 0 < P)]
  have hcabs' : Real.cos (Complex.arg z) = Real.cos |Complex.arg z| := (Real.cos_abs _).symm
  rw [hcabs, hcabs']
  rw [hcabs'] at hcosφ
  have hφ0 : 0 ≤ |Complex.arg z| := abs_nonneg _
  generalize |Complex.arg z| = φ at hφabs hcosφ hφ0
  generalize ‖z‖ ^ P = R at hrP
  suffices hs : 1 ≤ (1 + 1 / κ) / γ ^ P * Real.cos φ ^ P - 1 / κ * Real.cos (φ * P) by
    nlinarith [mul_le_mul_of_nonneg_left hs hrP.le]
  have hk : 0 < 1 / κ := by positivity
  rcases le_or_gt φ₁ φ with hc | hc
  · have h3 : Real.cos (φ * P) ≤ Real.cos (P * φ₁) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by linarith) hφ₁_pos.le)
        (by nlinarith [mul_le_mul_of_nonneg_left h2.le hφ0])
        (by nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ P)])
    have h4 : Real.cos (φ * P) ≤ -κ := by linarith
    have h5 : 0 ≤ (1 + 1 / κ) / γ ^ P * Real.cos φ ^ P :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hcosφ.le _)
    have h6 : 1 ≤ -(1 / κ * Real.cos (φ * P)) := by
      have h7 : 1 / κ * κ = 1 := by field_simp
      nlinarith
    linarith
  · have h3 : γ ≤ Real.cos φ := by
      rw [← hγ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith) hc.le
    have h4 : γ ^ P ≤ Real.cos φ ^ P := Real.rpow_le_rpow hγpos.le h3 (by linarith)
    have h5 : 1 + 1 / κ ≤ (1 + 1 / κ) / γ ^ P * Real.cos φ ^ P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγP]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 1 / κ * Real.cos (φ * P) ≤ 1 / κ := by
      nlinarith [Real.cos_le_one (φ * P)]
    linarith

/-! ## Step 2: the mean value property and positivity in the disc -/

/-- The mean value property on the unit circle, in the language of `haarAddCircle`:
`∫ f(e^{2πit}) dt = f(0)` for `f` holomorphic in the disc and continuous on its closure.
From `DiffContOnCl.circleAverage`, `AddCircle.integral_haarAddCircle`,
`UnitAddCircle.intervalIntegral_preimage`, `fourier_coe_apply` and the substitution `θ = 2πt`. -/
theorem integral_comp_fourier_one {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball 0 1)) :
    ∫ t : UnitAddCircle, f ((AddCircle.fourier 1 : C(UnitAddCircle, ℂ)) t)
      ∂AddCircle.haarAddCircle = f 0 := by
  have h1 : Real.circleAverage f 0 1 = f 0 :=
    DiffContOnCl.circleAverage (R := 1) (by simpa using hf)
  have h2 : ∀ x : ℝ, (AddCircle.fourier 1 : C(UnitAddCircle, ℂ)) (x : UnitAddCircle) =
      circleMap 0 1 (2 * Real.pi * x) := by
    intro x
    rw [AddCircle.fourier_coe_apply, circleMap_zero]
    push_cast
    rw [one_mul]
    congr 1
    ring
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage 0]
  simp only [h2]
  rw [intervalIntegral.integral_comp_mul_left (fun θ => f (circleMap 0 1 θ))
    (c := 2 * Real.pi) (by positivity), ← h1, Real.circleAverage_def]
  simp

/-- If `Re Q > 0` on the unit circle, then `Re Q > 0` in the closed disc. The maximum principle
(`Complex.norm_le_of_forall_mem_frontier_norm_le`) for `exp(-Q)` and compactness of the circle:
`Re Q ≥ m > 0` on the circle, so `|exp(-Q)| ≤ e^{-m}` in the disc. -/
theorem re_eval_pos_of_circle (Q : Polynomial ℂ)
    (h : ∀ t : UnitAddCircle, 0 < (polyCirc Q t).re) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → 0 < (Q.eval z).re := by
  have hcre : Continuous fun t : UnitAddCircle => (polyCirc Q t).re :=
    Complex.continuous_re.comp (polyCirc Q).continuous
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcre.continuousOn
  have hmin : ∀ t, (polyCirc Q t₀).re ≤ (polyCirc Q t).re := fun t => ht₀ (Set.mem_univ t)
  intro z hz
  have hd : DiffContOnCl ℂ (fun w => Complex.exp (-Q.eval w)) (Metric.ball 0 1) :=
    ((Polynomial.differentiable Q).neg.cexp).diffContOnCl
  have hfr : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1),
      ‖Complex.exp (-Q.eval w)‖ ≤ Real.exp (-(polyCirc Q t₀).re) := by
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
    have hwc : w ∈ Submonoid.unitSphere ℂ := mem_sphere_zero_iff_norm.2 hw
    obtain ⟨c, rfl⟩ : ∃ c : Circle, (c : ℂ) = w := ⟨⟨w, hwc⟩, rfl⟩
    have ht : (AddCircle.fourier 1 : C(UnitAddCircle, ℂ))
        ((AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm c) = (c : ℂ) := by
      rw [AddCircle.fourier_one, ← AddCircle.homeomorphCircle_apply one_ne_zero,
        Homeomorph.apply_symm_apply]
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, neg_le_neg_iff]
    have h3 := hmin ((AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm c)
    have h4 : polyCirc Q ((AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm c) =
        Q.eval (c : ℂ) := congrArg (fun x => Q.eval x) ht
    rwa [h4] at h3
  have hzcl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simpa using hz
  have h5 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd hfr hzcl
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, neg_le_neg_iff] at h5
  linarith [h t₀]

/-- Step 2 in integral form: for a polynomial `Q` with `Q(0) ∈ ℝ` and `Re Q > 0` on the circle,
`∫|Q|^P ≤ K ∫(Re Q)^P` and `|Q(0)|^P ≤ K ∫(Re Q)^P`, `K = max(A, A/B)`. -/
theorem integral_norm_rpow_le {P : ℝ} (h1 : 1 < P) (h2 : P < 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Q : Polynomial ℂ, (Q.coeff 0).im = 0 →
      (∀ t : UnitAddCircle, 0 < (polyCirc Q t).re) →
      (∫ t, ‖polyCirc Q t‖ ^ P ∂AddCircle.haarAddCircle ≤
        K * ∫ t, (polyCirc Q t).re ^ P ∂AddCircle.haarAddCircle) ∧
      ‖Q.coeff 0‖ ^ P ≤ K * ∫ t, (polyCirc Q t).re ^ P ∂AddCircle.haarAddCircle := by
  obtain ⟨A, B, hA, hB, hAB⟩ := cpow_pointwise h1 h2
  refine ⟨max A (A / B), le_max_of_le_left hA, fun Q hQ0 hpos => ?_⟩
  have hin := re_eval_pos_of_circle Q hpos
  have hd : DiffContOnCl ℂ (fun w => Q.eval w ^ (P : ℂ)) (Metric.ball 0 1) := by
    refine ⟨fun w hw => ?_, ?_⟩
    · exact ((Polynomial.differentiable Q).differentiableAt.cpow_const (Complex.mem_slitPlane_iff.2
        (Or.inl (hin w (mem_ball_zero_iff.1 hw).le)))).differentiableWithinAt
    · refine Q.continuous.continuousOn.cpow_const fun w hw => ?_
      rw [closure_ball (0 : ℂ) one_ne_zero] at hw
      exact Complex.mem_slitPlane_iff.2 (Or.inl (hin w (mem_closedBall_zero_iff.1 hw)))
  have hmv := integral_comp_fourier_one hd
  have hx0 : 0 < (Q.coeff 0).re := by
    have := hin 0 (by simp)
    rwa [← Polynomial.coeff_zero_eq_eval_zero] at this
  have hx : Q.coeff 0 = (((Q.coeff 0).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hQ0])
  have hRe : (Q.eval 0 ^ (P : ℂ)).re = (Q.coeff 0).re ^ P := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hx, ← Complex.ofReal_cpow hx0.le,
      Complex.ofReal_re, Complex.ofReal_re]
  have hcre : Continuous fun t : UnitAddCircle => (polyCirc Q t).re :=
    Complex.continuous_re.comp (polyCirc Q).continuous
  have hcpow : Continuous fun t : UnitAddCircle => polyCirc Q t ^ (P : ℂ) :=
    continuousOn_univ.1 ((polyCirc Q).continuous.continuousOn.cpow_const fun t _ =>
      Complex.mem_slitPlane_iff.2 (Or.inl (hpos t)))
  have hc1 : Continuous fun t : UnitAddCircle => A * (polyCirc Q t).re ^ P :=
    continuous_const.mul (hcre.rpow_const fun _ => Or.inr (by linarith))
  have hc2 : Continuous fun t : UnitAddCircle => B * (polyCirc Q t ^ (P : ℂ)).re :=
    continuous_const.mul (Complex.continuous_re.comp hcpow)
  have hI3 : ∫ t, (polyCirc Q t ^ (P : ℂ)).re ∂μ₁ = (Q.coeff 0).re ^ P := by
    have e := Complex.reCLM.integral_comp_comm (μ := μ₁) (integrable_of_continuous hcpow)
    simp only [Complex.reCLM_apply] at e
    rw [e]
    exact (congrArg Complex.re hmv).trans hRe
  have hmain : ∫ t, ‖polyCirc Q t‖ ^ P ∂μ₁ ≤
      A * ∫ t, (polyCirc Q t).re ^ P ∂μ₁ - B * (Q.coeff 0).re ^ P := by
    have h3 : ∫ t, ‖polyCirc Q t‖ ^ P ∂μ₁ ≤
        ∫ t, (A * (polyCirc Q t).re ^ P - B * (polyCirc Q t ^ (P : ℂ)).re) ∂μ₁ :=
      integral_mono (integrable_of_continuous (cont_rpow _ (by linarith)))
        (integrable_of_continuous (hc1.sub hc2)) fun t => hAB _ (hpos t)
    rw [integral_sub (integrable_of_continuous hc1) (integrable_of_continuous hc2),
      integral_const_mul, integral_const_mul, hI3] at h3
    exact h3
  have hI1 : 0 ≤ ∫ t, ‖polyCirc Q t‖ ^ P ∂μ₁ :=
    integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) _
  have hI2 : 0 ≤ ∫ t, (polyCirc Q t).re ^ P ∂μ₁ :=
    integral_nonneg fun t => Real.rpow_nonneg (hpos t).le _
  have hxP : 0 ≤ (Q.coeff 0).re ^ P := Real.rpow_nonneg hx0.le _
  have hnorm : ‖Q.coeff 0‖ = (Q.coeff 0).re := by
    rw [hx, Complex.norm_real, Real.norm_of_nonneg hx0.le, Complex.ofReal_re]
  generalize (∫ t, ‖polyCirc Q t‖ ^ P ∂μ₁) = I1 at hmain hI1 ⊢
  generalize (∫ t, (polyCirc Q t).re ^ P ∂μ₁) = I2 at hmain hI2 ⊢
  rw [hnorm]
  generalize (Q.coeff 0).re ^ P = X at hmain hxP ⊢
  have hBX : 0 ≤ B * X := mul_nonneg hB.le hxP
  constructor
  · exact (by linarith : I1 ≤ A * I2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hI2)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hI2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hB]
    linarith

/-- Step 2 in `L^p` norms: the conjugate function on positive polynomials. -/
theorem norm_polyCirc_le_of_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : Polynomial ℂ, (Q.coeff 0).im = 0 →
      (∀ t : UnitAddCircle, 0 < (polyCirc Q t).re) →
      ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ (polyCirc Q)‖ ≤
        C * ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ (reMap (polyCirc Q))‖ ∧
      ‖Q.coeff 0‖ ≤ C * ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ (reMap (polyCirc Q))‖ := by
  have hp : p ≠ ∞ := (hp2.trans (by simp)).ne
  have hP1 : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
    simpa using this
  have hP2 : p.toReal < 2 := by
    have := (ENNReal.toReal_lt_toReal hp (by norm_num)).2 hp2
    simpa using this
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨K, hK, hKQ⟩ := integral_norm_rpow_le hP1 hP2
  refine ⟨K ^ (1 / p.toReal), Real.rpow_nonneg hK _, fun Q hQ0 hpos => ?_⟩
  obtain ⟨hi1, hi2⟩ := hKQ Q hQ0 hpos
  have hI2 : ∫ t, (polyCirc Q t).re ^ p.toReal ∂μ₁ =
      ‖ContinuousMap.toLp p μ₁ ℂ (reMap (polyCirc Q))‖ ^ p.toReal := by
    rw [norm_toLp_rpow hp]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h3 : ‖reMap (polyCirc Q) t‖ = (polyCirc Q t).re := by
      change ‖(((polyCirc Q t).re : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_of_nonneg (hpos t).le]
    change (polyCirc Q t).re ^ p.toReal = ‖reMap (polyCirc Q) t‖ ^ p.toReal
    rw [h3]
  rw [hI2] at hi1 hi2
  rw [← norm_toLp_rpow hp] at hi1
  have key : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → X ^ p.toReal ≤ K * Y ^ p.toReal →
      X ≤ K ^ (1 / p.toReal) * Y := by
    intro X Y hX hY hXY
    rw [← Real.rpow_le_rpow_iff hX (mul_nonneg (Real.rpow_nonneg hK _) hY) hP0,
      Real.mul_rpow (Real.rpow_nonneg hK _) hY, ← Real.rpow_mul hK, one_div,
      inv_mul_cancel₀ hP0.ne', Real.rpow_one]
    exact hXY
  exact ⟨key _ _ (norm_nonneg _) (norm_nonneg _) hi1, key _ _ (norm_nonneg _) (norm_nonneg _) hi2⟩

/-! ## Algebra of the polynomial `rePoly` (used in steps 3 and 4) -/

private lemma fourier_one_pow (t : UnitAddCircle) (n : ℕ) :
    ((AddCircle.fourier 1 : C(UnitAddCircle, ℂ)) t) ^ n =
      (AddCircle.fourier (n : ℤ) : C(UnitAddCircle, ℂ)) t := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, AddCircle.fourier_add, AddCircle.fourier_one]

private lemma trig_apply (S : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddCircle) :
    (∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) t =
      ∑ k ∈ S, a k * (AddCircle.fourier k : C(UnitAddCircle, ℂ)) t := by
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- The values of `rePoly S a` on the circle, term by term. -/
private lemma eval_rePoly (S : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddCircle) :
    polyCirc (rePoly S a) t = ∑ k ∈ S, if 0 < k then
        a k * (AddCircle.fourier k : C(UnitAddCircle, ℂ)) t
      else if k < 0 then conj (a k * (AddCircle.fourier k : C(UnitAddCircle, ℂ)) t)
      else (((a k).re : ℝ) : ℂ) := by
  change (rePoly S a).eval ((AddCircle.fourier 1 : C(UnitAddCircle, ℂ)) t) = _
  rw [rePoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h1 h2
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      fourier_one_pow, Int.toNat_of_nonneg h1.le]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      fourier_one_pow, Int.toNat_of_nonneg (by omega), AddCircle.fourier_neg, map_mul]
  · rw [Polynomial.eval_C]

/-- The constant term of `rePoly S a`, term by term. -/
private lemma coeff_zero_rePoly (S : Finset ℤ) (a : ℤ → ℂ) :
    (rePoly S a).coeff 0 = ∑ k ∈ S, if 0 < k then 0 else if k < 0 then 0
      else (((a k).re : ℝ) : ℂ) := by
  rw [rePoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h1 h2
  · have h3 : ¬(0 = k.toNat) := by omega
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, h3, ↓reduceIte, mul_zero]
  · have h3 : ¬(0 = (-k).toNat) := by omega
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, h3, ↓reduceIte, mul_zero]
  · rw [Polynomial.coeff_C_zero]

/-- `rePoly S a` has a real constant term. -/
theorem im_coeff_zero_rePoly (S : Finset ℤ) (a : ℤ → ℂ) : ((rePoly S a).coeff 0).im = 0 := by
  rw [coeff_zero_rePoly, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs <;> simp

/-- `Re (rePoly S a)(e^{2πit}) = Re ∑_{k ∈ S} a_k e^{2πikt}`. -/
theorem re_rePoly (S : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddCircle) :
    (polyCirc (rePoly S a) t).re =
      ((∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) t).re := by
  rw [eval_rePoly, trig_apply, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h1 h2
  · rfl
  · rw [Complex.conj_re]
  · have hk : k = 0 := by omega
    subst hk
    simp

/-- The Riesz projection via `Q₁ = rePoly S a` and `Q₂ = rePoly S (-i a)`:
`2 ∑_{k ∈ S, k ≥ 0} a_k e_k = Q₁ + i Q₂ + Q₁(0) + i Q₂(0)` on the circle. The terms with `k < 0`
cancel, since `conj(a_k) + i · conj(-i a_k) = 0`; the term `k = 0` gives `a_0` twice. -/
theorem two_mul_proj_eq (S : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddCircle) :
    2 * (∑ k ∈ S with 0 ≤ k, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) t =
      polyCirc (rePoly S a) t + Complex.I * polyCirc (rePoly S fun k => -Complex.I * a k) t +
        ((rePoly S a).coeff 0 + Complex.I * (rePoly S fun k => -Complex.I * a k).coeff 0) := by
  rw [trig_apply, eval_rePoly, eval_rePoly, coeff_zero_rePoly, coeff_zero_rePoly,
    Finset.sum_filter]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy 0 k with h | h | h
  · simp only [h, h.le, ↓reduceIte]
    linear_combination (a k * (AddCircle.fourier k : C(UnitAddCircle, ℂ)) t) * Complex.I_mul_I
  · subst h
    simp only [lt_irrefl, le_refl, ↓reduceIte, AddCircle.fourier_zero, mul_one]
    have h3 : (-Complex.I * a 0).re = (a 0).im := by simp
    rw [h3]
    linear_combination (-2 : ℂ) * Complex.re_add_im (a 0)
  · have h' : ¬(0 < k) := not_lt.2 h.le
    have h'' : ¬(0 ≤ k) := not_le.2 h
    simp only [h, h', h'', ↓reduceIte, map_mul, map_neg, Complex.conj_I]
    linear_combination (-(conj (a k) * conj ((AddCircle.fourier k : C(UnitAddCircle, ℂ)) t))) *
      Complex.I_mul_I

/-! ## Step 3: removing the positivity assumption -/

/-- Stone--Weierstrass in the form needed: every real continuous function on the circle is uniformly
approximated by `Re Q(e^{2πit})`, `Q` a polynomial with `Q(0) ∈ ℝ`. From `exists_trigPoly_approx`
(that is, `span_fourier_closure_eq_top`) and `re_rePoly`, `im_coeff_zero_rePoly`. -/
theorem exists_poly_re_approx (w : C(UnitAddCircle, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Polynomial ℂ, (R.coeff 0).im = 0 ∧
      ∀ t : UnitAddCircle, |(polyCirc R t).re - w t| < ε := by
  obtain ⟨S, a, ha⟩ := exists_trigPoly_approx
    ⟨fun t => ((w t : ℝ) : ℂ), Complex.continuous_ofReal.comp w.continuous⟩ hε
  refine ⟨rePoly S a, im_coeff_zero_rePoly S a, fun t => ?_⟩
  rw [re_rePoly]
  have h3 := ha t
  have h4 : ((∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) t).re - w t =
      ((∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) t - ((w t : ℝ) : ℂ)).re := by
    rw [Complex.sub_re, Complex.ofReal_re]
  rw [h4]
  exact (Complex.abs_re_le_norm _).trans_lt h3

/-- Step 3: the same as `norm_polyCirc_le_of_pos`, without the assumption `Re Q > 0`. For `u = Re Q`
on the circle and `ε > 0` take `R` with `|Re R - (max(u,0) + 2ε)| < ε`; then `Q = R - (R - Q)`,
`ε < Re R ≤ |u| + 3ε` and `ε < Re(R - Q) ≤ |u| + 3ε`. Constant: `2C`. -/
theorem norm_polyCirc_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : Polynomial ℂ, (Q.coeff 0).im = 0 →
      ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ (polyCirc Q)‖ ≤
        C * ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ (reMap (polyCirc Q))‖ ∧
      ‖Q.coeff 0‖ ≤ C * ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ (reMap (polyCirc Q))‖ := by
  have hp : p ≠ ∞ := (hp2.trans (by simp)).ne
  obtain ⟨C, hC, hCQ⟩ := norm_polyCirc_le_of_pos hp1 hp2
  refine ⟨2 * C, by positivity, fun Q hQ0 => ?_⟩
  have hcre : Continuous fun t : UnitAddCircle => (polyCirc Q t).re :=
    Complex.continuous_re.comp (polyCirc Q).continuous
  have key : ∀ ε : ℝ, 0 < ε →
      ‖ContinuousMap.toLp p μ₁ ℂ (polyCirc Q)‖ ≤
        2 * C * (‖ContinuousMap.toLp p μ₁ ℂ (reMap (polyCirc Q))‖ + 3 * ε) ∧
      ‖Q.coeff 0‖ ≤ 2 * C * (‖ContinuousMap.toLp p μ₁ ℂ (reMap (polyCirc Q))‖ + 3 * ε) := by
    intro ε hε
    obtain ⟨R, hR0, hR⟩ := exists_poly_re_approx
      ⟨fun t => max (polyCirc Q t).re 0 + 2 * ε,
        (hcre.max continuous_const).add continuous_const⟩ hε
    have hR' : ∀ t, |(polyCirc R t).re - (max (polyCirc Q t).re 0 + 2 * ε)| < ε := hR
    have hsub : ∀ t, polyCirc (R - Q) t = polyCirc R t - polyCirc Q t := fun t =>
      Polynomial.eval_sub ..
    have b1 : ∀ t, 0 < (polyCirc R t).re ∧
        (polyCirc R t).re ≤ |(polyCirc Q t).re| + 3 * ε := by
      intro t
      have h3 := abs_lt.1 (hR' t)
      rcases le_total 0 (polyCirc Q t).re with hu | hu
      · rw [max_eq_left hu] at h3
        rw [abs_of_nonneg hu]
        constructor <;> linarith
      · rw [max_eq_right hu] at h3
        rw [abs_of_nonpos hu]
        constructor <;> linarith
    have b2 : ∀ t, 0 < (polyCirc (R - Q) t).re ∧
        (polyCirc (R - Q) t).re ≤ |(polyCirc Q t).re| + 3 * ε := by
      intro t
      rw [hsub, Complex.sub_re]
      have h3 := abs_lt.1 (hR' t)
      rcases le_total 0 (polyCirc Q t).re with hu | hu
      · rw [max_eq_left hu] at h3
        rw [abs_of_nonneg hu]
        constructor <;> linarith
      · rw [max_eq_right hu] at h3
        rw [abs_of_nonpos hu]
        constructor <;> linarith
    have hnb : ∀ T : Polynomial ℂ, (∀ t, 0 < (polyCirc T t).re ∧
        (polyCirc T t).re ≤ |(polyCirc Q t).re| + 3 * ε) →
        ‖ContinuousMap.toLp p μ₁ ℂ (reMap (polyCirc T))‖ ≤
          ‖ContinuousMap.toLp p μ₁ ℂ (reMap (polyCirc Q))‖ + 3 * ε := by
      intro T hT
      let Am : C(UnitAddCircle, ℂ) := ⟨fun t => ((|(polyCirc Q t).re| : ℝ) : ℂ),
        Complex.continuous_ofReal.comp hcre.abs⟩
      let Km : C(UnitAddCircle, ℂ) := ContinuousMap.const _ ((3 * ε : ℝ) : ℂ)
      calc ‖ContinuousMap.toLp p μ₁ ℂ (reMap (polyCirc T))‖
          ≤ ‖ContinuousMap.toLp p μ₁ ℂ (Am + Km)‖ := norm_toLp_mono _ _ fun t => by
            change ‖(((polyCirc T t).re : ℝ) : ℂ)‖ ≤
              ‖((|(polyCirc Q t).re| : ℝ) : ℂ) + ((3 * ε : ℝ) : ℂ)‖
            rw [← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (hT t).1.le, Real.norm_of_nonneg (by positivity)]
            exact (hT t).2
        _ ≤ ‖ContinuousMap.toLp p μ₁ ℂ Am‖ + ‖ContinuousMap.toLp p μ₁ ℂ Km‖ := by
            rw [map_add]
            exact norm_add_le _ _
        _ ≤ ‖ContinuousMap.toLp p μ₁ ℂ (reMap (polyCirc Q))‖ + 3 * ε := by
            refine add_le_add (norm_toLp_mono _ _ fun t => ?_)
              (norm_toLp_le_of_bound hp _ (by positivity) fun t => ?_)
            · change ‖((|(polyCirc Q t).re| : ℝ) : ℂ)‖ ≤ ‖(((polyCirc Q t).re : ℝ) : ℂ)‖
              rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_abs]
            · change ‖((3 * ε : ℝ) : ℂ)‖ ≤ 3 * ε
              rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    obtain ⟨hR1, hR2⟩ := hCQ R hR0 fun t => (b1 t).1
    have hRQ0 : ((R - Q).coeff 0).im = 0 := by
      rw [Polynomial.coeff_sub, Complex.sub_im, hR0, hQ0, sub_zero]
    obtain ⟨hS1, hS2⟩ := hCQ (R - Q) hRQ0 fun t => (b2 t).1
    have n1 := mul_le_mul_of_nonneg_left (hnb R b1) hC
    have n2 := mul_le_mul_of_nonneg_left (hnb (R - Q) b2) hC
    have e1 : polyCirc Q = polyCirc R - polyCirc (R - Q) := by
      ext t
      rw [sub_apply, hsub]
      ring
    have e1' : ContinuousMap.toLp p μ₁ ℂ (polyCirc Q) = ContinuousMap.toLp p μ₁ ℂ (polyCirc R) -
        ContinuousMap.toLp p μ₁ ℂ (polyCirc (R - Q)) := by
      rw [← map_sub, ← e1]
    have e2 : Q.coeff 0 = R.coeff 0 - (R - Q).coeff 0 := by
      rw [Polynomial.coeff_sub]
      ring
    constructor
    · rw [e1']
      refine (norm_sub_le _ _).trans ?_
      linarith
    · rw [e2]
      refine (norm_sub_le _ _).trans ?_
      linarith
  have hlim : ∀ η : ℝ, 0 < η → 2 * C * (‖ContinuousMap.toLp p μ₁ ℂ (reMap (polyCirc Q))‖ +
      3 * (η / (6 * C + 1))) ≤
      2 * C * ‖ContinuousMap.toLp p μ₁ ℂ (reMap (polyCirc Q))‖ + η := by
    intro η hη
    have h3 : 6 * C * (η / (6 * C + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  constructor
  · refine le_of_forall_pos_le_add fun η hη => ?_
    exact (key (η / (6 * C + 1)) (by positivity)).1.trans (hlim η hη)
  · refine le_of_forall_pos_le_add fun η hη => ?_
    exact (key (η / (6 * C + 1)) (by positivity)).2.trans (hlim η hη)

/-! ## Step 4: complex coefficients -/

/-- M. Riesz's theorem for `1 < p < 2`, with the constant `2C` (`C` from `norm_polyCirc_le`). -/
theorem rieszBound_of_lt_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ ρ : ℝ, RieszBound p ρ := by
  have hp : p ≠ ∞ := (hp2.trans (by simp)).ne
  obtain ⟨C, hC, hCQ⟩ := norm_polyCirc_le hp1 hp2
  refine ⟨2 * C, fun S a => ?_⟩
  obtain ⟨h11, h12⟩ := hCQ (rePoly S a) (im_coeff_zero_rePoly _ _)
  obtain ⟨h21, h22⟩ := hCQ (rePoly S fun k => -Complex.I * a k) (im_coeff_zero_rePoly _ _)
  have hr1 : ‖ContinuousMap.toLp p μ₁ ℂ (reMap (polyCirc (rePoly S a)))‖ ≤
      ‖ContinuousMap.toLp p μ₁ ℂ
        (∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ)))‖ :=
    norm_toLp_mono _ _ fun t => by
      change ‖(((polyCirc (rePoly S a) t).re : ℝ) : ℂ)‖ ≤ _
      rw [re_rePoly, Complex.norm_real]
      exact Complex.abs_re_le_norm _
  have hr2 : ‖ContinuousMap.toLp p μ₁ ℂ
        (reMap (polyCirc (rePoly S fun k => -Complex.I * a k)))‖ ≤
      ‖ContinuousMap.toLp p μ₁ ℂ
        (∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ)))‖ :=
    norm_toLp_mono _ _ fun t => by
      change ‖(((polyCirc (rePoly S fun k => -Complex.I * a k) t).re : ℝ) : ℂ)‖ ≤ _
      have h3 : (∑ k ∈ S, (-Complex.I * a k) • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) t =
          -Complex.I * (∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) t := by
        rw [trig_apply, trig_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
      rw [re_rePoly, h3, Complex.norm_real]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hid : (2 : ℂ) • (∑ k ∈ S with 0 ≤ k, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) =
      polyCirc (rePoly S a) + Complex.I • polyCirc (rePoly S fun k => -Complex.I * a k) +
        ContinuousMap.const _ ((rePoly S a).coeff 0 +
          Complex.I * (rePoly S fun k => -Complex.I * a k).coeff 0) := by
    ext t
    exact two_mul_proj_eq S a t
  have h2 : ‖ContinuousMap.toLp p μ₁ ℂ ((2 : ℂ) •
      (∑ k ∈ S with 0 ≤ k, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))))‖ =
      2 * ‖ContinuousMap.toLp p μ₁ ℂ
        (∑ k ∈ S with 0 ≤ k, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ)))‖ := by
    rw [map_smul, norm_smul]
    norm_num
  have h3 : ‖ContinuousMap.toLp p μ₁ ℂ ((2 : ℂ) •
      (∑ k ∈ S with 0 ≤ k, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))))‖ ≤
      ‖ContinuousMap.toLp p μ₁ ℂ (polyCirc (rePoly S a))‖ +
        ‖ContinuousMap.toLp p μ₁ ℂ (polyCirc (rePoly S fun k => -Complex.I * a k))‖ +
        (‖(rePoly S a).coeff 0‖ + ‖(rePoly S fun k => -Complex.I * a k).coeff 0‖) := by
    rw [hid, map_add, map_add, map_smul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl ?_)) ?_)
    · rw [norm_smul, Complex.norm_I, one_mul]
    · refine norm_toLp_le_of_bound hp _ (by positivity) fun t => ?_
      change ‖(rePoly S a).coeff 0 +
        Complex.I * (rePoly S fun k => -Complex.I * a k).coeff 0‖ ≤ _
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, Complex.norm_I, one_mul]
  have m1 := mul_le_mul_of_nonneg_left hr1 hC
  have m2 := mul_le_mul_of_nonneg_left hr2 hC
  linarith

/-! ## Step 5: duality -/

/-- Orthonormality of the characters in integral form. -/
theorem integral_fourier_mul_conj (k j : ℤ) :
    ∫ t : UnitAddCircle, (AddCircle.fourier k : C(UnitAddCircle, ℂ)) t *
      conj ((AddCircle.fourier j : C(UnitAddCircle, ℂ)) t) ∂AddCircle.haarAddCircle =
      if k = j then 1 else 0 := by
  have h1 : ∀ t : UnitAddCircle, (AddCircle.fourier k : C(UnitAddCircle, ℂ)) t *
      conj ((AddCircle.fourier j : C(UnitAddCircle, ℂ)) t) =
      (AddCircle.fourier (k + -j) : C(UnitAddCircle, ℂ)) t := fun t => by
    rw [AddCircle.fourier_add, AddCircle.fourier_neg]
  simp_rw [h1]
  rw [integral_fourier]
  simp only [add_neg_eq_zero]

/-- `⟨∑_{k ∈ A} a_k e_k, ∑_{j ∈ B} b_j e_j⟩ = ∑_{k ∈ A} ∑_{j ∈ B} a_k conj(b_j) 𝟏_{k = j}`. -/
private lemma integral_trig_mul_conj (A B : Finset ℤ) (a b : ℤ → ℂ) :
    ∫ t : UnitAddCircle,
        (∑ k ∈ A, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) t *
          conj ((∑ j ∈ B, b j • (AddCircle.fourier j : C(UnitAddCircle, ℂ))) t) ∂μ₁ =
      ∑ k ∈ A, ∑ j ∈ B, a k * conj (b j) * (if k = j then 1 else 0) := by
  have h1 : ∀ t : UnitAddCircle,
      (∑ k ∈ A, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) t *
        conj ((∑ j ∈ B, b j • (AddCircle.fourier j : C(UnitAddCircle, ℂ))) t) =
      ∑ k ∈ A, ∑ j ∈ B, a k * conj (b j) * ((AddCircle.fourier k : C(UnitAddCircle, ℂ)) t *
        conj ((AddCircle.fourier j : C(UnitAddCircle, ℂ)) t)) := by
    intro t
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ k j : ℤ, Integrable (fun t : UnitAddCircle =>
      a k * conj (b j) * ((AddCircle.fourier k : C(UnitAddCircle, ℂ)) t *
        conj ((AddCircle.fourier j : C(UnitAddCircle, ℂ)) t))) μ₁ := fun k j =>
    integrable_of_continuous (by fun_prop)
  simp_rw [h1]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint k j]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun j _ => hint k j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_fourier_mul_conj]

/-- The Riesz projection is self-adjoint on trigonometric polynomials: `⟨P f, g⟩ = ⟨f, P g⟩`. -/
theorem integral_proj_mul_conj (S S' : Finset ℤ) (a b : ℤ → ℂ) :
    ∫ t : UnitAddCircle,
        (∑ k ∈ S with 0 ≤ k, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) t *
          conj ((∑ j ∈ S', b j • (AddCircle.fourier j : C(UnitAddCircle, ℂ))) t)
        ∂AddCircle.haarAddCircle =
      ∫ t : UnitAddCircle,
        (∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) t *
          conj ((∑ j ∈ S' with 0 ≤ j, b j • (AddCircle.fourier j : C(UnitAddCircle, ℂ))) t)
        ∂AddCircle.haarAddCircle := by
  rw [integral_trig_mul_conj, integral_trig_mul_conj, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_filter]
  split_ifs with hk
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hkj : k = j
    · subst hkj
      simp [hk]
    · simp [hkj]
  · refine (Finset.sum_eq_zero fun j _ => ?_).symm
    by_cases hkj : k = j
    · subst hkj
      simp [hk]
    · simp [hkj]

/-- Duality: an estimate in `L^q` gives the same estimate in `L^p` for the conjugate exponent
`p > 2`. For `h = P f` (continuous), `N = ‖h‖_p > 0`: `g₀ = h |h|^{p-2}` is continuous,
`∫ h conj(g₀) = N^p`, `‖g₀‖_q = N^{p-1}`; approximate `g₀` uniformly by a trigonometric polynomial
`g` (`span_fourier_closure_eq_top`), `∫ h conj(g) = ∫ f conj(P g)` (`integral_proj_mul_conj`),
Hölder (`integral_mul_norm_le_Lp_mul_Lq`), `δ → 0`. -/
theorem rieszBound_of_conj {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : ENNReal.HolderConjugate p q) (hp2 : 2 < p) (hp : p < ∞) {ρ : ℝ}
    (h : RieszBound q ρ) : RieszBound p ρ := by
  intro S a
  have hPt2 : 2 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by norm_num) hp.ne).2 hp2
    simpa using this
  have hPt : 1 < p.toReal := by linarith
  have hr : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hPt
  have hQt : 1 < q.toReal := hr.symm.lt
  have hq : q ≠ ∞ := fun hh => by
    rw [hh, ENNReal.toReal_top] at hQt
    linarith
  have hρ : 0 ≤ ρ := rieszBound_nonneg hq h
  have hQ0 : q.toReal ≠ 0 := by linarith
  have hPQ : (p.toReal - 1) * q.toReal = p.toReal := hr.sub_one_mul_conj
  generalize hf : (∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) = f
  generalize hhh : (∑ k ∈ S with 0 ≤ k, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) = hh
  have hN0 : 0 ≤ ‖ContinuousMap.toLp p μ₁ ℂ hh‖ := norm_nonneg _
  have hM0 : 0 ≤ ‖ContinuousMap.toLp p μ₁ ℂ f‖ := norm_nonneg _
  generalize hN : ‖ContinuousMap.toLp p μ₁ ℂ hh‖ = N at hN0 ⊢
  generalize hM : ‖ContinuousMap.toLp p μ₁ ℂ f‖ = M at hM0 ⊢
  rcases hN0.eq_or_lt with hz | hpos
  · rw [← hz]
    exact mul_nonneg hρ hM0
  let g0 : C(UnitAddCircle, ℂ) := ⟨fun t => hh t * ((‖hh t‖ ^ (p.toReal - 2) : ℝ) : ℂ),
    hh.continuous.mul (Complex.continuous_ofReal.comp (cont_rpow hh (by linarith)))⟩
  have hg0 : ∀ t, g0 t = hh t * ((‖hh t‖ ^ (p.toReal - 2) : ℝ) : ℂ) := fun _ => rfl
  have hg0n : ∀ t, ‖g0 t‖ = ‖hh t‖ ^ (p.toReal - 1) := by
    intro t
    rw [hg0, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have : p.toReal - 1 = 1 + (p.toReal - 2) := by ring
    rw [this, Real.rpow_add' (norm_nonneg _) (by linarith), Real.rpow_one]
  generalize hG : ‖ContinuousMap.toLp q μ₁ ℂ g0‖ = G
  have hGQ : G ^ q.toReal = N ^ p.toReal := by
    rw [← hG, ← hN, norm_toLp_rpow hq, norm_toLp_rpow hp.ne]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change ‖g0 t‖ ^ q.toReal = ‖hh t‖ ^ p.toReal
    rw [hg0n, ← Real.rpow_mul (norm_nonneg _), hPQ]
  have hGeq : G = N ^ (p.toReal - 1) := by
    have hG0 : 0 ≤ G := hG ▸ norm_nonneg _
    have : G = (G ^ q.toReal) ^ q.toReal⁻¹ := (Real.rpow_rpow_inv hG0 hQ0).symm
    rw [this, hGQ, ← Real.rpow_mul hN0]
    congr 1
    nth_rewrite 1 [← hPQ]
    rw [mul_assoc, mul_inv_cancel₀ hQ0, mul_one]
  have hpair0 : ∫ t, hh t * conj (g0 t) ∂μ₁ = ((N ^ p.toReal : ℝ) : ℂ) := by
    rw [← hN, norm_toLp_rpow hp.ne, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change hh t * conj (g0 t) = ((‖hh t‖ ^ p.toReal : ℝ) : ℂ)
    rw [hg0, map_mul, Complex.conj_ofReal, ← mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    congr 1
    have : p.toReal = 2 + (p.toReal - 2) := by ring
    conv_rhs => rw [this, Real.rpow_add' (norm_nonneg _) (by linarith)]
    rw [Real.rpow_two]
  have key : ∀ δ : ℝ, 0 < δ → N ^ p.toReal ≤ ρ * M * G + δ * (‖hh‖ + ρ * M) := by
    intro δ hδ
    obtain ⟨S', b, hb⟩ := exists_trigPoly_approx g0 hδ
    have e1 := integral_proj_mul_conj S S' a b
    rw [hf, hhh] at e1
    have hR := h S' b
    generalize (∑ j ∈ S', b j • (AddCircle.fourier j : C(UnitAddCircle, ℂ))) = g at hb e1 hR
    generalize (∑ j ∈ S' with 0 ≤ j, b j • (AddCircle.fourier j : C(UnitAddCircle, ℂ))) = Pg
      at e1 hR
    have u1 : ‖∫ t, f t * conj (Pg t) ∂μ₁‖ ≤ M * ‖ContinuousMap.toLp q μ₁ ℂ Pg‖ := by
      calc ‖∫ t, f t * conj (Pg t) ∂μ₁‖ ≤ ∫ t, ‖f t * conj (Pg t)‖ ∂μ₁ :=
            norm_integral_le_integral_norm _
        _ = ∫ t, ‖f t‖ * ‖Pg t‖ ∂μ₁ := by simp only [norm_mul, RCLike.norm_conj]
        _ ≤ (∫ t, ‖f t‖ ^ p.toReal ∂μ₁) ^ (1 / p.toReal) *
            (∫ t, ‖Pg t‖ ^ q.toReal ∂μ₁) ^ (1 / q.toReal) :=
          integral_mul_norm_le_Lp_mul_Lq hr (memLp_cm _ f) (memLp_cm _ Pg)
        _ = M * ‖ContinuousMap.toLp q μ₁ ℂ Pg‖ := by
          rw [← hM, norm_toLp_eq hp.ne, norm_toLp_eq hq]
    have u2 : ‖ContinuousMap.toLp q μ₁ ℂ Pg‖ ≤ ρ * (G + δ) := by
      refine hR.trans (mul_le_mul_of_nonneg_left ?_ hρ)
      have : ContinuousMap.toLp q μ₁ ℂ g =
          ContinuousMap.toLp q μ₁ ℂ g0 + ContinuousMap.toLp q μ₁ ℂ (g - g0) := by
        rw [← map_add]
        congr 1
        abel
      rw [this, ← hG]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      exact norm_toLp_le_of_bound hq _ hδ.le fun t => (hb t).le
    have hsmall : ‖∫ t, hh t * conj (g t - g0 t) ∂μ₁‖ ≤ δ * ‖hh‖ := by
      calc ‖∫ t, hh t * conj (g t - g0 t) ∂μ₁‖
          ≤ ∫ t, ‖hh t * conj (g t - g0 t)‖ ∂μ₁ := norm_integral_le_integral_norm _
        _ ≤ ∫ _t, δ * ‖hh‖ ∂μ₁ := by
          refine integral_mono (integrable_of_continuous (by fun_prop)) (integrable_const _)
            fun t => ?_
          change ‖hh t * conj (g t - g0 t)‖ ≤ δ * ‖hh‖
          rw [norm_mul, RCLike.norm_conj, mul_comm]
          exact mul_le_mul (hb t).le (hh.norm_coe_le_norm t) (norm_nonneg _) hδ.le
        _ = δ * ‖hh‖ := by simp
    have hd : ∫ t, hh t * conj (g t) ∂μ₁ =
        ((N ^ p.toReal : ℝ) : ℂ) + ∫ t, hh t * conj (g t - g0 t) ∂μ₁ := by
      rw [← hpair0, ← integral_add (integrable_of_continuous (by fun_prop))
        (integrable_of_continuous (by fun_prop))]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [map_sub]
      ring
    have l1 : N ^ p.toReal - δ * ‖hh‖ ≤ ‖∫ t, hh t * conj (g t) ∂μ₁‖ := by
      rw [hd]
      have h3 := norm_sub_norm_le ((N ^ p.toReal : ℝ) : ℂ)
        (-∫ t, hh t * conj (g t - g0 t) ∂μ₁)
      rw [sub_neg_eq_add, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hN0 _)] at h3
      linarith
    rw [e1] at l1
    have h4 := l1.trans (u1.trans (mul_le_mul_of_nonneg_left u2 hM0))
    linarith [show M * (ρ * (G + δ)) = ρ * M * G + δ * (ρ * M) by ring,
      show δ * (‖hh‖ + ρ * M) = δ * ‖hh‖ + δ * (ρ * M) by ring]
  have fin : N ^ p.toReal ≤ ρ * M * G := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hK : 0 ≤ ‖hh‖ + ρ * M := add_nonneg (norm_nonneg _) (mul_nonneg hρ hM0)
    have h5 := key (ε / (‖hh‖ + ρ * M + 1)) (by positivity)
    refine h5.trans (add_le_add le_rfl ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [hGeq] at fin
  have hNP : N ^ p.toReal = N * N ^ (p.toReal - 1) := by
    have : p.toReal = 1 + (p.toReal - 1) := by ring
    conv_lhs => rw [this, Real.rpow_add hpos, Real.rpow_one]
  rw [hNP] at fin
  have hpos' : 0 < N ^ (p.toReal - 1) := Real.rpow_pos_of_pos hpos _
  exact le_of_mul_le_mul_right fin hpos'

/-- The exponent conjugate to `p ∈ (2, ∞)` lies in `(1, 2)`. -/
theorem exists_conj_lt_two {p : ℝ≥0∞} (hp2 : 2 < p) (hp : p < ∞) :
    ∃ q : ℝ≥0∞, ENNReal.HolderConjugate p q ∧ 1 < q ∧ q < 2 := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp2
  have hPt2 : 2 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal (by norm_num) hp.ne).2 hp2
    simpa using this
  have hinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp1.le
  have hc : ENNReal.HolderConjugate p (1 - p⁻¹)⁻¹ := by
    rw [ENNReal.holderConjugate_iff, inv_inv]
    exact add_tsub_cancel_of_le hinv
  have hr := ENNReal.HolderConjugate.toReal (p := p) (q := (1 - p⁻¹)⁻¹) (by linarith)
  have hQ1 := hr.symm.lt
  have htop : (1 - p⁻¹)⁻¹ ≠ ∞ := fun h => by
    rw [h, ENNReal.toReal_top] at hQ1
    linarith
  have hQ2 : ((1 - p⁻¹)⁻¹).toReal < 2 := by
    have h1 := hr.sub_one_mul_conj
    by_contra hc2
    push Not at hc2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p.toReal - 1)
      (by linarith : (0 : ℝ) ≤ ((1 - p⁻¹)⁻¹).toReal - 2)]
  refine ⟨_, hc, ?_, ?_⟩
  · rw [← ENNReal.toReal_one] at hQ1
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mp hQ1
  · have h3 : ((1 - p⁻¹)⁻¹).toReal < (2 : ℝ≥0∞).toReal := by simpa using hQ2
    exact (ENNReal.toReal_lt_toReal htop (by norm_num)).mp h3

end Riesz

/-- **M. Riesz's theorem**: for every `1 < p < ∞` the Riesz projection onto the frequencies `≥ 0`
is bounded on trigonometric polynomials in the `L^p(𝕋)` norm. -/
theorem rieszTheorem : RieszTheorem := by
  intro p _ hp1 hp
  rcases lt_trichotomy p 2 with h | rfl | h
  · exact Riesz.rieszBound_of_lt_two hp1 h
  · exact ⟨1, rieszBound_two⟩
  · obtain ⟨q, hc, hq1, hq2⟩ := Riesz.exists_conj_lt_two h hp
    have : Fact (1 ≤ q) := ⟨hq1.le⟩
    obtain ⟨ρ, hρ⟩ := Riesz.rieszBound_of_lt_two hq1 hq2
    exact ⟨ρ, Riesz.rieszBound_of_conj hc h hp hρ⟩

end TorusBasis

#print axioms TorusBasis.rieszTheorem
