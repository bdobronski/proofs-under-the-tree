import Carleson.ToMathlib.HardyLittlewood
import MaximalInequality.Dyadic
import MaximalInequality.Oscillation

/-!
# The Carleson operator on the line in `L^P`, `1 < P < ∞`

`strong_T`: `‖T f(· + a)‖_{L^P[0,1)} ≤ C ‖f‖_{L^P(ℝ)}` for `f` supported in `(-1, 8)` and every `a`.

Proof: `s = (1 + min(P,2))/2`, so `1 < s < 2` and `s < P`. The weak type bound `weak_T` and `osc_T`
bound the oscillation of `T f` on a dyadic interval `Q` by `C |Q| inf_Q M_s f`, and `dyadic_sharp` and
the Hardy–Littlewood maximal theorem (from the project Carleson) give the bound in `L^P`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MaximalInequality

/-- The uncentered maximal function `M_s f`. -/
def Mx (s : ℝ) (f : ℝ → ℂ) : ℝ → ℝ≥0∞ := globalMaximalFunction volume s f

theorem measurable_Mx (s : ℝ) (f : ℝ → ℂ) : Measurable (Mx s f) := measurable_maximalFunction

theorem vol_ball (z : ℝ) {ρ : ℝ} : volume (Metric.ball z ρ) = ENNReal.ofReal (2 * ρ) :=
  Real.volume_ball z ρ

/-- The average of `|f|^s` over a ball containing `x`. -/
theorem lintegral_rpow_ball_le {s : ℝ} (hs : 0 < s) (f : ℝ → ℂ) {x z ρ : ℝ}
    (hx : x ∈ Metric.ball z ρ) :
    ∫⁻ y in Metric.ball z ρ, ‖f y‖ₑ ^ s ≤ ENNReal.ofReal (2 * ρ) * Mx s f x ^ s := by
  have h1 : (⨍⁻ y in Metric.ball z ρ, ‖f y‖ₑ ^ s) ^ s⁻¹ ≤ Mx s f x := by
    refine le_iSup₂_of_le (z, ρ) trivial ?_
    rw [Set.indicator_of_mem hx]
  have h2 : ⨍⁻ y in Metric.ball z ρ, ‖f y‖ₑ ^ s ≤ Mx s f x ^ s := by
    have := ENNReal.rpow_le_rpow h1 hs.le
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one] at this
  have h3 := measure_mul_setLAverage (μ := (volume : Measure ℝ)) (fun y => ‖f y‖ₑ ^ s)
    (s := Metric.ball z ρ) (by rw [vol_ball]; exact ENNReal.ofReal_ne_top)
  rw [← h3, vol_ball]
  exact mul_le_mul' le_rfl h2

/-- Hölder's inequality on a set of finite measure: `∫_B |f| ≤ |B|^{1-1/s} (∫_B |f|^s)^{1/s}`. -/
theorem holder_set {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : ℝ} (hs : 1 < s)
    {F : α → ℝ≥0∞} (hF : AEMeasurable F μ) :
    ∫⁻ y, F y ∂μ ≤ μ Set.univ ^ (1 - 1 / s) * nrm s μ F := by
  have hc : s.HolderConjugate (s / (s - 1)) := Real.HolderConjugate.conjExponent hs
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hF (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one] at h
  have e : 1 / (s / (s - 1)) = 1 - 1 / s := by
    have : s ≠ 0 := by linarith
    field_simp
  rw [e] at h
  rw [mul_comm]
  exact h

theorem lintegral_ball_le {s : ℝ} (hs : 1 < s) {f : ℝ → ℂ} (hf : Measurable f) {x z ρ : ℝ}
    (hρ : 0 < ρ) (hx : x ∈ Metric.ball z ρ) :
    ∫⁻ y in Metric.ball z ρ, ‖f y‖ₑ ≤ ENNReal.ofReal (2 * ρ) * Mx s f x := by
  have hs0 : 0 < s := by linarith
  obtain ⟨V, hV⟩ : ∃ V, V = ENNReal.ofReal (2 * ρ) := ⟨_, rfl⟩
  have hV0 : V ≠ 0 := hV ▸ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hVt : V ≠ ∞ := hV ▸ ENNReal.ofReal_ne_top
  refine (holder_set hs hf.eNorm.aemeasurable).trans ?_
  rw [Measure.restrict_apply_univ, vol_ball, ← hV]
  have h1 : nrm s (volume.restrict (Metric.ball z ρ)) (fun y => ‖f y‖ₑ) ≤ V ^ (1 / s) * Mx s f x := by
    refine (ENNReal.rpow_le_rpow (lintegral_rpow_ball_le hs0 f hx) (by positivity)).trans ?_
    rw [← hV, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
  refine (mul_le_mul' le_rfl h1).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.rpow_add _ _ hV0 hVt, sub_add_cancel, ENNReal.rpow_one]

/-- `‖M_s f‖_P ≤ C ‖f‖_P` for `0 < s < P`. -/
theorem maximal_strong {s P : ℝ} (hs : 0 < s) (hsP : s < P) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {f : ℝ → ℂ}, Measurable f → nrm P volume (fun x => ‖f x‖ₑ) ≠ ∞ →
      nrm P volume (Mx s f) ≤ C * nrm P volume fun x => ‖f x‖ₑ := by
  have hP : 0 < P := hs.trans hsP
  obtain ⟨s', hs'⟩ : ∃ q : ℝ≥0, (q : ℝ) = s := ⟨⟨s, hs.le⟩, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ q : ℝ≥0, (q : ℝ) = P := ⟨⟨P, hP.le⟩, rfl⟩
  have h1 : 0 < s' := by rw [← NNReal.coe_pos, hs']; exact hs
  have h2 : s' < P' := by rw [← NNReal.coe_lt_coe, hs', hP']; exact hsP
  have hp0 : (P' : ℝ≥0∞) ≠ 0 := by exact_mod_cast (h1.trans h2).ne'
  have hpt : (P' : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hpr : (P' : ℝ≥0∞).toReal = P := by rw [ENNReal.coe_toReal, hP']
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, HasStrongType (fun f : ℝ → ℂ => maximalFunction (volume : Measure ℝ)
      Set.univ (fun i : ℝ × ℝ => i.1) (fun i : ℝ × ℝ => i.2) s' f) P' P' volume volume c :=
    ⟨_, hasStrongType_maximalFunction h1 h2⟩
  refine ⟨c, ENNReal.coe_ne_top, fun {f} hf hfin => ?_⟩
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hL : MemLp f P' volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero hp0, eLpNorm_eq_nrm hp0 hpt hfm, hpr]
    exact hfin.lt_top
  have h3 := (hc f hL).2
  rw [eLpNorm_eq_nrm hp0 hpt measurable_maximalFunction.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hpt hfm, hpr, hs'] at h3
  simp only [eNorm_eq_self] at h3
  exact h3

/-- The integral of a translated function over a dyadic interval. -/
theorem lintegral_dyad_shift (g : ℝ → ℝ≥0∞) (a : ℝ) (n : ℕ) (j : ℤ) :
    ∫⁻ y in dyad n j, g (y + a) ∂vol1 ≤
      ∫⁻ y in Set.Ico (j / 2 ^ n + a) (j / 2 ^ n + a + 1 / 2 ^ n), g y := by
  have h1 : ∫⁻ y in dyad n j, g (y + a) ∂vol1 ≤ ∫⁻ y in dyad n j, g (y + a) := by
    refine lintegral_mono' ?_ le_rfl
    exact Measure.restrict_mono_measure Measure.restrict_le_self _
  refine h1.trans (le_of_eq ?_)
  have e : dyad n j = (fun y => y + a) ⁻¹'
      Set.Ico (j / 2 ^ n + a) (j / 2 ^ n + a + 1 / 2 ^ n) := by
    ext y
    rw [mem_dyad_iff, Set.mem_preimage, Set.mem_Ico, add_div]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  rw [e]
  exact (measurePreserving_add_right volume a).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight a) g _

/-- The integral of a translated function over `[0,1)`. -/
theorem lintegral_vol1_shift (g : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ y, g (y + a) ∂vol1 = ∫⁻ y in Set.Ico a (a + 1), g y := by
  have e : Set.Ico (0 : ℝ) 1 = (fun y => y + a) ⁻¹' Set.Ico a (a + 1) := by
    ext y
    rw [Set.mem_preimage, Set.mem_Ico, Set.mem_Ico]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  rw [vol1, e]
  exact (measurePreserving_add_right volume a).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight a) g _

/-- Comparison of norms on a set of finite measure, `s < P`. -/
theorem nrm_le_nrm {α : Type*} [MeasurableSpace α] {μ : Measure α} {s P : ℝ} (hs : 0 < s)
    (hsP : s < P) {F : α → ℝ≥0∞} (hF : AEMeasurable F μ) :
    nrm s μ F ≤ μ Set.univ ^ (1 / s - 1 / P) * nrm P μ F := by
  have hP : 0 < P := hs.trans hsP
  have h1 := holder_set (μ := μ) (s := P / s) ((one_lt_div hs).mpr hsP) (hF.pow_const s)
  have e : ∀ x, (F x ^ s) ^ (P / s) = F x ^ P := fun x => by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs.ne']
  simp only [nrm, e] at h1
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, nrm]
  congr 2 <;> field_simp

/-- `T f` is measurable if `f ∈ L^P` is supported in `(-1, 8)`. -/
theorem measurable_T_of_supp {P : ℝ} (hP1 : 1 < P) {f : ℝ → ℂ} (hf : Measurable f)
    (hfin : nrm P volume (fun x => ‖f x‖ₑ) ≠ ∞) (hsupp : ∀ x, f x ≠ 0 → x ∈ Set.Ioo (-1 : ℝ) 8) :
    Integrable f ∧ Measurable (T f) := by
  have hP0 : 0 < P := by linarith
  have hint : Integrable f := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    have h1 : ∫⁻ x, ‖f x‖ₑ = ∫⁻ x in Set.Ioo (-1 : ℝ) 8, ‖f x‖ₑ := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 8
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, show f x = 0 from not_not.mp fun h => hx (hsupp x h),
          eNorm_zero]
    rw [hasFiniteIntegral_iff_eNorm, h1]
    refine (holder_set hP1 hf.eNorm.aemeasurable).trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · refine ENNReal.rpow_lt_top_of_nonneg ?_ (measure_ne_top _ _)
      have : 1 / P ≤ 1 := by rw [div_le_one hP0]; exact hP1.le
      linarith
    · refine lt_of_le_of_lt (ENNReal.rpow_le_rpow ?_ (by positivity)) hfin.lt_top
      exact setLIntegral_le_lintegral _ _
  exact ⟨hint, carlesonOperatorReal_measurable hf.aestronglyMeasurable fun x => hint.integrableOn⟩

/-- **Strong type bound on the line** for every `1 < P < ∞`. -/
theorem strong_T {P : ℝ} (hP1 : 1 < P) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {f : ℝ → ℂ}, Measurable f →
    nrm P volume (fun x => ‖f x‖ₑ) ≠ ∞ → (∀ x, f x ≠ 0 → x ∈ Set.Ioo (-1 : ℝ) 8) → ∀ a : ℝ,
      nrm P vol1 (fun x => T f (x + a)) ≤ C * nrm P volume fun x => ‖f x‖ₑ := by
  have hP0 : 0 < P := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (1 + min P 2) / 2 := ⟨_, rfl⟩
  have hs1 : 1 < s := by rw [hs]; have : 1 < min P 2 := lt_min hP1 one_lt_two; linarith
  have hs2 : s < 2 := by rw [hs]; have := min_le_right P 2; linarith
  have hsP : s < P := by rw [hs]; have := min_le_left P 2; linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨Cw, hCw, hweak⟩ := weak_T hs1 hs2
  obtain ⟨CM, hCM, hmax⟩ := maximal_strong hs0 hsP
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ≥0∞, c = ENNReal.ofReal (2 ^ P * (P / (P - 1))) := ⟨_, rfl⟩
  have hc₂t : c₂ ≠ ∞ := hc₂ ▸ ENNReal.ofReal_ne_top
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0∞, B = 6 * Cw + 2 ^ 12 := ⟨_, rfl⟩
  have hBt : B ≠ ∞ := by rw [hB]; finiteness
  refine ⟨c₂ * (4 * (B * CM) + Cw * 9), by finiteness, fun {f} hf hfin hsupp a => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = nrm P volume fun x => ‖f x‖ₑ := ⟨_, rfl⟩
  rw [← hN] at hfin ⊢
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = Set.Ioo (-1 : ℝ) 8 := ⟨_, rfl⟩
  have hSm : MeasurableSet S := hS ▸ measurableSet_Ioo
  have hSv : volume S = 9 := by
    rw [hS, Real.volume_Ioo, show (8 : ℝ) - -1 = 9 by norm_num, ENNReal.ofReal_ofNat]
  have hrestr : ∀ {t : ℝ}, 0 < t → ∫⁻ x, ‖f x‖ₑ ^ t = ∫⁻ x in S, ‖f x‖ₑ ^ t := fun {t} ht => by
    rw [← lintegral_indicator hSm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
    · have : f x = 0 := by
        by_contra h
        exact hx (hS ▸ hsupp x h)
      rw [Set.indicator_of_notMem hx, this, eNorm_zero, ENNReal.zero_rpow_of_pos ht]
  have hnS : ∀ {t : ℝ}, 0 < t → nrm t volume (fun x => ‖f x‖ₑ) =
      nrm t (volume.restrict S) fun x => ‖f x‖ₑ := fun {t} ht => by
    rw [nrm, hrestr ht, nrm]
  have h9 : ∀ {t : ℝ}, 0 < t → t ≤ 1 → (9 : ℝ≥0∞) ^ t ≤ 9 := fun {t} _ ht => by
    nth_rewrite 2 [← ENNReal.rpow_one 9]
    exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ht
  -- `‖f‖_s ≤ 9 ‖f‖_P`
  have hns : nrm s volume (fun x => ‖f x‖ₑ) ≤ 9 * N := by
    rw [hnS hs0, hN, hnS hP0]
    refine (nrm_le_nrm hs0 hsP hf.eNorm.aemeasurable).trans (mul_le_mul' ?_ le_rfl)
    rw [Measure.restrict_apply_univ, hSv]
    refine h9 (sub_pos.mpr (one_div_lt_one_div_of_lt hs0 hsP)) ?_
    have h1 : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs1.le
    have h2 : 0 < 1 / P := by positivity
    linarith
  obtain ⟨hint, hTm⟩ := measurable_T_of_supp hP1 hf (hN ▸ hfin) hsupp
  have hli : LocallyIntegrable f := hint.locallyIntegrable
  have hum : Measurable fun x => T f (x + a) := hTm.comp (measurable_add_const a)
  have hMm : Measurable fun x => Mx s f (x + a) := (measurable_Mx s f).comp (measurable_add_const a)
  have hI : ∫⁻ x, T f (x + a) ∂vol1 ≤ Cw * 9 * N := by
    rw [lintegral_vol1_shift]
    refine (hweak hf measurableSet_Ico (by simp)).trans ?_
    rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one, mul_assoc]
    exact mul_le_mul' le_rfl hns
  have hIt : ∫⁻ x, T f (x + a) ∂vol1 ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hI
  -- oscillation
  have hosc : ∀ (n : ℕ) (j : ℤ), 0 ≤ j → j < 2 ^ n → ∃ (κ : ℝ≥0∞) (e : ℝ → ℝ≥0∞), Measurable e ∧
      (∀ x ∈ dyad n j, T f (x + a) ≤ κ + e x ∧ κ ≤ T f (x + a) + e x) ∧
      ∀ x ∈ dyad n j, ∫⁻ y in dyad n j, e y ∂vol1 ≤
        ENNReal.ofReal (1 / 2 ^ n) * (B * Mx s f (x + a)) := by
    intro n j _ _
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 2 ^ n := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = j / 2 ^ n + a := ⟨_, rfl⟩
    have hδ0 : 0 < δ := hδ ▸ by positivity
    have hxz : ∀ x ∈ dyad n j, |x + a - z| < δ := fun x hx => by
      rw [mem_dyad_iff, add_div, ← hδ] at hx
      rw [abs_lt, hz]
      constructor <;> linarith [hx.1, hx.2]
    have hxb : ∀ x ∈ dyad n j, ∀ ρ, δ ≤ ρ → x + a ∈ Metric.ball z ρ := fun x hx ρ hρ => by
      rw [Metric.mem_ball, Real.dist_eq]
      exact (hxz x hx).trans_le hρ
    obtain ⟨W, hW⟩ : ∃ W : ℝ≥0∞, W = ⨆ (ρ : ℝ) (_ : δ ≤ ρ),
        (∫⁻ y in Metric.ball z ρ, ‖f y‖ₑ) / ENNReal.ofReal (2 * ρ) := ⟨_, rfl⟩
    have hW1 : ∀ ρ, δ ≤ ρ → ∫⁻ y in Metric.ball z ρ, ‖f y‖ₑ ≤ ENNReal.ofReal (2 * ρ) * W := by
      intro ρ hρ
      have h1 : (∫⁻ y in Metric.ball z ρ, ‖f y‖ₑ) / ENNReal.ofReal (2 * ρ) ≤ W := by
        rw [hW]
        exact le_iSup₂_of_le ρ hρ le_rfl
      have h2 : ENNReal.ofReal (2 * ρ) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      rw [mul_comm]
      exact (ENNReal.div_le_iff_le_mul (.inl h2) (.inl ENNReal.ofReal_ne_top)).mp h1
    have hW2 : ∀ x ∈ dyad n j, W ≤ Mx s f (x + a) := fun x hx => by
      rw [hW]
      refine iSup₂_le fun ρ hρ => ENNReal.div_le_of_le_mul ?_
      rw [mul_comm]
      exact lintegral_ball_le hs1 hf (hδ0.trans_le hρ) (hxb x hx ρ hρ)
    obtain ⟨κ, hκ⟩ := osc_T hf hli hδ0 hW1
    obtain ⟨f₁, hf₁⟩ : ∃ g, g = (Metric.ball z (3 * δ)).indicator f := ⟨_, rfl⟩
    rw [← hf₁] at hκ
    have hBm : MeasurableSet (Metric.ball z (3 * δ)) := Metric.isOpen_ball.measurableSet
    have hm1 : Measurable f₁ := hf₁ ▸ hf.indicator hBm
    have hT1 : Measurable (T f₁) := carlesonOperatorReal_measurable hm1.aestronglyMeasurable
      fun x => (hf₁ ▸ hint.indicator hBm).integrableOn
    refine ⟨κ, fun x => T f₁ (x + a) + 2 ^ 12 * W,
      (hT1.comp (measurable_add_const a)).add measurable_const,
      fun x hx => hκ (x + a) (hxz x hx).le, fun x hx => ?_⟩
    obtain ⟨V, hV⟩ : ∃ V, V = ENNReal.ofReal δ := ⟨_, rfl⟩
    have hV0 : V ≠ 0 := hV ▸ (ENNReal.ofReal_pos.mpr hδ0).ne'
    have hVt : V ≠ ∞ := hV ▸ ENNReal.ofReal_ne_top
    have hvol : volume (Set.Ico z (z + δ)) = V := by
      rw [Real.volume_Ico, add_sub_cancel_left, hV]
    have hn1 : nrm s volume (fun y => ‖f₁ y‖ₑ) ≤ 6 * V ^ (1 / s) * Mx s f (x + a) := by
      have h1 : ∫⁻ y, ‖f₁ y‖ₑ ^ s = ∫⁻ y in Metric.ball z (3 * δ), ‖f y‖ₑ ^ s := by
        rw [← lintegral_indicator hBm]
        refine lintegral_congr fun y => ?_
        rw [hf₁]
        by_cases hy : y ∈ Metric.ball z (3 * δ)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, eNorm_zero,
            ENNReal.zero_rpow_of_pos hs0]
      rw [nrm, h1]
      refine (ENNReal.rpow_le_rpow (lintegral_rpow_ball_le hs0 f (hxb x hx (3 * δ) (by linarith)))
        (by positivity)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
      refine mul_le_mul' ?_ le_rfl
      rw [show 2 * (3 * δ) = 6 * δ by ring, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ← hV, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      refine mul_le_mul' ?_ le_rfl
      have h6 := ENNReal.rpow_le_rpow_of_exponent_le (x := 6) (by norm_num)
        ((div_le_one hs0).mpr hs1.le)
      rwa [ENNReal.rpow_one] at h6
    calc ∫⁻ y in dyad n j, (T f₁ (y + a) + 2 ^ 12 * W) ∂vol1
        ≤ ∫⁻ y in Set.Ico z (z + δ), (T f₁ y + 2 ^ 12 * W) := by
          have := lintegral_dyad_shift (fun y => T f₁ y + 2 ^ 12 * W) a n j
          rwa [← hz, ← hδ] at this
      _ = (∫⁻ y in Set.Ico z (z + δ), T f₁ y) + 2 ^ 12 * W * V := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol]
      _ ≤ Cw * V ^ (1 - 1 / s) * (6 * V ^ (1 / s) * Mx s f (x + a)) +
          2 ^ 12 * Mx s f (x + a) * V := by
          refine add_le_add ?_ (mul_le_mul' (mul_le_mul' le_rfl (hW2 x hx)) le_rfl)
          have h1 := hweak hm1 (G := Set.Ico z (z + δ)) measurableSet_Ico (by rw [hvol]; exact hVt)
          rw [hvol] at h1
          exact h1.trans (mul_le_mul' le_rfl hn1)
      _ = (V ^ (1 - 1 / s) * V ^ (1 / s)) * (6 * Cw * Mx s f (x + a)) +
          V * (2 ^ 12 * Mx s f (x + a)) := by ring
      _ = _ := by
          rw [← ENNReal.rpow_add _ _ hV0 hVt, sub_add_cancel, ENNReal.rpow_one, hB, ← hδ, ← hV]
          ring
  have h := dyadic_sharp hum (hMm.const_mul B) hIt hosc hP1
  rw [← hc₂] at h
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  refine (nrm_add_le hP1.le ((hMm.const_mul B).const_mul 4).aemeasurable aemeasurable_const).trans ?_
  have e1 : nrm P vol1 (fun _ => ∫⁻ y, T f (y + a) ∂vol1) = ∫⁻ y, T f (y + a) ∂vol1 := by
    rw [nrm, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
      mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
  have e2 : nrm P vol1 (fun x => Mx s f (x + a)) ≤ CM * N := by
    refine le_trans (nrm_le_of_lintegral_le hP0 ?_) (hN ▸ hmax hf (hN ▸ hfin))
    rw [lintegral_vol1_shift (fun x => Mx s f x ^ P) a]
    exact setLIntegral_le_lintegral _ _
  rw [e1, nrm_const_mul hP0 _ (hMm.const_mul B).aemeasurable, nrm_const_mul hP0 _ hMm.aemeasurable]
  calc _ ≤ 4 * (B * (CM * N)) + Cw * 9 * N :=
        add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl e2)) hI
    _ = _ := by ring

end MaximalInequality

#print axioms MaximalInequality.strong_T
