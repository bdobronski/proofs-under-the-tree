import Carleson.Classical.CarlesonOnTheRealLineBasic
import Carleson.TwoSidedCarleson.MainTheorem
import MaximalInequality.Martingales

/-!
# The Carleson operator on the line: a weak type bound for `1 < s < 2`

The starting point is `two_sided_metric_carleson` (project fpvandoorn/carleson, see
`Carleson/ORIGIN.md`), that is, `∫_G T f ≤ C_q |G|^{1/q'} |F|^{1/q}` for `|f| ≤ 𝟏_F`, `1 < q ≤ 2`.

* `T`: the Carleson operator with the truncated Hilbert kernel (`carlesonOperatorReal K`);
* `T_le_tsum`: countable subadditivity;
* `weak_T`: `∫_G T f ≤ C_s |G|^{1-1/s} ‖f‖_s` for all `f` and `G`, `1 < s < 2`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MaximalInequality

/-- The Carleson operator on the line with the kernel `K(x,y) = (1-|x-y|)_+ / (1 - e^{i(x-y)})`. -/
abbrev T : (ℝ → ℂ) → ℝ → ℝ≥0∞ := carlesonOperatorReal K

/-- The bound on sets, from the project Carleson. -/
theorem restricted_T {q : ℝ≥0} (hq : q ∈ Set.Ioc (1 : ℝ≥0) 2) {F G : Set ℝ} (hF : MeasurableSet F)
    (hG : MeasurableSet G) {f : ℝ → ℂ} (hf : Measurable f) (h : ∀ x, ‖f x‖ ≤ F.indicator 1 x) :
    ∫⁻ x in G, T f x ≤ (C10_0_1 4 q : ℝ≥0∞) * volume G ^ (1 - 1 / (q : ℝ)) *
      volume F ^ (1 / (q : ℝ)) := by
  have hqq : q.HolderConjugate (NNReal.conjExponent q) := NNReal.HolderConjugate.conjExponent hq.1
  have h1 := two_sided_metric_carleson (K := K) (a := 4) le_rfl hq hqq hF hG
    (fun r hr => Hilbert_strong_2_2 hr) hf h
  have e : ((NNReal.conjExponent q : ℝ≥0) : ℝ)⁻¹ = 1 - 1 / (q : ℝ) := by
    have h2 := (NNReal.holderConjugate_coe_iff.mpr hqq).inv_add_inv_eq_one
    rw [one_div]
    linarith
  rw [e, ← one_div] at h1
  exact (lintegral_mono fun x => carlesonOperatorReal_le_carlesonOperator f x).trans h1

/-- Countable subadditivity: `T f ≤ ∑_i T (f 𝟏_{E_i})` if the disjoint sets `E_i` cover the support. -/
theorem T_le_tsum {ι : Type*} [Countable ι] {E : ι → Set ℝ} (hE : ∀ i, MeasurableSet (E i))
    (hd : Pairwise (Function.onFun Disjoint E)) {f : ℝ → ℂ} (hc : ∀ x, f x ≠ 0 → ∃ i, x ∈ E i)
    (x : ℝ) : T f x ≤ ∑' i, T ((E i).indicator f) x := by
  refine iSup_le fun n => iSup_le fun r => iSup_le fun hr => iSup_le fun hr1 => ?_
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = {y | dist x y ∈ Set.Ioo r 1} := ⟨_, rfl⟩
  have hAm : MeasurableSet A := hA ▸ annulus_measurableSet
  let g : ℝ → ℂ := fun y => f y * K x y * Complex.exp (Complex.I * n * y)
  by_cases hg : IntegrableOn g A
  · have h1 : ∫ y in A, g y = ∑' i, ∫ y in A ∩ E i, g y := by
      have h2 : ∫ y in A, g y = ∫ y in ⋃ i, A ∩ E i, g y := by
        rw [← Set.inter_iUnion]
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := g) hAm Set.inter_subset_left
          fun y hy => ?_)
        have hy2 : f y = 0 := by
          by_contra h3
          obtain ⟨i, hi⟩ := hc y h3
          exact hy.2 ⟨hy.1, Set.mem_iUnion.mpr ⟨i, hi⟩⟩
        simp only [g, hy2, zero_mul]
      rw [h2]
      exact integral_iUnion (fun i => hAm.inter (hE i))
        (fun i j hij => (hd hij).mono Set.inter_subset_right Set.inter_subset_right)
        (hg.mono_set (Set.iUnion_subset fun i => Set.inter_subset_left))
    rw [← hA]
    change ‖∫ y in A, g y‖ₑ ≤ _
    rw [h1]
    refine (eNorm_tsum_le_tsum_eNorm).trans (tsum_le_tsum fun i => ?_)
    refine le_trans (le_of_eq ?_) (le_iSup_of_le n (le_iSup_of_le r (le_iSup_of_le hr
      (le_iSup_of_le hr1 le_rfl))))
    rw [← hA]
    congr 1
    rw [← setIntegral_indicator (hE i)]
    refine setIntegral_congr_fun hAm fun y _ => ?_
    by_cases hy : y ∈ E i <;> simp [g, hy]
  · rw [← hA]
    change ‖∫ y in A, g y‖ₑ ≤ _
    rw [integral_undef hg, eNorm_zero]
    exact zero_le

/-- `T f` is measurable for a bounded measurable function `f`. -/
theorem measurable_T_of_bounded {f : ℝ → ℂ} (hf : Measurable f) {b : ℝ} (hb : ∀ x, ‖f x‖ ≤ b) :
    Measurable (T f) := by
  refine carlesonOperatorReal_measurable hf.aestronglyMeasurable fun x => ?_
  exact Measure.integrableOn_of_bounded (M := b) (by simp) hf.aestronglyMeasurable
    (.of_forall hb)

/-- One layer `{a < |f| ≤ b}`. -/
theorem layer_T {q : ℝ≥0} (hq : q ∈ Set.Ioc (1 : ℝ≥0) 2) {G : Set ℝ} (hG : MeasurableSet G)
    {f : ℝ → ℂ} (hf : Measurable f) {b : ℝ} (hb : 0 < b) {F : Set ℝ} (hF : MeasurableSet F)
    (h : ∀ x ∈ F, ‖f x‖ ≤ b) :
    ∫⁻ x in G, T (F.indicator f) x ≤ ENNReal.ofReal b *
      ((C10_0_1 4 q : ℝ≥0∞) * volume G ^ (1 - 1 / (q : ℝ)) * volume F ^ (1 / (q : ℝ))) := by
  have h1 : ∀ x, T (F.indicator f) x =
      ENNReal.ofReal b * T (fun x => 1 / b * F.indicator f x) x := fun x =>
    carlesonOperatorReal_mul hb
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl (restricted_T hq hF hG ((hf.indicator hF).const_mul _) fun x => ?_)
  by_cases hx : x ∈ F
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_mul, norm_div, norm_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, one_div, Pi.one_apply]
    exact (inv_mul_le_iff₀ hb).mpr (by rw [mul_one]; exact h x hx)
  · simp [hx]

/-- Chebyshev's inequality in the form needed. -/
theorem cheb {s : ℝ} (hs : 0 < s) {f : ℝ → ℂ} (hf : Measurable f) {a : ℝ≥0∞} (ha0 : a ≠ 0)
    (hat : a ≠ ∞) : volume {x | a < ‖f x‖ₑ} ≤ (nrm s volume (fun x => ‖f x‖ₑ) / a) ^ s := by
  rw [ENNReal.div_rpow_of_nonneg _ _ hs.le, nrm_rpow hs]
  have ha : a ^ s ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) hat).ne'
  have ha' : a ^ s ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hs.le hat
  refine le_trans (measure_mono fun x hx => ?_)
    (meas_ge_le_lintegral_div (hf.eNorm.pow_const s).aemeasurable ha ha')
  exact ENNReal.rpow_le_rpow (le_of_lt hx) hs.le

theorem T_eq_zero {f : ℝ → ℂ} (h : f =ᵐ[volume] 0) (x : ℝ) : T f x = 0 := by
  refine le_antisymm (iSup_le fun n => iSup_le fun r => iSup_le fun hr => iSup_le fun hr1 => ?_)
    zero_le
  rw [integral_eq_zero_of_ae, eNorm_zero]
  refine ae_restrict_of_ae ?_
  filter_upwards [h] with y hy
  simp [hy]

theorem ofReal_two_zpow (j : ℤ) : ENNReal.ofReal ((2 : ℝ) ^ j) = (2 : ℝ≥0∞) ^ (j : ℝ) := by
  rw [← Real.rpow_intCast, ← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

/-- **Weak type bound**: `∫_G T f ≤ C |G|^{1-1/s} ‖f‖_s` for `1 < s < 2`. -/
theorem weak_T {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {f : ℝ → ℂ}, Measurable f → ∀ {G : Set ℝ}, MeasurableSet G → volume G ≠ ∞ →
      ∫⁻ x in G, T f x ≤ C * volume G ^ (1 - 1 / s) * nrm s volume fun x => ‖f x‖ₑ := by
  have hs0 : 0 < s := by linarith
  -- two exponents `q₀ < s < q₁`
  obtain ⟨q₀, hq₀⟩ : ∃ q : ℝ≥0, (q : ℝ) = (1 + s) / 2 := ⟨⟨(1 + s) / 2, by positivity⟩, rfl⟩
  have hq0m : q₀ ∈ Set.Ioc (1 : ℝ≥0) 2 := by
    constructor
    · rw [← NNReal.coe_lt_coe, hq₀, NNReal.coe_one]; linarith
    · rw [← NNReal.coe_le_coe, hq₀, NNReal.coe_ofNat]; linarith
  have hq1m : (2 : ℝ≥0) ∈ Set.Ioc (1 : ℝ≥0) 2 := ⟨by norm_num, le_rfl⟩
  have hq00 : (0 : ℝ) < q₀ := by rw [hq₀]; linarith
  obtain ⟨α, hα⟩ : ∃ α, α = s / q₀ - 1 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = 1 - s / 2 := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα, hq₀, sub_pos, lt_div_iff₀ (by linarith)]
    linarith
  have hβ0 : 0 < β := by rw [hβ]; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0∞, A = ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (-α)) ^ k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0∞, B = ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (-β)) ^ k := ⟨_, rfl⟩
  have hgeo : ∀ {γ : ℝ}, 0 < γ → ∑' k : ℕ, ((2 : ℝ≥0∞) ^ (-γ)) ^ k ≠ ∞ := by
    intro γ hγ
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ?_).ne'
    exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hAt : A ≠ ∞ := hA ▸ hgeo hα0
  have hBt : B ≠ ∞ := hB ▸ hgeo hβ0
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ≥0, c = C10_0_1 4 q₀ := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ≥0, c = C10_0_1 4 2 := ⟨_, rfl⟩
  refine ⟨2 * c₀ * A + 2 * c₁ * B + 1, by finiteness, fun {f} hf {G} hG hGt => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = nrm s volume fun x => ‖f x‖ₑ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = volume G := ⟨_, rfl⟩
  rw [← hN, ← hV]
  rcases eq_or_ne V 0 with hG0 | hG0
  · rw [setLIntegral_measure_zero _ _ (hV ▸ hG0)]
    exact zero_le
  have hVt : V ≠ ∞ := hV ▸ hGt
  have hGp : V ^ (1 - 1 / s) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hG0) hVt).ne'
  rcases eq_or_ne N ∞ with hNt | hNt
  · rw [hNt, ENNReal.mul_top (mul_ne_zero (by simp) hGp)]
    exact le_top
  rcases eq_or_ne N 0 with hN0 | hN0
  · have h1 : ∫⁻ x, ‖f x‖ₑ ^ s = 0 := by
      rw [← nrm_rpow hs0, ← hN, hN0, ENNReal.zero_rpow_of_pos hs0]
    rw [lintegral_eq_zero_iff (hf.eNorm.pow_const s)] at h1
    have h2 : f =ᵐ[volume] 0 := by
      filter_upwards [h1] with x hx
      simpa [hs0, hs0.not_gt] using hx
    simp only [T_eq_zero h2, lintegral_zero]
    exact zero_le
  -- the level `H = N V^{-1/s}`
  obtain ⟨H, hH⟩ : ∃ H, H = N * V ^ (-(1 / s)) := ⟨_, rfl⟩
  have hVs0 : V ^ (-(1 / s)) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hG0) hVt).ne'
  have hVst : V ^ (-(1 / s)) ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hG0 hVt
  have hH0 : H ≠ 0 := hH ▸ mul_ne_zero hN0 hVs0
  have hHt : H ≠ ∞ := hH ▸ ENNReal.mul_ne_top hNt hVst
  have hHV : H * V = V ^ (1 - 1 / s) * N := by
    rw [hH, mul_assoc]
    nth_rewrite 2 [← ENNReal.rpow_one V]
    rw [← ENNReal.rpow_add _ _ hG0 hVt, mul_comm]
    congr 2
    ring
  obtain ⟨h, hh⟩ : ∃ h, h = H.toReal := ⟨_, rfl⟩
  have hh0 : 0 < h := hh ▸ ENNReal.toReal_pos hH0 hHt
  have hhH : ENNReal.ofReal h = H := hh ▸ ENNReal.ofReal_toReal hHt
  let D : ℤ → ℝ≥0∞ := fun j => (2 : ℝ≥0∞) ^ (j : ℝ)
  have hD0 : ∀ j, D j ≠ 0 := fun j => (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have hDt : ∀ j, D j ≠ ∞ := fun j => ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num)
  have hhD : ∀ j : ℤ, ENNReal.ofReal (h * 2 ^ j) = H * D j := fun j => by
    rw [ENNReal.ofReal_mul hh0.le, hhH, ofReal_two_zpow]
  let E : ℤ → Set ℝ := fun j => {x | h * 2 ^ j < ‖f x‖ ∧ ‖f x‖ ≤ h * 2 ^ (j + 1)}
  have hE : ∀ j, MeasurableSet (E j) := fun j =>
    (measurableSet_lt measurable_const hf.norm).inter (measurableSet_le hf.norm measurable_const)
  have hlt : ∀ {i j : ℤ}, i < j → Disjoint (E i) (E j) := fun {i j} hij => by
    refine Set.disjoint_left.mpr fun x h1 h2 => ?_
    have h3 : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := zpow_le_zpow_right₀ one_le_two hij
    exact absurd (h1.2.trans (mul_le_mul_of_nonneg_left h3 hh0.le)) (not_le.mpr h2.1)
  have hd : Pairwise (Function.onFun Disjoint E) := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact hlt h1
    · exact (hlt h1).symm
  have hcov : ∀ x, f x ≠ 0 → ∃ j, x ∈ E j := fun x hx => by
    obtain ⟨j, hj1, hj2⟩ := exists_mem_Ioc_zpow (div_pos (norm_pos_iff.mpr hx) hh0) one_lt_two
    refine ⟨j, ?_, ?_⟩
    · rwa [lt_div_iff₀ hh0, mul_comm] at hj1
    · rwa [div_le_iff₀ hh0, mul_comm] at hj2
  -- measure of a layer
  have hvol : ∀ j, volume (E j) ≤ V * D j ^ (-s) := fun j => by
    refine le_trans (measure_mono fun x hx => ?_)
      ((cheb hs0 hf (mul_ne_zero hH0 (hD0 j)) (ENNReal.mul_ne_top hHt (hDt j))).trans (le_of_eq ?_))
    · change H * D j < ‖f x‖ₑ
      rw [← hhD, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hx.1
    · rw [← hN]
      have e : N / (H * D j) = V ^ (1 / s) * (D j)⁻¹ := by
        rw [hH, div_eq_mul_inv, ENNReal.mul_inv (.inl (mul_ne_zero hN0 hVs0))
          (.inl (ENNReal.mul_ne_top hNt hVst)), ENNReal.mul_inv (.inl hN0) (.inl hNt),
          ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hN0 hNt, one_mul, ← ENNReal.rpow_neg,
          neg_neg]
      rw [e, ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne',
        ENNReal.rpow_one, ENNReal.inv_rpow, ENNReal.rpow_neg]
  -- contribution of one layer
  have hlay : ∀ {q : ℝ≥0}, q ∈ Set.Ioc (1 : ℝ≥0) 2 → ∀ j,
      ∫⁻ x in G, T ((E j).indicator f) x ≤
        2 * (C10_0_1 4 q : ℝ≥0∞) * D j ^ (1 - s / q) * (H * V) := by
    intro q hq j
    have hq0 : (0 : ℝ) < q := by
      have := hq.1
      exact_mod_cast zero_lt_one.trans this
    refine (layer_T hq hG hf (b := h * 2 ^ (j + 1)) (by positivity) (hE j)
      fun x hx => hx.2).trans ?_
    have e1 : ENNReal.ofReal (h * 2 ^ (j + 1)) = H * (2 * D j) := by
      rw [zpow_add_one₀ two_ne_zero, mul_comm ((2 : ℝ) ^ j), ENNReal.ofReal_mul hh0.le, hhH,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ofReal_two_zpow]
    have e2 : volume (E j) ^ (1 / (q : ℝ)) ≤ V ^ (1 / (q : ℝ)) * D j ^ (-(s / q)) := by
      refine (ENNReal.rpow_le_rpow (hvol j) (by positivity)).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
      congr 2
      ring
    have e3 : V ^ (1 - 1 / (q : ℝ)) * V ^ (1 / (q : ℝ)) = V := by
      rw [← ENNReal.rpow_add _ _ hG0 hVt, sub_add_cancel, ENNReal.rpow_one]
    have e4 : D j * D j ^ (-(s / q)) = D j ^ (1 - s / q) := by
      nth_rewrite 1 [← ENNReal.rpow_one (D j)]
      rw [← ENNReal.rpow_add _ _ (hD0 j) (hDt j), sub_eq_add_neg]
    rw [e1, ← hV]
    calc _ ≤ H * (2 * D j) * ((C10_0_1 4 q : ℝ≥0∞) * V ^ (1 - 1 / (q : ℝ)) *
          (V ^ (1 / (q : ℝ)) * D j ^ (-(s / q)))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl e2)
      _ = 2 * (C10_0_1 4 q : ℝ≥0∞) * (D j * D j ^ (-(s / q))) *
          (H * (V ^ (1 - 1 / (q : ℝ)) * V ^ (1 / (q : ℝ)))) := by ring
      _ = _ := by rw [e3, e4]
  have hDpow : ∀ (γ : ℝ) (k : ℕ), D k ^ (-γ) = ((2 : ℝ≥0∞) ^ (-γ)) ^ k := fun γ k => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have hpos : ∀ k : ℕ, ∫⁻ x in G, T ((E k).indicator f) x ≤
      2 * c₀ * ((2 : ℝ≥0∞) ^ (-α)) ^ k * (H * V) := fun k => by
    rw [hc₀, ← hDpow]
    refine (hlay hq0m k).trans (le_of_eq ?_)
    rw [hα, neg_sub]
  have hneg : ∀ k : ℕ, ∫⁻ x in G, T ((E (-(k + 1 : ℤ))).indicator f) x ≤
      2 * c₁ * ((2 : ℝ≥0∞) ^ (-β)) ^ k * (H * V) := fun k => by
    rw [hc₁]
    refine (hlay hq1m _).trans (mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl)
    rw [← hDpow]
    change ((2 : ℝ≥0∞) ^ ((-(k + 1 : ℤ) : ℤ) : ℝ)) ^ _ ≤ ((2 : ℝ≥0∞) ^ ((k : ℤ) : ℝ)) ^ _
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [hβ]
    push_cast
    nlinarith
  have hTm : ∀ j, Measurable (T ((E j).indicator f)) := fun j => by
    refine measurable_T_of_bounded (hf.indicator (hE j)) (b := h * 2 ^ (j + 1)) fun x => ?_
    by_cases hx : x ∈ E j
    · rw [Set.indicator_of_mem hx]
      exact hx.2
    · rw [Set.indicator_of_notMem hx, norm_zero]
      positivity
  calc ∫⁻ x in G, T f x ≤ ∫⁻ x in G, ∑' j, T ((E j).indicator f) x :=
        lintegral_mono fun x => T_le_tsum hE hd hcov x
    _ = ∑' j, ∫⁻ x in G, T ((E j).indicator f) x := lintegral_tsum fun j => (hTm j).aemeasurable
    _ = (∑' k : ℕ, ∫⁻ x in G, T ((E k).indicator f) x) +
        ∑' k : ℕ, ∫⁻ x in G, T ((E (-(k + 1 : ℤ))).indicator f) x :=
        tsum_of_nat_of_neg_add_one (f := fun j : ℤ => ∫⁻ x in G, T ((E j).indicator f) x)
          CompleteLattice.summable CompleteLattice.summable
    _ ≤ (∑' k : ℕ, 2 * c₀ * ((2 : ℝ≥0∞) ^ (-α)) ^ k * (H * V)) +
        ∑' k : ℕ, 2 * c₁ * ((2 : ℝ≥0∞) ^ (-β)) ^ k * (H * V) :=
        add_le_add (tsum_le_tsum hpos) (tsum_le_tsum hneg)
    _ = (2 * c₀ * A + 2 * c₁ * B) * (H * V) := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_left, ← hA, ← hB]
        ring
    _ ≤ _ := by
        rw [hHV, ← mul_assoc]
        exact mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl

end MaximalInequality

#print axioms MaximalInequality.restricted_T
#print axioms MaximalInequality.T_le_tsum
#print axioms MaximalInequality.weak_T
