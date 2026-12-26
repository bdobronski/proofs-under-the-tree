import Carleson.Classical.ControlApproximationEffectBasic
import MaximalInequality.Basic
import MaximalInequality.StrongType

/-!
# The Carleson–Hunt theorem on the circle

`carlesonHunt : CarlesonHunt`: `‖sup_n |S_n f|‖_p ≤ C_p ‖f‖_p` on `𝕋 = ℝ/ℤ` for every `1 < p < ∞`,
without hypotheses.

Proof: on `(0, 2π]` the partial sums are bounded by `T g + T \bar g + ‖g‖_1`
(`partialFourierSum_bound`, project Carleson), and `T` is bounded on `L^P` (`strong_T`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MaximalInequality

local instance factTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The isomorphism `ℝ/2πℤ ≃ ℝ/ℤ`. -/
def scal : AddCircle (2 * Real.pi) → UnitAddCircle :=
  AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero

theorem measurePreserving_scal :
    MeasurePreserving scal AddCircle.haarAddCircle AddCircle.haarAddCircle :=
  AddCircle.measurePreserving_equivAddCircle

/-- The integral over `(0, 2π]` and the integral over the circle. -/
theorem lintegral_scal {G : UnitAddCircle → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), G (scal t) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ x, G x ∂AddCircle.haarAddCircle := by
  have h := AddCircle.lintegral_preimage (2 * Real.pi) 0 fun x => G (scal x)
  rw [zero_add] at h
  rw [h, AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure, smul_eq_mul,
    measurePreserving_scal.lintegral_comp hG]

/-- The partial sums in both scalings. -/
theorem circleSum_scal (f : UnitAddCircle → ℂ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi)) :
    circleSum f n (scal t) = partialFourierSum n (fun t : ℝ => f (scal t)) t := by
  rw [← partialFourierSum'_eq_partialFourierSum_apply n (fun x => f (scal x)) ht]
  simp only [circleSum, partialFourierSum', FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : AddCircle.fourierCoeff (fun x => f (scal x)) k = AddCircle.fourierCoeff f k :=
    fourierCoeff_comp_equivAddCircle
  have h2 : AddCircle.fourier k (scal t) = AddCircle.fourier k (t : AddCircle (2 * Real.pi)) :=
    fourier_comp_equivAddCircle
  rw [h1, h2]

/-- The bound for `T` on `(0, 2π]` for a periodic function. -/
theorem periodic_T {P : ℝ} (hP1 : 1 < P) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {g : ℝ → ℂ}, Measurable g →
    Function.Periodic g (2 * Real.pi) →
    nrm P (volume.restrict (Set.Ioc 0 (2 * Real.pi))) (fun x => ‖g x‖ₑ) ≠ ∞ →
      AEMeasurable (T g) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) ∧
      nrm P (volume.restrict (Set.Ioc 0 (2 * Real.pi))) (T g) ≤
        C * nrm P (volume.restrict (Set.Ioc 0 (2 * Real.pi))) fun x => ‖g x‖ₑ := by
  have hP0 : 0 < P := by linarith
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  obtain ⟨C, hC, hT⟩ := strong_T hP1
  refine ⟨7 * (C * 3), by finiteness, fun {g} hg hper hfin => ?_⟩
  obtain ⟨I, hI⟩ : ∃ I : Set ℝ, I = Set.Ioc 0 (2 * Real.pi) := ⟨_, rfl⟩
  rw [← hI] at hfin ⊢
  obtain ⟨N, hN⟩ : ∃ N, N = nrm P (volume.restrict I) fun x => ‖g x‖ₑ := ⟨_, rfl⟩
  rw [← hN] at hfin ⊢
  obtain ⟨g₁, hg₁⟩ : ∃ h, h = (Set.Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1)).indicator g := ⟨_, rfl⟩
  have hm1 : Measurable g₁ := hg₁ ▸ hg.indicator measurableSet_Ioo
  have hTg : ∀ x ∈ I, T g x = T g₁ x := fun x hx => by
    rw [hI] at hx
    rw [hg₁]
    exact carlesonOperatorReal_eq_of_restrict_interval ⟨hx.1.le, hx.2⟩
  have hsupp : ∀ x, g₁ x ≠ 0 → x ∈ Set.Ioo (-1 : ℝ) 8 := fun x hx => by
    have h1 : x ∈ Set.Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1) := by
      by_contra h
      exact hx (by rw [hg₁, Set.indicator_of_notMem h])
    constructor <;> linarith [h1.1, h1.2]
  -- three periods
  have hNp : N ^ P = ∫⁻ x in I, ‖g x‖ₑ ^ P := by rw [hN, nrm_rpow hP0]
  have hper' : Function.Periodic (fun x => ‖g x‖ₑ ^ P) (2 * Real.pi) := fun x => by
    simp only [hper x]
  have h3 : ∫⁻ x, ‖g₁ x‖ₑ ^ P ≤ 3 * N ^ P := by
    have e1 : ∫⁻ x, ‖g₁ x‖ₑ ^ P =
        ∫⁻ x in Set.Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1), ‖g x‖ₑ ^ P := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x => ?_
      rw [hg₁]
      by_cases hx : x ∈ Set.Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, eNorm_zero,
          ENNReal.zero_rpow_of_pos hP0]
    have hone : ∀ t : ℝ, ∫⁻ x in Set.Ioc t (t + 2 * Real.pi), ‖g x‖ₑ ^ P = N ^ P := fun t => by
      rw [hper'.setLIntegral_Ioc_add_eq t 0, zero_add, ← hI, hNp]
    have hcov : Set.Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1) ⊆
        (Set.Ioc (-(2 * Real.pi)) (-(2 * Real.pi) + 2 * Real.pi) ∪ Set.Ioc 0 (0 + 2 * Real.pi)) ∪
          Set.Ioc (2 * Real.pi) (2 * Real.pi + 2 * Real.pi) := by
      intro x hx
      rcases le_or_gt x 0 with h | h
      · exact .inl (.inl ⟨by linarith [hx.1], by linarith⟩)
      · rcases le_or_gt x (2 * Real.pi) with h2 | h2
        · exact .inl (.inr ⟨h, by linarith⟩)
        · exact .inr ⟨h2, by linarith [hx.2]⟩
    rw [e1]
    refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans
      ((add_le_add (lintegral_union_le _ _ _) le_rfl).trans (le_of_eq ?_)))
    rw [hone, hone, hone]
    ring
  have hroot : ∀ {c : ℝ≥0∞}, 1 ≤ c → c ^ (1 / P) ≤ c := fun {c} hc => by
    nth_rewrite 2 [← ENNReal.rpow_one c]
    exact ENNReal.rpow_le_rpow_of_exponent_le hc ((div_le_one hP0).mpr hP1.le)
  have hN1 : nrm P volume (fun x => ‖g₁ x‖ₑ) ≤ 3 * N := by
    refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
    exact mul_le_mul' (hroot (by norm_num)) le_rfl
  have hN1t : nrm P volume (fun x => ‖g₁ x‖ₑ) ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hN1
  have hTm : Measurable (T g₁) := (measurable_T_of_supp hP1 hm1 hN1t hsupp).2
  have hIm : MeasurableSet I := hI ▸ measurableSet_Ioc
  refine ⟨hTm.aemeasurable.congr ((ae_restrict_iff' hIm).mpr
    (.of_forall fun x hx => (hTg x hx).symm)), ?_⟩
  have hcov : I ⊆ ⋃ a : Fin 7, Set.Ico ((a : ℕ) : ℝ) ((a : ℕ) + 1) := by
    intro x hx
    rw [hI] at hx
    have h7 : ⌊x⌋₊ < 7 := by
      rw [Nat.floor_lt hx.1.le]
      push_cast
      linarith [hx.2]
    exact Set.mem_iUnion.mpr ⟨⟨⌊x⌋₊, h7⟩, Nat.floor_le hx.1.le, Nat.lt_floor_add_one x⟩
  have h4 : ∫⁻ x in I, T g x ^ P ≤ 7 * (C * (3 * N)) ^ P := by
    calc ∫⁻ x in I, T g x ^ P = ∫⁻ x in I, T g₁ x ^ P :=
          setLIntegral_congr_fun hIm fun x hx => by rw [hTg x hx]
      _ ≤ ∫⁻ x in ⋃ a : Fin 7, Set.Ico ((a : ℕ) : ℝ) ((a : ℕ) + 1), T g₁ x ^ P :=
          lintegral_mono_set hcov
      _ ≤ ∑ a : Fin 7, ∫⁻ x in Set.Ico ((a : ℕ) : ℝ) ((a : ℕ) + 1), T g₁ x ^ P := by
          refine (lintegral_iUnion_le _ _).trans (le_of_eq ?_)
          exact tsum_fintype _
      _ ≤ ∑ _a : Fin 7, (C * (3 * N)) ^ P := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← lintegral_vol1_shift (fun x => T g₁ x ^ P) (a : ℕ), ← nrm_rpow hP0]
          exact ENNReal.rpow_le_rpow ((hT hm1 hN1t hsupp (a : ℕ)).trans (mul_le_mul' le_rfl hN1)) hP0.le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  refine (ENNReal.rpow_le_rpow h4 (by positivity)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
  refine (mul_le_mul' (hroot (by norm_num)) le_rfl).trans (le_of_eq ?_)
  ring

/-- **The Carleson–Hunt theorem** on the circle, `1 < p < ∞`, without hypotheses. -/
theorem carlesonHunt : CarlesonHunt := by
  intro p hp1 hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨P, hP⟩ : ∃ P, P = p.toReal := ⟨_, rfl⟩
  have hP1 : 1 < P := hP ▸ CharacterBasis.Burkholder.one_lt_toReal hp1 hp.ne
  have hP0 : 0 < P := by linarith
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  obtain ⟨C, hC, hT⟩ := periodic_T hP1
  have hKt : C + C + 49 ≠ ∞ := by finiteness
  refine ⟨(C + C + 49).toReal, fun f₀ hf₀ => ?_⟩
  rw [ENNReal.ofReal_toReal hKt]
  -- a measurable version
  obtain ⟨f, hfm, hff⟩ : ∃ f : UnitAddCircle → ℂ, Measurable f ∧
      f₀ =ᵐ[AddCircle.haarAddCircle] f :=
    ⟨hf₀.aestronglyMeasurable.mk f₀, hf₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hf₀.aestronglyMeasurable.ae_eq_mk⟩
  have hf : MemLp f p AddCircle.haarAddCircle := (memLp_congr_ae hff).mp hf₀
  have hcs : ∀ n x, circleSum f₀ n x = circleSum f n x := fun n x => by
    simp only [circleSum, AddCircle.fourierCoeff_congr_ae hff]
  simp only [hcs]
  rw [eLpNorm_congr_ae hff]
  have hcm : ∀ n, Measurable (circleSum f n) := fun n =>
    Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (map_continuous _).measurable
  have hsm : Measurable fun x => ⨆ n : ℕ, ‖circleSum f n x‖ₑ := .iSup fun n => (hcm n).eNorm
  rw [eLpNorm_eq_nrm hp0 hp.ne hsm.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne hfm.aestronglyMeasurable, ← hP]
  simp only [eNorm_eq_self]
  obtain ⟨I, hI⟩ : ∃ I : Set ℝ, I = Set.Ioc 0 (2 * Real.pi) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal (2 * Real.pi) ^ (1 / P) := ⟨_, rfl⟩
  have h2pi : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hc0 : c ≠ 0 := hc ▸ (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h2pi) ENNReal.ofReal_ne_top).ne'
  have hct : c ≠ ∞ := hc ▸ ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hscale : ∀ {G : UnitAddCircle → ℝ≥0∞}, Measurable G →
      nrm P (volume.restrict I) (fun t : ℝ => G (scal t)) =
        c * nrm P AddCircle.haarAddCircle G := fun {G} hG => by
    rw [nrm, hI, lintegral_scal (hG.pow_const P), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← hc, nrm]
  let g : ℝ → ℂ := fun t => f (scal t)
  have hgm : Measurable g := (hfm.comp measurePreserving_scal.measurable).comp
    (AddCircle.measurable_mk' (a := 2 * Real.pi))
  have hper : Function.Periodic g (2 * Real.pi) := fun t => by
    simp only [g, AddCircle.coe_add_period]
  obtain ⟨N, hN⟩ : ∃ N, N = nrm P (volume.restrict I) fun t => ‖g t‖ₑ := ⟨_, rfl⟩
  have hNs : N = c * nrm P AddCircle.haarAddCircle fun x => ‖f x‖ₑ := hN ▸ hscale hfm.eNorm
  have hNt : N ≠ ∞ := by
    rw [hNs]
    refine ENNReal.mul_ne_top hct ?_
    have := hf.eLpNorm_lt_top.ne
    rwa [eLpNorm_eq_nrm hp0 hp.ne hfm.aestronglyMeasurable, ← hP] at this
  have hvI : (volume.restrict I) Set.univ ≤ 7 := by
    rw [Measure.restrict_apply_univ, hI, Real.volume_Ioc, sub_zero]
    refine (ENNReal.ofReal_le_ofReal (by linarith : 2 * Real.pi ≤ 7)).trans (le_of_eq ?_)
    exact ENNReal.ofReal_ofNat 7
  have h7 : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → (volume.restrict I) Set.univ ^ t ≤ 7 := fun {t} h0 h1 => by
    refine (ENNReal.rpow_le_rpow hvI h0).trans ?_
    have := ENNReal.rpow_le_rpow_of_exponent_le (x := 7) (by norm_num) h1
    rwa [ENNReal.rpow_one] at this
  have hPi : 1 / P ≤ 1 := (div_le_one hP0).mpr hP1.le
  have hPi0 : 0 < 1 / P := by positivity
  obtain ⟨M, hM⟩ : ∃ M, M = ∫⁻ t in I, ‖g t‖ₑ := ⟨_, rfl⟩
  have hMN : M ≤ 7 * N := by
    rw [hM, hN]
    exact (holder_set hP1 hgm.eNorm.aemeasurable).trans
      (mul_le_mul' (h7 (by linarith) (by linarith)) le_rfl)
  have hgi : IntervalIntegrable g volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le, ← hI]
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← hM]
    exact (hMN.trans_lt (by finiteness))
  let g' : ℝ → ℂ := fun t => (starRingEnd ℂ) (g t)
  have hg'm : Measurable g' := Complex.continuous_conj.measurable.comp hgm
  have hper' : Function.Periodic g' (2 * Real.pi) := fun t => by simp only [g', hper t]
  have hg'n : ∀ t, ‖g' t‖ₑ = ‖g t‖ₑ := fun t => by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
  obtain ⟨a1, b1⟩ := hT hgm hper (by rw [← hI, ← hN]; exact hNt)
  obtain ⟨a2, b2⟩ := hT hg'm hper' (by simp only [hg'n]; rw [← hI, ← hN]; exact hNt)
  simp only [hg'n] at b2
  rw [← hI] at a1 a2 b1 b2
  rw [← hN] at b1 b2
  -- pointwise bound
  have hpt : ∀ t ∈ I, ⨆ n : ℕ, ‖circleSum f n (scal t)‖ₑ ≤ (T g t + T g' t) + M := by
    intro t ht
    rw [hI] at ht
    refine iSup_le fun n => ?_
    rw [circleSum_scal f n ht]
    refine (partialFourierSum_bound hper hgi ⟨ht.1.le, ht.2⟩).trans ?_
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.pi) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [operatorBound, eLpNorm_one_eq_lintegral_eNorm hgm.aestronglyMeasurable, ← hI, ← hM]
    exact add_le_add (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' h1))
      (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' one_le_two))
  have hIm : MeasurableSet I := hI ▸ measurableSet_Ioc
  have hfinal : c * nrm P AddCircle.haarAddCircle (fun x => ⨆ n : ℕ, ‖circleSum f n x‖ₑ) ≤
      (C + C + 49) * N := by
    rw [← hscale hsm]
    refine (nrm_mono hP0.le ((ae_restrict_iff' hIm).mpr (.of_forall hpt))).trans ?_
    refine (nrm_add_le hP1.le (a1.add a2) aemeasurable_const).trans ?_
    have h1 : nrm P (volume.restrict I) (fun _ => M) ≤ 49 * N := by
      rw [nrm, lintegral_const, ENNReal.mul_rpow_of_nonneg _ _ hPi0.le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
      refine (mul_le_mul' hMN (h7 hPi0.le hPi)).trans (le_of_eq ?_)
      rw [mul_right_comm]
      norm_num
    calc _ ≤ (C * N + C * N) + 49 * N :=
          add_le_add ((nrm_add_le hP1.le a1 a2).trans (add_le_add b1 b2)) h1
      _ = _ := by ring
  rw [hNs, mul_left_comm] at hfinal
  exact (ENNReal.mul_le_mul_iff_right hc0 hct).mp hfinal

end MaximalInequality

#print axioms MaximalInequality.carlesonHunt
