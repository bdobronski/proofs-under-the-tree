import Batteries.Tactic.OpenPrivate
import VariationCompactGroups.TorusMaximal.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# The `L^P` norm of functions with values in `[0, ∞]`, the square function,
Doob's inequality in `L^p` and transforms by constants `|t_j| ≤ 1`

From `maximal-inequality`, also used by `variation-bounds`. Everything here is UNCONDITIONAL:
Burkholder's theorem and the Kahane–Khintchine inequality are proved in `TorusBasis.Burkholder` and
`TorusBasis.CharacterBasis`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusMaximal

open TorusBasis

open private eLpNorm_rpow_eq martingale_transform from VariationCompactGroups.TorusBasis.CharacterBasis

/-! ## The `L^P` norm of functions with values in `[0, ∞]` -/

/-- `(∫ G^P dμ)^{1/P}` for `G ≥ 0`. -/
def nrm {α : Type*} [MeasurableSpace α] (P : ℝ) (μ : Measure α) (G : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, G x ^ P ∂μ) ^ (1 / P)

section Nrm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : ℝ}

theorem nrm_mono (hP : 0 ≤ P) {G H : α → ℝ≥0∞} (h : ∀ᵐ x ∂μ, G x ≤ H x) :
    nrm P μ G ≤ nrm P μ H := by
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [h] with x hx using ENNReal.rpow_le_rpow hx hP

theorem nrm_add_le (hP : 1 ≤ P) {G H : α → ℝ≥0∞} (hG : AEMeasurable G μ) (hH : AEMeasurable H μ) :
    nrm P μ (fun x => G x + H x) ≤ nrm P μ G + nrm P μ H :=
  ENNReal.lintegral_Lp_add_le hG hH hP

theorem nrm_const_mul (hP : 0 < P) (c : ℝ≥0∞) {G : α → ℝ≥0∞} (hG : AEMeasurable G μ) :
    nrm P μ (fun x => c * G x) = c * nrm P μ G := by
  simp only [nrm, ENNReal.mul_rpow_of_nonneg _ _ hP.le]
  rw [lintegral_const_mul'' _ (hG.pow_const P), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hP.ne', ENNReal.rpow_one]

theorem nrm_zero (hP : 0 < P) : nrm P μ (fun _ : α => 0) = 0 := by
  simp only [nrm, ENNReal.zero_rpow_of_pos hP, lintegral_zero]
  exact ENNReal.zero_rpow_of_pos (by positivity)

theorem nrm_sum_le (hP : 1 ≤ P) {ι : Type*} (S : Finset ι) {G : ι → α → ℝ≥0∞}
    (hG : ∀ i ∈ S, AEMeasurable (G i) μ) :
    nrm P μ (fun x => ∑ i ∈ S, G i x) ≤ ∑ i ∈ S, nrm P μ (G i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, nrm_zero (zero_lt_one.trans_le hP), le_refl]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hS : ∀ j ∈ S, AEMeasurable (G j) μ := fun j hj => hG j (Finset.mem_insert_of_mem hj)
    exact (nrm_add_le hP (hG i (Finset.mem_insert_self i S))
      (Finset.aemeasurable_fun_sum S hS)).trans (add_le_add le_rfl (ih hS))

theorem eLpNorm_eq_nrm {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {ε : Type*} [TopologicalSpace ε]
    [ENorm ε] {u : α → ε} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u p μ = nrm p.toReal μ fun x => ‖u x‖ₑ :=
  eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hu

theorem nrm_rpow (hP : 0 < P) (G : α → ℝ≥0∞) : nrm P μ G ^ P = ∫⁻ x, G x ^ P ∂μ := by
  rw [nrm, ← ENNReal.rpow_mul, one_div_mul_cancel hP.ne', ENNReal.rpow_one]

theorem nrm_le_of_lintegral_le (hP : 0 < P) {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {G : α → ℝ≥0∞} {H : β → ℝ≥0∞} (h : ∫⁻ x, G x ^ P ∂μ ≤ ∫⁻ y, H y ^ P ∂ν) :
    nrm P μ G ≤ nrm P ν H := ENNReal.rpow_le_rpow h (by positivity)

end Nrm

/-- Cancellation: `I ≤ c · I^{1/P'}` and `I < ∞` imply `I^{1/P} ≤ c`. -/
theorem absorb {P P' : ℝ} (hc : P.HolderConjugate P') {I c : ℝ≥0∞} (hI : I ≠ ∞)
    (h : I ≤ c * I ^ (1 / P')) : I ^ (1 / P) ≤ c := by
  have hP := hc.pos
  have hP' := hc.symm.pos
  rcases eq_or_ne I 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  · have hq0 : I ^ (1 / P') ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) hI).ne'
    have hqt : I ^ (1 / P') ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hI
    have hs : I ^ (1 / P) * I ^ (1 / P') = I := by
      rw [← ENNReal.rpow_add _ _ h0 hI, one_div, one_div, hc.inv_add_inv_eq_one, ENNReal.rpow_one]
    have h2 := mul_le_mul' (hs.le.trans h) (le_refl (I ^ (1 / P'))⁻¹)
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hq0 hqt, mul_one, mul_one] at h2

/-! ## The square function of a complex martingale -/

/-- Lemma 2.2 (`lem:BG`) for complex scalar martingales, with constant `b`. -/
def SqBound (p : ℝ≥0∞) (b : ℝ) : Prop :=
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℂ), Martingale X ℱ μ → (∀ j, MemLp (X j) p μ) → ∀ J : ℕ,
    eLpNorm (X J) p μ ≤ ENNReal.ofReal b *
        eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ∧
      eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ≤
        ENNReal.ofReal b * eLpNorm (X J) p μ

theorem exists_sqBound {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ b : ℝ, 1 ≤ b ∧ SqBound p b := by
  obtain ⟨c, hB⟩ := burkholderTheorem p hp1 hp
  obtain ⟨A, hK⟩ := khintchineTheorem p hp1 hp
  obtain ⟨hb, h⟩ := square_function hp1 hp.ne hB hK
  refine ⟨bBG p c A, hb, fun Ω mΩ μ _ ℱ X hX hL J => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℂ Unit, ‖v‖ = 1 := ⟨EuclideanSpace.single () 1, by simp⟩
  let ℓ : ℂ →L[ℝ] EuclideanSpace ℂ Unit :=
    (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  have hℓ : ∀ z : ℂ, ‖ℓ z‖ = ‖z‖ := fun z => by
    change ‖z • v‖ = ‖z‖
    rw [norm_smul, hv, mul_one]
  have hint : ∀ j, Integrable (X j) μ := fun j => (hL j).integrable hp1.le
  let Y : ℕ → Ω → EuclideanSpace ℂ Unit := fun j ω => ℓ (X j ω)
  have hY : Martingale Y ℱ μ :=
    ⟨fun j => ℓ.continuous.comp_stronglyMeasurable (hX.stronglyAdapted j), fun {i j} hij =>
      (ℓ.comp_condExp_comm (hint j)).symm.trans ((hX.condExp_ae_eq hij).fun_comp ℓ)⟩
  have hYL : ∀ j, MemLp (Y j) p μ := fun j => (hL j).of_le
    (ℓ.continuous.comp_aestronglyMeasurable (hL j).aestronglyMeasurable)
    (.of_forall fun ω => (hℓ _).le)
  have h1 := h Unit Ω μ ℱ Y hY hYL J
  have e1 : ∀ j ω, ‖mdiff Y j ω‖ = ‖mdiff X j ω‖ := by
    intro j ω
    cases j with
    | zero => exact hℓ _
    | succ j =>
      simp only [mdiff, Y]
      rw [← map_sub, hℓ]
  have e2 : eLpNorm (fun ω => Y J ω) p μ = eLpNorm (X J) p μ :=
    eLpNorm_congr_norm_ae (hYL J).aestronglyMeasurable (hL J).aestronglyMeasurable
      (.of_forall fun ω => hℓ _)
  simp only [e1, sum_mdiff, e2] at h1
  refine ⟨?_, h1.2⟩
  have hb0 : ENNReal.ofReal (bBG p c A) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    exact zero_lt_one.trans_le hb
  have h2 := mul_le_mul' (le_refl (ENNReal.ofReal (bBG p c A))) h1.1
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hb0 ENNReal.ofReal_ne_top, one_mul] at h2

/-- Differences of a martingale in `L^p` are in `L^p`. -/
theorem memLp_mdiff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} {X : ℕ → Ω → ℂ}
    (hL : ∀ j, MemLp (X j) p μ) (j : ℕ) : MemLp (mdiff X j) p μ := by
  cases j with
  | zero => exact hL 0
  | succ j => exact (hL (j + 1)).sub (hL j)

/-- **Transform by constants `|t_j| ≤ 1`**: `‖∑_{j ≤ J} t_j d_j‖_p ≤ b² ‖X_J‖_p`. (In the paper
Lemma 5.2 uses duality and gets the constant `b_p b_{p'}`; here Lemma 2.2 is applied twice.) -/
theorem SqBound.transform {p : ℝ≥0∞} {b : ℝ} (h : SqBound p b) (hp1 : 1 < p) {Ω : Type}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℂ} (hX : Martingale X ℱ μ) (hL : ∀ j, MemLp (X j) p μ) (t : ℕ → ℝ)
    (ht : ∀ j, |t j| ≤ 1) (J : ℕ) :
    eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), (t j : ℂ) * mdiff X j ω) p μ ≤
      ENNReal.ofReal b * (ENNReal.ofReal b * eLpNorm (X J) p μ) := by
  have hint : ∀ j, Integrable (X j) μ := fun j => (hL j).integrable hp1.le
  have hY := martingale_transform hX hint t
  simp only [Complex.real_smul] at hY
  let Y : ℕ → Ω → ℂ := fun j ω => ∑ i ∈ Finset.range (j + 1), (t i : ℂ) * mdiff X i ω
  have hYL : ∀ j, MemLp (Y j) p μ := fun j =>
    memLp_finsetSum _ fun i _ => (memLp_mdiff hL i).const_mul _
  have hd : ∀ j ω, mdiff Y j ω = (t j : ℂ) * mdiff X j ω := by
    intro j ω
    cases j with
    | zero => simp [mdiff, Y]
    | succ j => simp only [mdiff, Y]; rw [Finset.sum_range_succ _ (j + 1), add_sub_cancel_left]
  refine (h Ω μ ℱ Y hY hYL J).1.trans (mul_le_mul' le_rfl (le_trans ?_ (h Ω μ ℱ X hX hL J).2))
  refine eLpNorm_mono_real (memLp_square_function fun j _ => hYL j).2.aestronglyMeasurable
    fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  rw [hd, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (ht j)) 2

/-! ## Doob's inequality in `L^p` -/

/-- **Doob's maximal inequality in `L^P`**, `P > 1`:
`‖max_{j ≤ J} |X_j|‖_P ≤ P' ‖X_J‖_P`, `P' = P/(P-1)`. -/
theorem doob {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℂ} (hX : Martingale X ℱ μ) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp : p < ∞) (hL : ∀ j, MemLp (X j) p μ) (J : ℕ) :
    nrm p.toReal μ (fun ω => ⨆ j : Fin (J + 1), ‖X j ω‖ₑ) ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * nrm p.toReal μ fun ω => ‖X J ω‖ₑ := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = p.toReal := ⟨_, rfl⟩
  have hP1 : 1 < P := hPdef ▸ Burkholder.one_lt_toReal hp1 hp.ne
  have hP0 : 0 < P := zero_lt_one.trans hP1
  have hPm : 0 < P - 1 := by linarith
  have hc : P.HolderConjugate (P / (P - 1)) := Real.HolderConjugate.conjExponent hP1
  rw [← hPdef]
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hint : ∀ j, Integrable (X j) μ := fun j => (hL j).integrable hp1.le
  let g : ℕ → Ω → ℝ := fun j ω => ‖X j ω‖
  have hg : Submartingale g ℱ μ := by
    refine ⟨fun j => (hX.stronglyAdapted j).norm, fun {i j} hij => ?_, fun j => (hint j).norm⟩
    filter_upwards [norm_condExp_le (m := ℱ i) (μ := μ) (X j), hX.condExp_ae_eq hij] with ω h1 h2
    rw [h2] at h1
    exact h1
  let M : Ω → ℝ := fun ω => (Finset.range (J + 1)).sup' Finset.nonempty_range_add_one fun k => g k ω
  have hgm : ∀ j, Measurable (g j) := fun j =>
    ((hX.stronglyAdapted j).mono (ℱ.le j)).norm.measurable
  have hMm : Measurable M := Finset.measurable_range_sup'' fun j _ => hgm j
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω => (norm_nonneg (X 0 ω)).trans
    (Finset.le_sup' (fun k => g k ω) (Finset.mem_range.mpr (Nat.succ_pos J)))
  have hsup : ∀ ω, ⨆ j : Fin (J + 1), ‖X j ω‖ₑ = ENNReal.ofReal (M ω) := by
    intro ω
    refine le_antisymm (iSup_le fun j => ?_) ?_
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (Finset.le_sup' (fun k => g k ω) (Finset.mem_range.mpr j.isLt))
    · obtain ⟨k, hk, hkM⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (J + 1))
        Finset.nonempty_range_add_one fun k => g k ω
      have h1 : M ω = ‖X k ω‖ := hkM
      rw [h1, ofReal_norm]
      exact le_iSup (fun j : Fin (J + 1) => ‖X j ω‖ₑ) ⟨k, Finset.mem_range.mp hk⟩
  let ν : Measure Ω := μ.withDensity fun ω => ENNReal.ofReal (g J ω)
  have hdm : Measurable fun ω => ENNReal.ofReal (g J ω) := (hgm J).ennreal_ofReal
  -- weak inequality
  have hweak : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {ω | t ≤ M ω} ≤ ν {ω | t ≤ M ω} := by
    intro t ht
    have h1 := maximal_ineq hg (fun j ω => norm_nonneg _) (ε := ⟨t, ht.le⟩) J
    have hms : MeasurableSet {ω | t ≤ M ω} := measurableSet_le measurable_const hMm
    have h2 : ν {ω | t ≤ M ω} = ENNReal.ofReal (∫ ω in {ω | t ≤ M ω}, g J ω ∂μ) := by
      rw [withDensity_apply _ hms, ofReal_integral_eq_lintegral_ofReal (hint J).norm.integrableOn
        (.of_forall fun ω => norm_nonneg _)]
    rw [h2]
    refine le_trans (le_of_eq ?_) h1
    congr 1
    exact ENNReal.ofReal_eq_coe_nnreal ht.le
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ ω, ENNReal.ofReal (M ω) ^ P ∂μ := ⟨_, rfl⟩
  have hI' : I = ∫⁻ ω, ENNReal.ofReal (M ω ^ P) ∂μ := by
    rw [hI]
    exact lintegral_congr fun ω => ENNReal.ofReal_rpow_of_nonneg (hM0 ω) hP0.le
  have hItop : I ≠ ∞ := by
    have hML : MemLp M p μ := by
      refine (memLp_finsetSum (Finset.range (J + 1)) fun j _ => (hL j).norm).mono'
        hMm.aestronglyMeasurable (.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hM0 ω)]
      exact Finset.sup'_le _ _ fun k hk =>
        Finset.single_le_sum (f := fun j => ‖X j ω‖) (fun _ _ => norm_nonneg _) hk
    have h1 := ENNReal.rpow_ne_top_of_nonneg hP0.le hML.eLpNorm_lt_top.ne
    rw [hPdef, eLpNorm_rpow_eq hp0 hp.ne hMm.aestronglyMeasurable, ← hPdef] at h1
    rw [hI]
    convert h1 using 4 with ω
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hM0 ω)]
  -- layer cake
  have hkey : I ≤ ENNReal.ofReal (P / (P - 1)) *
      ∫⁻ ω, ‖X J ω‖ₑ * ENNReal.ofReal (M ω) ^ (P - 1) ∂μ := by
    have h1 := lintegral_rpow_eq_lintegral_meas_le_mul μ (.of_forall hM0) hMm.aemeasurable hP0
    have h2 := lintegral_rpow_eq_lintegral_meas_le_mul ν (.of_forall hM0) hMm.aemeasurable hPm
    have h3 : ∫⁻ t in Set.Ioi (0 : ℝ), μ {a | t ≤ M a} * ENNReal.ofReal (t ^ (P - 1)) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ν {a | t ≤ M a} * ENNReal.ofReal (t ^ (P - 1 - 1)) := by
      refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall
        fun t ht => ?_))
      have ht : 0 < t := ht
      have e : ENNReal.ofReal (t ^ (P - 1)) =
          ENNReal.ofReal t * ENNReal.ofReal (t ^ (P - 1 - 1)) := by
        rw [← ENNReal.ofReal_mul ht.le]
        congr 1
        nth_rewrite 2 [← Real.rpow_one t]
        rw [← Real.rpow_add ht]
        congr 1
        ring
      rw [e, ← mul_assoc, mul_comm (μ _)]
      exact mul_le_mul' (hweak t ht) le_rfl
    have h4 : ∫⁻ ω, ENNReal.ofReal (M ω ^ (P - 1)) ∂ν =
        ∫⁻ ω, ‖X J ω‖ₑ * ENNReal.ofReal (M ω) ^ (P - 1) ∂μ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hdm (hMm.pow_const _).ennreal_ofReal]
      refine lintegral_congr fun ω => ?_
      simp only [Pi.mul_apply, g]
      rw [ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (hM0 ω) hPm.le]
    rw [hI', h1, ← h4, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ hPm.ne']
    exact mul_le_mul' le_rfl h3
  -- Hölder and cancellation
  have hho : ∫⁻ ω, ‖X J ω‖ₑ * ENNReal.ofReal (M ω) ^ (P - 1) ∂μ ≤
      nrm P μ (fun ω => ‖X J ω‖ₑ) * I ^ (1 / (P / (P - 1))) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (f := fun ω => ‖X J ω‖ₑ)
      (g := fun ω => ENNReal.ofReal (M ω) ^ (P - 1)) (hL J).aestronglyMeasurable.eNorm
      (hMm.ennreal_ofReal.pow_const _).aemeasurable
    refine h1.trans (le_of_eq ?_)
    rw [nrm, hI]
    congr 2
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hPm.ne']
  have hfin := absorb hc hItop ((hkey.trans (mul_le_mul' le_rfl hho)).trans
    (le_of_eq (mul_assoc _ _ _).symm))
  refine le_trans (le_of_eq ?_) hfin
  rw [nrm, hI]
  simp only [hsup]

end TorusMaximal
