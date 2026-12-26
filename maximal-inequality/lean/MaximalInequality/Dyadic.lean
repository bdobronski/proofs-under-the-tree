import MaximalInequality.SharpDoob
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Martingale.Convergence

/-!
# Dyadic averages on `[0,1)` and a bound by oscillations

`dyadic_sharp`: let `u ≥ 0` be integrable on `[0,1)`. If on every dyadic interval `Q` the function `u`
differs from some constant by at most `e`, where `∫_Q e ≤ |Q| m(x)` for `x ∈ Q`, then
`‖u‖_P ≤ 2^P P' ‖4 m + ∫ u‖_P` on `[0,1)`, for every `P > 1`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace MaximalInequality

/-- Number of the dyadic interval of length `2^{-n}` containing `x`. -/
def cell (n : ℕ) (x : ℝ) : ℤ := ⌊(2 : ℝ) ^ n * x⌋

/-- The dyadic interval `[j/2^n, (j+1)/2^n)`. -/
def dyad (n : ℕ) (j : ℤ) : Set ℝ := {x | cell n x = j}

theorem measurable_cell (n : ℕ) : Measurable (cell n) :=
  (measurable_const.mul measurable_id).floor

theorem measurableSet_dyad (n : ℕ) (j : ℤ) : MeasurableSet (dyad n j) :=
  measurable_cell n (measurableSet_singleton j)

theorem mem_dyad_iff {n : ℕ} {j : ℤ} {x : ℝ} :
    x ∈ dyad n j ↔ (j : ℝ) / 2 ^ n ≤ x ∧ x < (j + 1 : ℝ) / 2 ^ n := by
  have h : (0 : ℝ) < 2 ^ n := by positivity
  rw [dyad, Set.mem_ofPred_eq, cell, Int.floor_eq_iff, div_le_iff₀ h, lt_div_iff₀ h, mul_comm x]

theorem dyad_eq (n : ℕ) (j : ℤ) : dyad n j = Set.Ico ((j : ℝ) / 2 ^ n) ((j + 1 : ℝ) / 2 ^ n) := by
  ext x
  rw [mem_dyad_iff, Set.mem_Ico]

theorem cell_succ (n : ℕ) (x : ℝ) : cell n x = cell (n + 1) x / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, k = cell (n + 1) x := ⟨_, rfl⟩
  have h1 : x ∈ dyad (n + 1) k := hk.symm
  rw [mem_dyad_iff] at h1
  rw [← hk]
  change x ∈ dyad n (k / 2)
  have h : (0 : ℝ) < 2 ^ n := by positivity
  have h2 : (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
  have e1 : 2 * (k / 2) ≤ k := by omega
  have e2 : k + 1 ≤ 2 * (k / 2 + 1) := by omega
  have r1 : (2 : ℝ) * ((k / 2 : ℤ) : ℝ) ≤ k := by exact_mod_cast e1
  have r2 : (k : ℝ) + 1 ≤ 2 * (((k / 2 : ℤ) : ℝ) + 1) := by exact_mod_cast e2
  rw [h2, div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at h1
  rw [mem_dyad_iff, div_le_iff₀ h, lt_div_iff₀ h]
  constructor <;> nlinarith [h1.1, h1.2]

/-- Lebesgue measure on `[0,1)`. -/
abbrev vol1 : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure vol1 := ⟨by simp [vol1]⟩

theorem vol1_dyad {n : ℕ} {j : ℤ} (h0 : 0 ≤ j) (h1 : j < 2 ^ n) :
    dyad n j ⊆ Set.Ico 0 1 ∧ vol1 (dyad n j) = ENNReal.ofReal (1 / 2 ^ n) := by
  have h : (0 : ℝ) < 2 ^ n := by positivity
  have hs : dyad n j ⊆ Set.Ico 0 1 := by
    intro x hx
    rw [mem_dyad_iff] at hx
    have e1 : (j : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Int.add_one_le_iff.mpr h1
    refine ⟨le_trans (by positivity) hx.1, hx.2.trans_le ((div_le_one h).mpr e1)⟩
  refine ⟨hs, ?_⟩
  rw [vol1, Measure.restrict_apply (measurableSet_dyad n j), Set.inter_eq_left.mpr hs, dyad_eq,
    Real.volume_Ico]
  congr 1
  ring

theorem dyad_disjoint_unit {n : ℕ} {j : ℤ} (h : ¬ (0 ≤ j ∧ j < 2 ^ n)) : vol1 (dyad n j) = 0 := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [vol1, Measure.restrict_apply (measurableSet_dyad n j)]
  convert measure_empty (μ := volume)
  refine Set.eq_empty_of_forall_notMem fun x ⟨h3, h4⟩ => h ?_
  rw [mem_dyad_iff, div_le_iff₀ h2, lt_div_iff₀ h2] at h3
  constructor
  · have : (0 : ℝ) < j + 1 := lt_of_le_of_lt (mul_nonneg h4.1 h2.le) h3.2
    have : 0 < j + 1 := by exact_mod_cast this
    omega
  · have : (j : ℝ) < 2 ^ n := h3.1.trans_lt (by nlinarith [h4.2])
    exact_mod_cast this

/-- The σ-algebra of dyadic intervals of order `n`. -/
@[instance_reducible] def dyF (n : ℕ) : MeasurableSpace ℝ := MeasurableSpace.comap (cell n) ⊤

theorem dyF_mono : Monotone dyF := by
  refine monotone_nat_of_le_succ fun n => ?_
  rintro _ ⟨S, -, rfl⟩
  refine ⟨(fun k : ℤ => k / 2) ⁻¹' S, trivial, ?_⟩
  ext x
  simp only [Set.mem_preimage, cell_succ n x]

theorem dyF_le (n : ℕ) : dyF n ≤ (inferInstance : MeasurableSpace ℝ) := by
  rintro _ ⟨S, -, rfl⟩
  exact measurable_cell n (.of_discrete)

/-- The average of `u` over the dyadic interval containing `x`. -/
def dyAv (u : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  (∫⁻ y in dyad n (cell n x), u y ∂vol1) / vol1 (dyad n (cell n x))

theorem dyAv_eq {u : ℝ → ℝ≥0∞} {n : ℕ} {j : ℤ} {x : ℝ} (hx : x ∈ dyad n j) :
    dyAv u n x = (∫⁻ y in dyad n j, u y ∂vol1) / vol1 (dyad n j) := by
  have : cell n x = j := hx
  rw [dyAv, this]

theorem lintegral_dyad_dyAv (u : ℝ → ℝ≥0∞) (n : ℕ) (j : ℤ) :
    ∫⁻ x in dyad n j, dyAv u n x ∂vol1 = ∫⁻ x in dyad n j, u x ∂vol1 := by
  rw [setLIntegral_congr_fun (measurableSet_dyad n j) fun x hx => dyAv_eq hx, setLIntegral_const]
  rcases eq_or_ne (vol1 (dyad n j)) 0 with h | h
  · rw [h, mul_zero, setLIntegral_measure_zero _ _ h]
  · exact ENNReal.div_mul_cancel h (measure_ne_top _ _)

theorem preimage_eq_iUnion (n : ℕ) (S : Set ℤ) : cell n ⁻¹' S = ⋃ j : S, dyad n j := by
  ext x
  simp [dyad]

theorem dyad_pairwise (n : ℕ) (S : Set ℤ) : Pairwise (Function.onFun Disjoint fun j : S => dyad n j) :=
  fun a _ hab => Set.disjoint_left.mpr fun x h1 h2 =>
    hab (Subtype.ext ((show cell n x = a from h1).symm.trans h2))

theorem averages_dyAv (u : ℝ → ℝ≥0∞) : Averages vol1 dyF u (dyAv u) where
  mono := dyF_mono
  le := dyF_le
  meas n := by
    have h : @Measurable ℝ ℤ (dyF n) ⊤ (cell n) := fun S _ => ⟨S, trivial, rfl⟩
    exact (measurable_from_top (f := fun j : ℤ =>
      (∫⁻ y in dyad n j, u y ∂vol1) / vol1 (dyad n j))).comp h
  avg n E hE := by
    obtain ⟨S, -, rfl⟩ := hE
    rw [preimage_eq_iUnion,
      lintegral_iUnion (s := fun j : S => dyad n j) (fun j => measurableSet_dyad n j) (dyad_pairwise n S),
      lintegral_iUnion (s := fun j : S => dyad n j) (fun j => measurableSet_dyad n j) (dyad_pairwise n S)]
    exact tsum_congr fun j => lintegral_dyad_dyAv u n j

theorem dyAv_le (u : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ) :
    dyAv u n x ≤ (∫⁻ y, u y ∂vol1) * ENNReal.ofReal (2 ^ n) := by
  by_cases h : 0 ≤ cell n x ∧ cell n x < 2 ^ n
  · rw [dyAv, (vol1_dyad h.1 h.2).2, div_eq_mul_inv, one_div, ← ENNReal.ofReal_inv_of_pos (by positivity),
      inv_inv]
    exact mul_le_mul' (setLIntegral_le_lintegral _ _) le_rfl
  · rw [dyAv, setLIntegral_measure_zero _ _ (dyad_disjoint_unit h), ENNReal.zero_div]
    exact zero_le

/-- The dyadic σ-algebras generate the Borel sets. -/
theorem borel_le_iSup : (inferInstance : MeasurableSpace ℝ) ≤ ⨆ n, dyF n := by
  have h1 : ∀ n, @Measurable ℝ ℝ (⨆ n, dyF n) _ fun x => (cell n x : ℝ) / 2 ^ n := by
    intro n
    have h : @Measurable ℝ ℤ (⨆ n, dyF n) ⊤ (cell n) :=
      fun S _ => le_iSup dyF n _ ⟨S, trivial, rfl⟩
    exact (measurable_from_top (f := fun j : ℤ => (j : ℝ) / 2 ^ n)).comp h
  have h2 : ∀ x : ℝ, Tendsto (fun n => (cell n x : ℝ) / 2 ^ n) atTop (𝓝 x) := by
    intro x
    have h3 : Tendsto (fun n : ℕ => x - (1 / 2 : ℝ) ^ n) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have := (mem_dyad_iff.mp (show x ∈ dyad n (cell n x) from rfl)).2
      rw [add_div] at this
      have e : (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := by rw [div_pow, one_pow]
      change x - (1 / 2 : ℝ) ^ n ≤ _
      rw [e]
      linarith
    · exact (mem_dyad_iff.mp (show x ∈ dyad n (cell n x) from rfl)).1
  have h3 : @Measurable ℝ ℝ (⨆ n, dyF n) _ fun x => x :=
    @measurable_of_tendsto_metrizable _ _ (⨆ n, dyF n) _ _ _ _ _ _ h1 (tendsto_pi_nhds.mpr h2)
  exact fun s hs => h3 hs

/-- Dyadic averages converge almost everywhere. -/
theorem tendsto_dyAv {u : ℝ → ℝ≥0∞} (hu : Measurable u) (hi : ∫⁻ x, u x ∂vol1 ≠ ∞) :
    ∀ᵐ x ∂vol1, Tendsto (fun n => dyAv u n x) atTop (𝓝 (u x)) := by
  have hA := averages_dyAv u
  have hAm : ∀ n, Measurable (dyAv u n) := fun n => (hA.meas n).mono (dyF_le n) le_rfl
  have hAt : ∀ n x, dyAv u n x ≠ ∞ := fun n x =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hi ENNReal.ofReal_ne_top) (dyAv_le u n x)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ) := ⟨dyF, dyF_mono, dyF_le⟩
  let v : ℝ → ℝ := fun x => (u x).toReal
  have hv : Integrable v vol1 := integrable_toReal_of_lintegral_ne_top hu.aemeasurable hi
  have hut : ∀ᵐ x ∂vol1, u x < ∞ := ae_lt_top hu hi
  have hc : ∀ n, (fun x => (dyAv u n x).toReal) =ᵐ[vol1] vol1[v | ℱ n] := by
    intro n
    have hfin : ∫⁻ x, dyAv u n x ∂vol1 ≠ ∞ := by
      have := hA.avg n Set.univ (@MeasurableSet.univ _ (dyF n))
      simp only [Measure.restrict_univ] at this
      rw [this]
      exact hi
    have hint : Integrable (fun x => (dyAv u n x).toReal) vol1 :=
      integrable_toReal_of_lintegral_ne_top (hAm n).aemeasurable hfin
    refine ae_eq_condExp_of_forall_setIntegral_eq (dyF_le n) hv (fun s _ _ => hint.integrableOn)
      (fun s hs _ => ?_) ?_
    · rw [integral_toReal (hAm n).aemeasurable (.of_forall fun x => (hAt n x).lt_top),
        integral_toReal hu.aemeasurable (ae_restrict_of_ae hut), hA.avg n s hs]
    · exact (@Measurable.ennreal_toReal _ (dyF n) _ (hA.meas n)).stronglyMeasurable.aestronglyMeasurable
  have hlim := hv.tendsto_ae_condExp (ℱ := ℱ)
    ((hu.ennreal_toReal).mono borel_le_iSup le_rfl).stronglyMeasurable
  filter_upwards [hlim, ae_all_iff.mpr hc, hut] with x h1 h2 h3
  have h4 : Tendsto (fun n => (dyAv u n x).toReal) atTop (𝓝 (u x).toReal) := by
    refine h1.congr fun n => (h2 n).symm
  exact (ENNReal.tendsto_toReal_iff (fun n => hAt n x) h3.ne).mp h4

/-- Main estimate: control by the oscillation on the dyadic intervals of `[0,1)`. -/
theorem dyadic_sharp {u m : ℝ → ℝ≥0∞} (hu : Measurable u) (hm : Measurable m)
    (hi : ∫⁻ x, u x ∂vol1 ≠ ∞)
    (hosc : ∀ (n : ℕ) (j : ℤ), 0 ≤ j → j < 2 ^ n → ∃ (κ : ℝ≥0∞) (e : ℝ → ℝ≥0∞), Measurable e ∧
      (∀ x ∈ dyad n j, u x ≤ κ + e x ∧ κ ≤ u x + e x) ∧
      ∀ x ∈ dyad n j, ∫⁻ y in dyad n j, e y ∂vol1 ≤ ENNReal.ofReal (1 / 2 ^ n) * m x)
    {P : ℝ} (hP1 : 1 < P) :
    nrm P vol1 u ≤ ENNReal.ofReal (2 ^ P * (P / (P - 1))) *
      nrm P vol1 fun x => 4 * m x + ∫⁻ y, u y ∂vol1 := by
  have hP0 : 0 < P := zero_lt_one.trans hP1
  have hA := averages_dyAv u
  have hAm : ∀ n, Measurable (dyAv u n) := fun n => (hA.meas n).mono (dyF_le n) le_rfl
  -- oscillation on the parent interval
  have hQ : ∀ (n : ℕ) (j : ℤ), 0 ≤ j → j < 2 ^ n → ∀ x ∈ dyad n j,
      ∫⁻ y in dyad n j, (u y - dyAv u n y) ∂vol1 ≤ 2 * (ENNReal.ofReal (1 / 2 ^ n) * m x) := by
    intro n j h0 h1 x hx
    obtain ⟨κ, e, he, hue, hint⟩ := hosc n j h0 h1
    have hv := (vol1_dyad h0 h1).2
    have hv0 : vol1 (dyad n j) ≠ 0 := by
      rw [hv]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hvt : vol1 (dyad n j) ≠ ∞ := measure_ne_top _ _
    obtain ⟨A, hAd⟩ : ∃ A, A = (∫⁻ y in dyad n j, u y ∂vol1) / vol1 (dyad n j) := ⟨_, rfl⟩
    obtain ⟨ε, hε⟩ : ∃ ε, ε = (∫⁻ y in dyad n j, e y ∂vol1) / vol1 (dyad n j) := ⟨_, rfl⟩
    have hκ : κ ≤ A + ε := by
      have h2 : κ * vol1 (dyad n j) ≤ ∫⁻ y in dyad n j, u y ∂vol1 + ∫⁻ y in dyad n j, e y ∂vol1 := by
        rw [← setLIntegral_const, ← lintegral_add_right _ he]
        exact setLIntegral_mono (hu.add he) fun y hy => (hue y hy).2
      rw [hAd, hε, ENNReal.div_add_div_same]
      exact (ENNReal.le_div_iff_mul_le (.inl hv0) (.inl hvt)).mpr h2
    calc _ ≤ ∫⁻ y in dyad n j, (ε + e y) ∂vol1 := by
          refine setLIntegral_mono (measurable_const.add he) fun y hy => ?_
          rw [dyAv_eq hy, ← hAd, tsub_le_iff_left, ← add_assoc]
          exact (hue y hy).1.trans (add_le_add hκ le_rfl)
      _ = ∫⁻ y in dyad n j, e y ∂vol1 + ∫⁻ y in dyad n j, e y ∂vol1 := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, hε,
            ENNReal.div_mul_cancel hv0 hvt]
      _ ≤ _ := by
          rw [two_mul]
          exact add_le_add (hint x hx) (hint x hx)
  have hosc' : ∀ n B, MeasurableSet[dyF (n + 1)] B →
      ∫⁻ x in B, (u x - dyAv u n x) ∂vol1 ≤ ∫⁻ x in B, 4 * m x ∂vol1 := by
    rintro n _ ⟨S, -, rfl⟩
    rw [preimage_eq_iUnion, lintegral_iUnion (s := fun j : S => dyad (n + 1) j)
      (fun j => measurableSet_dyad (n + 1) j) (dyad_pairwise (n + 1) S),
      lintegral_iUnion (s := fun j : S => dyad (n + 1) j)
      (fun j => measurableSet_dyad (n + 1) j) (dyad_pairwise (n + 1) S)]
    refine tsum_le_tsum fun ⟨i, _⟩ => ?_
    change ∫⁻ x in dyad (n + 1) i, _ ∂vol1 ≤ ∫⁻ x in dyad (n + 1) i, _ ∂vol1
    by_cases hij : 0 ≤ i ∧ i < 2 ^ (n + 1)
    · have hsub : dyad (n + 1) i ⊆ dyad n (i / 2) := fun x hx => by
        change cell n x = i / 2
        rw [cell_succ, show cell (n + 1) x = i from hx]
      have hj1 : i / 2 < 2 ^ n := by
        have := hij.2
        rw [pow_succ] at this
        omega
      have hv := (vol1_dyad hij.1 hij.2).2
      have hpt : ∀ x ∈ dyad (n + 1) i, (∫⁻ y in dyad (n + 1) i, (u y - dyAv u n y) ∂vol1) /
          ENNReal.ofReal (1 / 2 ^ (n + 1)) ≤ 4 * m x := by
        intro x hx
        have h3 := (lintegral_mono_set hsub).trans
          (hQ n (i / 2) (by omega) hj1 x (hsub hx))
        refine ENNReal.div_le_of_le_mul (h3.trans (le_of_eq ?_))
        have e1 : ENNReal.ofReal (1 / 2 ^ n) = 2 * ENNReal.ofReal (1 / 2 ^ (n + 1)) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
          congr 1
          field_simp
          ring
        rw [e1]
        ring
      calc _ = ∫⁻ _ in dyad (n + 1) i, (∫⁻ y in dyad (n + 1) i, (u y - dyAv u n y) ∂vol1) /
            ENNReal.ofReal (1 / 2 ^ (n + 1)) ∂vol1 := by
            rw [setLIntegral_const, hv, ENNReal.div_mul_cancel
              (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]
        _ ≤ _ := setLIntegral_mono (hm.const_mul 4) hpt
    · rw [setLIntegral_measure_zero _ _ (dyad_disjoint_unit hij)]
      exact zero_le
  have h0 : ∀ x, dyAv u 0 x ≤ ∫⁻ y, u y ∂vol1 := fun x => by
    have := dyAv_le u 0 x
    rwa [pow_zero, ENNReal.ofReal_one, mul_one] at this
  have hbd : ∀ n, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ x, dyAv u n x ≤ K := fun n =>
    ⟨_, ENNReal.mul_ne_top hi ENNReal.ofReal_ne_top, dyAv_le u n⟩
  have hJ := fun J => hA.sharp_doob (hm.const_mul 4) hu h0 hosc' hbd hP1 J
  -- passage to the limit
  obtain ⟨R, hR⟩ : ∃ R, R = ENNReal.ofReal (2 ^ P * (P / (P - 1))) *
      nrm P vol1 fun x => 4 * m x + ∫⁻ y, u y ∂vol1 := ⟨_, rfl⟩
  rw [← hR] at hJ ⊢
  have hn : ∀ n, ∫⁻ x, dyAv u n x ^ P ∂vol1 ≤ R ^ P := by
    intro n
    rw [← nrm_rpow hP0]
    refine ENNReal.rpow_le_rpow (le_trans ?_ (hJ n)) hP0.le
    exact nrm_mono hP0.le (.of_forall fun x =>
      le_iSup (fun k : Fin (n + 1) => dyAv u k x) ⟨n, Nat.lt_succ_self n⟩)
  have hF : ∫⁻ x, u x ^ P ∂vol1 ≤ R ^ P := by
    calc _ = ∫⁻ x, liminf (fun n => dyAv u n x ^ P) atTop ∂vol1 := by
          refine lintegral_congr_ae ?_
          filter_upwards [tendsto_dyAv hu hi] with x hx
          exact ((ENNReal.continuous_rpow_const.tendsto (u x)).comp hx).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, dyAv u n x ^ P ∂vol1) atTop :=
          lintegral_liminf_le fun n => (hAm n).pow_const P
      _ ≤ R ^ P := by
          refine (liminf_le_liminf (.of_forall hn)).trans (le_of_eq ?_)
          exact liminf_const _
  calc nrm P vol1 u ≤ (R ^ P) ^ (1 / P) := ENNReal.rpow_le_rpow hF (by positivity)
    _ = R := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne', ENNReal.rpow_one]

end MaximalInequality

#print axioms MaximalInequality.dyadic_sharp
