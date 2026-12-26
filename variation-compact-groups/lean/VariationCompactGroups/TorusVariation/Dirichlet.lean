import VariationCompactGroups.TorusVariation.Variation

/-!
# Obstructions from a single coordinate (the Dirichlet kernel)

UNCONDITIONAL, from the section "Necessary conditions" of `variation-bounds`:
* `not_holds_of_lt_conjExp`: for EVERY enumeration the estimate (1.1) fails when `r < p'`;
* `not_holds_enum0_of_eq`: for the enumeration `TorusMaximal.enum0` it fails when `r = p'`.

Test functions: `P_M(θ) = ∑_{j=1}^M e^{2πijθ_1}`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusVariation

open TorusBasis TorusMaximal

open private emb_apply_fin exists_index from VariationCompactGroups.TorusBasis.CharacterBasis

/-! ## The polynomial `∑_{y ∈ A} χ_y` -/

/-- `∑_{y ∈ A} χ_y`. -/
def trig (A : Finset (ℕ →₀ ℤ)) (θ : ℕ → UnitAddCircle) : ℂ := ∑ y ∈ A, charInf y θ

theorem continuous_trig (A : Finset (ℕ →₀ ℤ)) : Continuous (trig A) :=
  continuous_finsetSum _ fun y _ => (charInf y).continuous

theorem memLp_trig (A : Finset (ℕ →₀ ℤ)) (p : ℝ≥0∞) : MemLp (trig A) p haarInf :=
  MemLp.of_bound (continuous_trig A).aestronglyMeasurable
    ‖(⟨_, continuous_trig A⟩ : C(ℕ → UnitAddCircle, ℂ))‖
    (.of_forall fun θ => ContinuousMap.norm_coe_le_norm ⟨_, continuous_trig A⟩ θ)

theorem fcoeff_trig [DecidableEq (ℕ →₀ ℤ)] (A : Finset (ℕ →₀ ℤ)) (z : ℕ →₀ ℤ) :
    fcoeff (trig A) z = if z ∈ A then 1 else 0 := by
  have e : ∀ x, trig A x * conj (charInf z x) = ∑ y ∈ A, charInf y x * conj (charInf z x) :=
    fun x => Finset.sum_mul _ _ _
  rw [fcoeff]
  simp only [e]
  rw [integral_finsetSum _ fun y _ =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]
  have h : ∀ y, ∫ x, charInf y x * conj (charInf z x) ∂haarInf = if y = z then 1 else 0 :=
    fun y => by rw [integral_charInf_mul_conj]; split_ifs <;> rfl
  simp only [h]
  rw [Finset.sum_ite_eq' A z fun _ => (1 : ℂ)]

theorem S_trig [DecidableEq (ℕ →₀ ℤ)] (A : Finset (ℕ →₀ ℤ)) (e : ℕ ≃ (ℕ →₀ ℤ)) (N : ℕ)
    (θ : ℕ → UnitAddCircle) :
    S e N (trig A) θ = ∑ l ∈ Finset.range N with e l ∈ A, charInf (e l) θ := by
  rw [S, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fcoeff_trig]
  split_ifs <;> simp

/-- In every order the single steps give variation at least `|A|^{1/r}` at every point. -/
theorem card_le_rVar {r : ℝ} (hr : 0 < r) (A : Finset (ℕ →₀ ℤ)) (e : ℕ ≃ (ℕ →₀ ℤ))
    (θ : ℕ → UnitAddCircle) :
    (A.card : ℝ≥0∞) ^ (1 / r) ≤ rVar r fun N : ℕ => S e N (trig A) θ := by
  classical
  refine le_trans (ENNReal.rpow_le_rpow ?_ (by positivity))
    (sum_le_rVar hr (fun N : ℕ => S e N (trig A) θ) monotone_id
      ((A.sup fun y => e.symm y) + 1))
  have h1 : ∀ i, ‖S e (id (i + 1)) (trig A) θ - S e (id i) (trig A) θ‖ₑ ^ r =
      if e i ∈ A then 1 else 0 := by
    intro i
    simp only [id]
    rw [S_trig, S_trig, Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ,
      add_sub_cancel_left]
    split_ifs
    · rw [← ofReal_norm, norm_charInf_apply, ENNReal.ofReal_one, ENNReal.one_rpow]
    · rw [eNorm_zero, ENNReal.zero_rpow_of_pos hr]
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : A.card ≤ ((Finset.range ((A.sup fun y => e.symm y) + 1)).filter
      fun i => e i ∈ A).card := by
    refine Finset.card_le_card_of_injOn e.symm (fun y hy => ?_) (e.symm.injective.injOn)
    have hy' : y ∈ A := hy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Equiv.apply_symm_apply]
    exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := fun y => e.symm y) hy'), hy'⟩
  exact_mod_cast h2

/-! ## The Dirichlet kernel -/

/-- `P_M(x) = ∑_{j=1}^M e^{2πijx}` on the circle. -/
def dir (M : ℕ) (x : UnitAddCircle) : ℂ := ∑ j ∈ Finset.range M, AddCircle.fourier (j + 1 : ℤ) x

theorem continuous_dir (M : ℕ) : Continuous (dir M) :=
  continuous_finsetSum _ fun _ _ => (AddCircle.fourier _).continuous

theorem fourier_succ (j : ℕ) (t : ℝ) : AddCircle.fourier (j + 1 : ℤ) (t : UnitAddCircle) =
    Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) ^ (j + 1) := by
  rw [AddCircle.fourier_coe_apply, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem norm_dir_le (M : ℕ) (x : UnitAddCircle) : ‖dir M x‖ ≤ M := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp only [AddCircle.fourier_apply, Circle.norm_coe, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

theorem norm_exp_sub_one (t : ℝ) :
    ‖Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  congr 3
  ring

/-- `(z - 1) P_h = z (z^h - 1)`. -/
theorem dir_mul (h : ℕ) (t : ℝ) :
    dir h (t : UnitAddCircle) * (Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) - 1) =
      Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((2 * Real.pi * (h * t) : ℝ) : ℂ)) - 1) := by
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := ⟨_, rfl⟩
  have h1 : Complex.exp (Complex.I * ((2 * Real.pi * (h * t) : ℝ) : ℂ)) = z ^ h := by
    rw [hz, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h2 : dir h (t : UnitAddCircle) = z * ∑ j ∈ Finset.range h, z ^ j := by
    rw [dir, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fourier_succ, ← hz, pow_succ']
  rw [h1, h2, ← hz, mul_assoc, geom_sum_mul]

theorem norm_exp_I (t : ℝ) :
    ‖Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- `|P_h(t)| |sin πt| = |sin πht|`. -/
theorem norm_dir_mul_sin (h : ℕ) (t : ℝ) :
    ‖dir h (t : UnitAddCircle)‖ * |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * (h * t))| := by
  have h1 := congrArg norm (dir_mul h t)
  rw [norm_mul, norm_mul, norm_exp_I, one_mul, norm_exp_sub_one, norm_exp_sub_one] at h1
  linarith

theorem two_mul_le_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 2 * t ≤ Real.sin (Real.pi * t) := by
  have hpi := Real.pi_pos
  have h := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith)
  calc 2 * t = 2 / Real.pi * (Real.pi * t) := by field_simp
    _ ≤ _ := h

/-- `|P_M(t)| ≤ 2M (1 + M|t|)^{-1}` for `|t| ≤ 1/2`. -/
theorem norm_dir_le' (M : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖dir M (t : UnitAddCircle)‖ ≤ 2 * M * (1 + ‖(M : ℝ) * t‖)⁻¹ := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 := norm_dir_le M (t : UnitAddCircle)
  have h2 : ‖dir M (t : UnitAddCircle)‖ * (2 * |t|) ≤ 1 := by
    have h3 : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
      have h4 := two_mul_le_sin (abs_nonneg t) ht
      rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at h4 ⊢
        exact h4.trans (le_abs_self _)
      · rw [h] at h4 ⊢
        rw [show Real.pi * -t = -(Real.pi * t) by ring, Real.sin_neg] at h4
        exact h4.trans (neg_le_abs _)
    calc _ ≤ ‖dir M (t : UnitAddCircle)‖ * |Real.sin (Real.pi * t)| :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = _ := norm_dir_mul_sin M t
      _ ≤ 1 := Real.abs_sin_le_one _
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  nlinarith [norm_nonneg (dir M (t : UnitAddCircle)), abs_nonneg t]

/-! ## Integrals over the circle -/

/-- The integral over `𝕋` with respect to Haar measure as an integral over `(-1/2, 1/2]`. -/
theorem lintegral_circle (G : UnitAddCircle → ℝ≥0∞) :
    ∫⁻ x, G x ∂AddCircle.haarAddCircle =
      ∫⁻ t in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), G (t : UnitAddCircle) := by
  have h := UnitAddCircle.lintegral_preimage (-(1 / 2 : ℝ)) G
  have h2 : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [h2] at h
  rw [← h]
  norm_num

/-- `‖P_M‖_p^p ≤ D M^{p-1}`, where `D` depends only on `p`. -/
theorem lintegral_dir_le {P : ℝ} (hP : 1 < P) : ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ M : ℕ, 1 ≤ M →
    ∫⁻ x, ‖dir M x‖ₑ ^ P ∂AddCircle.haarAddCircle ≤ D * ENNReal.ofReal ((M : ℝ) ^ (P - 1)) := by
  have hP0 : 0 < P := by linarith
  let g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal ((1 + ‖s‖) ^ (-P))
  obtain ⟨K, hK⟩ : ∃ K, K = ∫⁻ s, g s := ⟨_, rfl⟩
  have hKt : K ≠ ∞ := by
    rw [hK]
    exact (finite_integral_one_add_norm (E := ℝ) (r := P) (by simpa using hP)).ne
  refine ⟨ENNReal.ofReal (2 ^ P) * K, by finiteness, fun M hM => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hpt : ∀ t ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), ‖dir M (t : UnitAddCircle)‖ₑ ^ P ≤
      ENNReal.ofReal ((2 * M) ^ P) * g (M * t) := by
    intro t ht
    have h1 := norm_dir_le' M (abs_le.mpr ⟨ht.1.le, ht.2⟩)
    simp only [g]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (norm_nonneg _) h1 hP0.le).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
      Real.inv_rpow (by positivity)]
  have hg : Measurable g := by
    have : Continuous fun s : ℝ => (1 + ‖s‖) ^ (-P) :=
      (continuous_const.add continuous_norm).rpow_const fun s =>
        .inl (by
          have h1 := norm_nonneg s
          have h2 : (0 : ℝ) < 1 + ‖s‖ := by linarith
          exact h2.ne')
    exact this.measurable.ennreal_ofReal
  have hscale : ∫⁻ t, g (M * t) = ENNReal.ofReal (M : ℝ)⁻¹ * K := by
    have h := Measure.map_addHaar_smul (volume : Measure ℝ) hM0.ne'
    have h1 : ∫⁻ t, g (M * t) = ∫⁻ s, g s ∂(Measure.map (fun t : ℝ => (M : ℝ) • t) volume) := by
      rw [lintegral_map hg (measurable_const_smul _)]
      rfl
    rw [h1, h, lintegral_smul_measure, hK]
    simp only [Module.finrank_self, pow_one, smul_eq_mul]
    rw [abs_of_pos (by positivity)]
  rw [lintegral_circle]
  calc _ ≤ ∫⁻ t in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal ((2 * M) ^ P) * g (M * t) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ ≤ ∫⁻ t, ENNReal.ofReal ((2 * M) ^ P) * g (M * t) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ((2 * M) ^ P) * (ENNReal.ofReal (M : ℝ)⁻¹ * K) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hscale]
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_right_comm,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Real.mul_rpow (by norm_num) hM0.le, Real.rpow_sub_one hM0.ne', div_eq_mul_inv,
          mul_assoc]

/-! ## Test functions on `𝕋^ℕ` -/

/-- The frequencies `e_1, 2e_1, …, M e_1`. -/
def ray (M : ℕ) : Finset (ℕ →₀ ℤ) :=
  (Finset.range M).map ⟨fun j : ℕ => Finsupp.single 0 (j + 1 : ℤ), fun i j h => by
    have h1 := Finsupp.single_injective 0 h
    simpa using h1⟩

theorem card_ray (M : ℕ) : (ray M).card = M := by rw [ray, Finset.card_map, Finset.card_range]

theorem mem_ray {M : ℕ} {y : ℕ →₀ ℤ} :
    y ∈ ray M ↔ ∃ j < M, Finsupp.single 0 (j + 1 : ℤ) = y := by
  simp only [ray, Finset.mem_map, Finset.mem_range]
  exact Iff.rfl

theorem charInf_single (j : ℕ) (k : ℤ) (θ : ℕ → UnitAddCircle) :
    charInf (Finsupp.single j k) θ = AddCircle.fourier k (θ j) := by
  by_cases hk : k = 0
  · subst hk
    simp [charInf]
  · simp only [charInf, ContinuousMap.coe_mk]
    have hs : (Finsupp.single j k).support = {j} := by
      ext i
      rw [Finsupp.mem_support_iff, Finset.mem_singleton, Finsupp.single_apply]
      constructor
      · intro h
        by_contra h'
        exact h (ite_eq_right fun h2 => h' h2)
      · rintro rfl
        rwa [ite_eq_left rfl]
    rw [hs, Finset.prod_singleton, Finsupp.single_eq_same]

theorem trig_ray (M : ℕ) (θ : ℕ → UnitAddCircle) : trig (ray M) θ = dir M (θ 0) := by
  rw [trig, ray, Finset.sum_map, dir]
  exact Finset.sum_congr rfl fun j _ => charInf_single 0 _ θ

theorem measurePreserving_eval (j : ℕ) :
    MeasurePreserving (fun θ : ℕ → UnitAddCircle => θ j) haarInf AddCircle.haarAddCircle :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => (AddCircle.haarAddCircle : Measure UnitAddCircle)) j

/-- From `Holds` and the kernel estimate: `∫ V^r(S_N P_M)^p ≤ D M^{p-1}`. -/
theorem holds_dir {e : ℕ ≃ (ℕ →₀ ℤ)} {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞)
    (h : Holds e p r) : ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ M : ℕ, 1 ≤ M →
      ∫⁻ θ, (rVar r fun N : ℕ => S e N (trig (ray M)) θ) ^ p.toReal ∂haarInf ≤
        D * ENNReal.ofReal ((M : ℝ) ^ (p.toReal - 1)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 < p.toReal := Burkholder.one_lt_toReal hp1 hp.ne
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD, hdir⟩ := lintegral_dir_le hP1
  refine ⟨ENNReal.ofReal C ^ p.toReal * D, by finiteness, fun M hM => ?_⟩
  have hm : Measurable fun θ => rVar r fun N : ℕ => S e N (trig (ray M)) θ :=
    measurable_rVar r fun N => (continuous_S e N _).measurable
  have h1 := hC _ (memLp_trig (ray M) p)
  rw [eLpNorm_eq_nrm hp0 hp.ne hm.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne (memLp_trig (ray M) p).aestronglyMeasurable] at h1
  have h2 := ENNReal.rpow_le_rpow h1 hP0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le, nrm_rpow hP0, nrm_rpow hP0] at h2
  simp only [eNorm_eq_self, trig_ray] at h2
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl (le_trans (le_of_eq ?_) (hdir M hM))
  exact (measurePreserving_eval 0).lintegral_comp
    (f := fun x => ‖dir M x‖ₑ ^ p.toReal) ((continuous_dir M).measurable.eNorm.pow_const _)

/-- No finite constant bounds a function increasing to infinity. -/
theorem false_of_tendsto {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) {D : ℝ≥0∞} (hD : D ≠ ∞)
    {M₀ : ℕ} (h : ∀ M ≥ M₀, ENNReal.ofReal (u M) ≤ D) : False := by
  obtain ⟨M, hM, hM0⟩ := ((hu.eventually_gt_atTop D.toReal).and (eventually_ge_atTop M₀)).exists
  have h1 := h M hM0
  rw [← ENNReal.ofReal_toReal hD, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
  linarith

/-- **`r < p'` in every order**: the estimate (1.1) fails. -/
theorem not_holds_of_lt_conjExp (e : ℕ ≃ (ℕ →₀ ℤ)) {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞)
    (hr : 1 ≤ r) (hrp : r < conjExp p) : ¬ Holds e p r := by
  intro h
  have hP1 : 1 < p.toReal := Burkholder.one_lt_toReal hp1 hp.ne
  have hr0 : 0 < r := by linarith
  obtain ⟨P, hP⟩ : ∃ P, P = p.toReal := ⟨_, rfl⟩
  obtain ⟨D, hD, hdir⟩ := holds_dir hp1 hp h
  rw [conjExp, ← hP] at hrp
  rw [← hP] at hdir hP1
  have hexp : 0 < P / r - (P - 1) := by
    rw [lt_div_iff₀ (by linarith)] at hrp
    rw [sub_pos, lt_div_iff₀ hr0]
    linarith
  have hu : Tendsto (fun M : ℕ => (M : ℝ) ^ (P / r - (P - 1))) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  refine false_of_tendsto hu hD (M₀ := 1) fun M hM => ?_
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ENNReal.ofReal ((M : ℝ) ^ (P / r)) ≤ D * ENNReal.ofReal ((M : ℝ) ^ (P - 1)) := by
    refine le_trans ?_ (hdir M hM)
    have h2 : ∀ θ, ENNReal.ofReal ((M : ℝ) ^ (P / r)) ≤
        (rVar r fun N : ℕ => S e N (trig (ray M)) θ) ^ P := by
      intro θ
      have h3 := ENNReal.rpow_le_rpow (card_le_rVar hr0 (ray M) e θ) (by linarith : (0 : ℝ) ≤ P)
      refine le_trans (le_of_eq ?_) h3
      rw [card_ray, ← ENNReal.rpow_mul, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_pos hM0]
      congr 2
      ring
    calc _ = ∫⁻ _θ, ENNReal.ofReal ((M : ℝ) ^ (P / r)) ∂haarInf := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono h2
  rw [Real.rpow_sub hM0, ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.div_le_of_le_mul h1

/-! ## The line `r = p'` for the enumeration `enum0` -/

/-- `j e_1 ∈ F_{k+1}` if and only if `|j| ≤ N_k`: the condition at the root and zeros further on. -/
theorem single_mem_Gset (k : ℕ) (j : ℤ) :
    Finsupp.single 0 j ∈ Gset (k + 1) ↔ |j| ≤ (NN k : ℤ) := by
  let x : Fin (k + 1) → ℤ := fun i => if (i : ℕ) = 0 then j else 0
  have hx : emb (k + 1) x = Finsupp.single 0 j := by
    ext i
    rw [emb_apply, Finsupp.single_apply]
    by_cases hi : i = 0
    · subst hi
      simp [x]
    · simp [x, hi]
  have hroot : (D k).M [] = NN k := by rw [← (D k).c_one, (D k).r_one]
  rw [← hx, Gset, Finset.mem_map' (emb (k + 1)), Set.Finite.mem_toFinset]
  constructor
  · intro h
    have h1 := h 0 (Nat.succ_pos k)
    simpa [x, pre, hroot] using h1
  · intro h i hi
    by_cases h0 : i = 0
    · subst h0
      simpa [x, pre, hroot] using h
    · simp only [x, h0, ite_false, abs_zero]
      exact Int.natCast_nonneg _

/-- The position of the frequency `(j+1) e_1` in the enumeration `enum0`. -/
def place (j : ℕ) : ℕ := enum0.symm (Finsupp.single 0 (j + 1 : ℤ))

/-- The positive multiples of `e_1` occur in `enum0` in increasing order. -/
theorem place_strictMono : StrictMono place := by
  intro i j hij
  by_contra hle
  have hne : place i ≠ place j := fun h => by
    have h1 := Finsupp.single_injective 0 (enum0.symm.injective h)
    simp only [add_left_inj, Nat.cast_inj] at h1
    omega
  have hlt : place j < place i := lt_of_le_of_ne (not_lt.mp hle) hne.symm
  have h := enum0_lt hlt
  simp only [place, Equiv.apply_symm_apply] at h
  have hsub : ∀ k, Finsupp.single 0 (j + 1 : ℤ) ∈ Gset (k + 1) →
      Finsupp.single 0 (i + 1 : ℤ) ∈ Gset (k + 1) := by
    intro k hk
    rw [single_mem_Gset, abs_of_nonneg (by positivity)] at hk ⊢
    omega
  rcases h with h | ⟨-, h⟩
  · have h1 := (Finset.mem_sdiff.mp (mem_block_iff.mpr
      (rfl : bn (Finsupp.single 0 (j + 1 : ℤ)) = _))).1
    have h2 := bn_lt_iff.mpr (hsub _ h1)
    omega
  · have h1 : toLex (Finsupp.single (0 : ℕ) (i + 1 : ℤ)) < toLex (Finsupp.single 0 (j + 1 : ℤ)) :=
      Finsupp.Lex.lt_iff.mpr ⟨0, fun l hl => absurd hl (Nat.not_lt_zero l), by
        change (Finsupp.single (0 : ℕ) (i + 1 : ℤ)) 0 < (Finsupp.single (0 : ℕ) (j + 1 : ℤ)) 0
        rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
        omega⟩
    exact absurd h (not_le_of_gt h1)

/-- The partial sum of `P_M` just before `(j+1) e_1` is `P_j`, `j ≤ M`. -/
theorem S_place {M j : ℕ} (hj : j ≤ M) (θ : ℕ → UnitAddCircle) :
    S enum0 (place j) (trig (ray M)) θ = dir j (θ 0) := by
  classical
  rw [S_trig, dir]
  symm
  refine Finset.sum_nbij place (fun i hi => ?_) (place_strictMono.injective.injOn)
    (fun l hl => ?_) fun i _ => ?_
  · rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨place_strictMono hi, mem_ray.mpr ⟨i, by omega, ?_⟩⟩
    rw [place, Equiv.apply_symm_apply]
  · have hl' := Finset.mem_filter.mp (Finset.mem_coe.mp hl)
    obtain ⟨i, -, hi⟩ := mem_ray.mp hl'.2
    have hil : place i = l := by rw [place, hi, Equiv.symm_apply_apply]
    refine ⟨i, ?_, hil⟩
    rw [Finset.coe_range, Set.mem_Iio]
    have h1 := Finset.mem_range.mp hl'.1
    rw [← hil] at h1
    exact place_strictMono.lt_iff_lt.mp h1
  · rw [place, Equiv.apply_symm_apply, charInf_single]

/-- `P_{m+h} - P_m = e^{2πimx} P_h`. -/
theorem norm_dir_sub (m h : ℕ) (x : UnitAddCircle) : ‖dir (m + h) x - dir m x‖ = ‖dir h x‖ := by
  have e : dir (m + h) x - dir m x = AddCircle.fourier (m : ℤ) x * dir h x := by
    simp only [dir]
    rw [Finset.sum_range_add, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← AddCircle.fourier_add]
    congr 2
  rw [e, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]

/-- **Lower bound for the variation**: for `1/M ≤ x ≤ 1/8`
`V^r(S_N P_M) ≥ (2Mx)^{1/r} / (4πx)`. -/
theorem rVar_dir_ge {r : ℝ} (hr : 0 < r) {M : ℕ} {t : ℝ} (h1 : (1 : ℝ) ≤ M * t) (h0 : 0 < t)
    (h8 : t ≤ 1 / 8) (θ : ℕ → UnitAddCircle) (hθ : θ 0 = (t : UnitAddCircle)) :
    ENNReal.ofReal ((2 * M * t) ^ (1 / r) * (4 * Real.pi * t)⁻¹) ≤
      rVar r fun N : ℕ => S enum0 N (trig (ray M)) θ := by
  have hpi := Real.pi_pos
  -- `h = ⌊1/(4t)⌋`
  obtain ⟨h, hhdef⟩ : ∃ h, h = ⌊1 / (4 * t)⌋₊ := ⟨_, rfl⟩
  have hq : 2 ≤ 1 / (4 * t) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hh1 : (h : ℝ) ≤ 1 / (4 * t) := hhdef ▸ Nat.floor_le (by positivity)
  have hh2 : 1 / (4 * t) < h + 1 := hhdef ▸ Nat.lt_floor_add_one _
  have hht1 : (h : ℝ) * t ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hh1
    linarith
  have hht2 : 1 / 8 ≤ (h : ℝ) * t := by
    rw [div_lt_iff₀ (by positivity)] at hh2
    linarith
  have hh0 : 0 < h := by
    by_contra h'
    rw [Nat.eq_zero_of_not_pos h'] at hht2
    norm_num at hht2
  have hh0' : (0 : ℝ) < h := by exact_mod_cast hh0
  -- `n = ⌊M/h⌋` full groups
  obtain ⟨n, hn⟩ : ∃ n, n = M / h := ⟨_, rfl⟩
  have hnM : n * h ≤ M := hn ▸ Nat.div_mul_le_self M h
  have hn2 : 2 * M * t ≤ n := by
    have h2 : M < (n + 1) * h := by
      rw [hn, Nat.add_mul, one_mul]
      have := Nat.lt_div_mul_add (a := M) hh0
      omega
    have h3 : (M : ℝ) < (n + 1) * h := by exact_mod_cast h2
    have h4 : (4 : ℝ) * (M * t) < n + 1 := by
      have h5 : (M : ℝ) * t < (n + 1) * (h * t) := by
        have := mul_lt_mul_of_pos_right h3 h0
        linarith
      have h6 : ((n : ℝ) + 1) * (h * t) ≤ (n + 1) * (1 / 4) :=
        mul_le_mul_of_nonneg_left hht1 (by positivity)
      linarith
    linarith
  -- increments
  have hinc : ∀ i < n, ENNReal.ofReal (4 * Real.pi * t)⁻¹ ≤
      ‖S enum0 (place ((i + 1) * h)) (trig (ray M)) θ -
        S enum0 (place (i * h)) (trig (ray M)) θ‖ₑ := by
    intro i hi
    have hi1 : (i + 1) * h ≤ M := (Nat.mul_le_mul_right h hi).trans hnM
    rw [S_place hi1, S_place ((Nat.mul_le_mul_right h (Nat.le_succ i)).trans hi1), hθ,
      ← ofReal_norm, add_mul, one_mul, norm_dir_sub]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := norm_dir_mul_sin h t
    have h3 : 2 * (h * t) ≤ Real.sin (Real.pi * (h * t)) :=
      two_mul_le_sin (by positivity) (by linarith)
    have h4 : |Real.sin (Real.pi * t)| ≤ Real.pi * t := by
      have := Real.abs_sin_le_abs (x := Real.pi * t)
      rwa [abs_of_pos (by positivity : 0 < Real.pi * t)] at this
    have h5 : 1 / 4 ≤ ‖dir h (t : UnitAddCircle)‖ * (Real.pi * t) := by
      calc (1 : ℝ) / 4 ≤ |Real.sin (Real.pi * (h * t))| := by
            refine le_trans ?_ (le_abs_self _)
            linarith
        _ = _ := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hu : Monotone fun i : ℕ => place (i * h) := fun a b hab =>
    place_strictMono.monotone (Nat.mul_le_mul_right h hab)
  refine le_trans ?_ (sum_le_rVar hr (fun N : ℕ => S enum0 N (trig (ray M)) θ) hu n)
  calc ENNReal.ofReal ((2 * M * t) ^ (1 / r) * (4 * Real.pi * t)⁻¹)
      ≤ (n * ENNReal.ofReal (4 * Real.pi * t)⁻¹ ^ r) ^ (1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hr.ne', ENNReal.rpow_one, ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' ?_ le_rfl
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hn2
    _ = (∑ _i ∈ Finset.range n, ENNReal.ofReal (4 * Real.pi * t)⁻¹ ^ r) ^ (1 / r) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i hi =>
        ENNReal.rpow_le_rpow (hinc i (Finset.mem_range.mp hi)) hr.le) (by positivity)

/-- **The line `r = p'` for the enumeration `enum0`**: the estimate (1.1) fails. -/
theorem not_holds_enum0_of_eq {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞)
    (hrp : r = conjExp p) : ¬ Holds enum0 p r := by
  intro h
  have hP1 : 1 < p.toReal := Burkholder.one_lt_toReal hp1 hp.ne
  have hpi := Real.pi_pos
  obtain ⟨P, hP⟩ : ∃ P, P = p.toReal := ⟨_, rfl⟩
  obtain ⟨D, hD, hdir⟩ := holds_dir hp1 hp h
  rw [conjExp, ← hP] at hrp
  rw [← hP] at hdir hP1
  have hP0 : 0 < P := by linarith
  have hr0 : 0 < r := by rw [hrp]; exact div_pos hP0 (by linarith)
  have hexp : 1 / r * P = P - 1 := by rw [hrp]; field_simp
  let c : ℝ := 2 ^ (P - 1) * (4 * Real.pi) ^ (-P)
  have hc : 0 < c := by positivity
  -- lower bound for the integral
  have hlow : ∀ M : ℕ, 8 < M → ENNReal.ofReal (c * (M : ℝ) ^ (P - 1) * Real.log (M / 8)) ≤
      ∫⁻ θ, (rVar r fun N : ℕ => S enum0 N (trig (ray M)) θ) ^ P ∂haarInf := by
    intro M hM
    have hM8 : (8 : ℝ) < M := by exact_mod_cast hM
    have hM0 : (0 : ℝ) < M := by linarith
    have hab : (1 : ℝ) / M ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hM8.le
    -- the lower function on the circle
    let I : Set ℝ := Set.Ioc (1 / (M : ℝ)) (1 / 8)
    let g : ℝ → ℝ := fun t => c * (M : ℝ) ^ (P - 1) * t⁻¹
    let W : UnitAddCircle → ℝ≥0∞ := fun x =>
      ⨅ (θ : ℕ → UnitAddCircle) (_ : θ 0 = x), (rVar r fun N : ℕ => S enum0 N (trig (ray M)) θ) ^ P
    -- the value depends only on `θ 0`
    have hdep : ∀ θ : ℕ → UnitAddCircle, ∀ N, S enum0 N (trig (ray M)) θ =
        S enum0 N (trig (ray M)) (fun _ => θ 0) := by
      classical
      intro θ N
      rw [S_trig, S_trig]
      refine Finset.sum_congr rfl fun l hl => ?_
      obtain ⟨j, -, hj⟩ := mem_ray.mp (Finset.mem_filter.mp hl).2
      rw [← hj, charInf_single, charInf_single]
    let G : UnitAddCircle → ℝ≥0∞ := fun x =>
      (rVar r fun N : ℕ => S enum0 N (trig (ray M)) (fun _ => x)) ^ P
    have hGm : Measurable G := (measurable_rVar r fun N =>
      ((continuous_S enum0 N _).comp (continuous_pi fun _ => continuous_id)).measurable).pow_const _
    have e1 : ∫⁻ θ, (rVar r fun N : ℕ => S enum0 N (trig (ray M)) θ) ^ P ∂haarInf =
        ∫⁻ x, G x ∂AddCircle.haarAddCircle := by
      rw [← (measurePreserving_eval 0).lintegral_comp hGm]
      refine lintegral_congr fun θ => ?_
      simp only [G]
      congr 2
      funext N
      exact hdep θ N
    rw [e1, lintegral_circle]
    have hsub : I ⊆ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
      refine Set.Ioc_subset_Ioc ?_ (by norm_num)
      have : (0 : ℝ) < 1 / M := by positivity
      linarith
    refine le_trans ?_ (lintegral_mono_set hsub)
    have hpt : ∀ t ∈ I, ENNReal.ofReal (g t) ≤ G (t : UnitAddCircle) := by
      intro t ht
      have ht0 : 0 < t := lt_trans (by positivity) ht.1
      have h1 : (1 : ℝ) ≤ M * t := by
        have := ht.1.le
        rw [div_le_iff₀ hM0] at this
        linarith
      have h2 := ENNReal.rpow_le_rpow
        (rVar_dir_ge hr0 h1 ht0 ht.2 (fun _ => (t : UnitAddCircle)) rfl) hP0.le
      refine le_trans (le_of_eq ?_) h2
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hP0.le]
      congr 1
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), hexp,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        Real.mul_rpow (x := 2 * (M : ℝ)) (by positivity) ht0.le,
        Real.mul_rpow (by norm_num) hM0.le, Real.mul_rpow (by positivity) ht0.le]
      simp only [g, c]
      have h3 : t ^ (P - 1) * t ^ (-P) = t⁻¹ := by
        rw [← Real.rpow_add ht0, show P - 1 + -P = -1 by ring, Real.rpow_neg_one]
      rw [← h3]
      ring
    refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_Ioc hpt)
    -- `∫_{1/M}^{1/8} dt/t = log(M/8)`
    have h0I : (0 : ℝ) < 1 / M := by positivity
    have hii : IntervalIntegrable g volume (1 / (M : ℝ)) (1 / 8) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_const.mul
        (continuousOn_inv₀.mono fun t ht => ?_))
      exact (h0I.trans_le ht.1).ne'
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hii)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht => by
        have : 0 < t := h0I.trans ht.1
        simp only [g, Pi.zero_apply]
        positivity)), ← intervalIntegral.integral_of_le hab]
    congr 1
    simp only [g]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h0I (by norm_num)]
    congr 2
    field_simp
  -- contradiction
  have hu : Tendsto (fun M : ℕ => c * Real.log ((M : ℝ) / 8)) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).const_mul_atTop hc
  refine false_of_tendsto hu hD (M₀ := 9) fun M hM => ?_
  have hM0 : (0 : ℝ) < M := by
    have : (9 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have h1 := (hlow M (by omega)).trans (hdir M (by omega))
  have h2 : (0 : ℝ) < (M : ℝ) ^ (P - 1) := by positivity
  have h3 : c * (M : ℝ) ^ (P - 1) * Real.log (M / 8) =
      c * Real.log (M / 8) * (M : ℝ) ^ (P - 1) := by ring
  have h4 : 0 ≤ c * Real.log ((M : ℝ) / 8) := by
    refine mul_nonneg hc.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ (by norm_num)]
    have : (9 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  rw [h3, ENNReal.ofReal_mul h4] at h1
  exact (ENNReal.mul_le_mul_iff_left (by simpa using h2) ENNReal.ofReal_ne_top).mp h1

end TorusVariation
