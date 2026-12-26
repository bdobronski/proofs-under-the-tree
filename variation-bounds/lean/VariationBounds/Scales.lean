import VariationBounds.Variation

/-!
# Variation along the scales and along the endpoints of blocks

* `rVar_integral_le`: `V^r(E x) ≤ E V^r(x)` (conditional Jensen in the proof of Lemma 4.1,
  `lem:anchor`);
* `var_U_le`: `‖V^r(U_m f : 0 ≤ m ≤ L)‖_p ≤ C ‖f‖_p` (Lemma 4.1), with `LepingleTheorem` as a
  hypothesis;
* `square_W_le`: `‖(∑_k |W_k f|²)^{1/2}‖_p ≤ C ‖f‖_p` (4.1, `eq:errorSquare`), from Khintchine's
  inequality;
* `var_endpoints_le`: `‖V^r(A_k f : 0 ≤ k ≤ d)‖_p ≤ C ‖f‖_p`, with `LepingleTheorem` as a hypothesis.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace VariationBounds

open CharacterBasis MaximalInequality

open private mult_zero_symbol from CharacterBasis.Sets

/-! ## Jensen's inequality for the variation -/

/-- `‖(∫ v_j)_j‖_{ℓ^r} ≤ ∫ ‖(v_j)_j‖_{ℓ^r}` for finitely many components. -/
theorem lr_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℝ} (hr : 1 ≤ r) {J : ℕ}
    {v : Fin J → Ω → ℂ} (hv : ∀ j, Integrable (v j) μ) :
    (∑ j, ‖∫ ω, v j ω ∂μ‖ₑ ^ r) ^ (1 / r) ≤ ∫⁻ ω, (∑ j, ‖v j ω‖ₑ ^ r) ^ (1 / r) ∂μ := by
  have hr0 : 0 < r := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0∞, q = ENNReal.ofReal r := ⟨_, rfl⟩
  have hqr : q.toReal = r := by rw [hq, ENNReal.toReal_ofReal hr0.le]
  have hfact : Fact (1 ≤ q) := ⟨by
    rw [hq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr⟩
  have hnorm : ∀ x : PiLp q fun _ : Fin J => ℂ, ‖x‖ₑ = (∑ j, ‖x j‖ₑ ^ r) ^ (1 / r) := by
    intro x
    rw [← ofReal_norm, PiLp.norm_eq_sum (by rw [hqr]; exact hr0), hqr,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun j _ =>
        Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm]
  let Y : Ω → PiLp q fun _ : Fin J => ℂ := fun ω => WithLp.toLp q fun j => v j ω
  have hY : Integrable Y μ :=
    (PiLp.continuousLinearEquiv q ℂ fun _ : Fin J => ℂ).symm.toContinuousLinearMap.integrable_comp
      (Integrable.of_eval hv)
  have hI : ∀ j, (∫ ω, Y ω ∂μ) j = ∫ ω, v j ω ∂μ := fun j =>
    ((PiLp.proj (𝕜 := ℂ) q (fun _ : Fin J => ℂ) j).integral_comp_comm hY).symm
  have h := eNorm_integral_le_lintegral_eNorm (μ := μ) Y
  simp only [hnorm, hI] at h
  exact h

/-- **Jensen's inequality for the variation**: `V^r(∫ x_i dμ) ≤ ∫ V^r(x_i) dμ`. -/
theorem rVar_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℝ} (hr : 1 ≤ r)
    {I : Type*} [LinearOrder I] {x : I → Ω → ℂ} (hx : ∀ i, Integrable (x i) μ) :
    rVar r (fun i => ∫ ω, x i ω ∂μ) ≤ ∫⁻ ω, rVar r (fun i => x i ω) ∂μ := by
  refine iSup_le fun J => iSup_le fun t => iSup_le fun ht => ?_
  have e : ∀ j : Fin J, ∫ ω, x (t j.succ) ω ∂μ - ∫ ω, x (t j.castSucc) ω ∂μ =
      ∫ ω, (x (t j.succ) ω - x (t j.castSucc) ω) ∂μ := fun j =>
    (integral_sub (hx _) (hx _)).symm
  simp only [e]
  refine (lr_integral_le hr fun j => (hx (t j.succ)).sub (hx (t j.castSucc))).trans
    (lintegral_mono fun ω => ?_)
  exact le_iSup_of_le J (le_iSup_of_le t (le_iSup_of_le ht le_rfl))

/-! ## Lépingle's inequality for a complex martingale -/

theorem rVar_ofReal {I : Type*} [Preorder I] (r : ℝ) (x : I → ℝ) :
    rVar r (fun i => (x i : ℂ)) = rVar r x := by
  have h : ∀ i j, ‖(x i : ℂ) - (x j : ℂ)‖ₑ = ‖x i - x j‖ₑ := fun i j => by
    rw [← Complex.ofReal_sub, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  simp only [rVar, h]

/-- Lépingle's inequality for complex martingales, in terms of the norms `nrm`. -/
theorem lepingle_complex (hL : LepingleTheorem) {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞)
    (hr : 2 < r) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℂ), Martingale X ℱ μ →
      (∀ j, MemLp (X j) p μ) → ∀ n : ℕ,
      nrm p.toReal μ (fun ω => rVar r fun j : Fin (n + 1) => X j ω) ≤
        C * nrm p.toReal μ fun ω => ‖X n ω‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨C, hC⟩ := hL p r hp1 hp hr
  refine ⟨ENNReal.ofReal C + ENNReal.ofReal C, by finiteness, fun Ω mΩ μ _ ℱ X hX hXL n => ?_⟩
  have hint : ∀ j, Integrable (X j) μ := fun j => (hXL j).integrable hp1.le
  -- real and imaginary parts
  have key : ∀ ℓ : ℂ →L[ℝ] ℝ, (∀ z, ‖ℓ z‖ ≤ ‖z‖) →
      nrm p.toReal μ (fun ω => rVar r fun j : Fin (n + 1) => ℓ (X j ω)) ≤
        ENNReal.ofReal C * nrm p.toReal μ fun ω => ‖X n ω‖ₑ := by
    intro ℓ hℓ
    have hm : Martingale (fun j ω => ℓ (X j ω)) ℱ μ :=
      ⟨fun j => ℓ.continuous.comp_stronglyMeasurable (hX.stronglyAdapted j), fun {i j} hij =>
        (ℓ.comp_condExp_comm (hint j)).symm.trans ((hX.condExp_ae_eq hij).fun_comp ℓ)⟩
    have hmL : ∀ j, MemLp (fun ω => ℓ (X j ω)) p μ := fun j => (hXL j).of_le
      (ℓ.continuous.comp_aestronglyMeasurable (hXL j).aestronglyMeasurable)
      (.of_forall fun ω => hℓ _)
    have h := hC Ω μ ℱ _ hm hmL n
    have hmv : Measurable fun ω => rVar r fun j : Fin (n + 1) => ℓ (X j ω) :=
      measurable_rVar r fun j => ((hm.stronglyAdapted j).mono (ℱ.le j)).measurable
    rw [eLpNorm_eq_nrm hp0 hp.ne hmv.aestronglyMeasurable,
      eLpNorm_eq_nrm hp0 hp.ne (hmL n).aestronglyMeasurable] at h
    simp only [eNorm_eq_self] at h
    refine h.trans (mul_le_mul' le_rfl (nrm_mono hP0.le (.of_forall fun ω => ?_)))
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hℓ _)
  have h1 := key Complex.reCLM Complex.abs_re_le_norm
  have h2 := key Complex.imCLM Complex.abs_im_le_norm
  have hXm : ∀ j, Measurable (X j) := fun j => ((hX.stronglyAdapted j).mono (ℱ.le j)).measurable
  have hm1 : Measurable fun ω => rVar r fun j : Fin (n + 1) => Complex.reCLM (X j ω) :=
    measurable_rVar r fun j => Complex.reCLM.continuous.measurable.comp (hXm j)
  have hm2 : Measurable fun ω => rVar r fun j : Fin (n + 1) => Complex.imCLM (X j ω) :=
    measurable_rVar r fun j => Complex.imCLM.continuous.measurable.comp (hXm j)
  have hpt : ∀ ω, (rVar r fun j : Fin (n + 1) => X j ω) ≤
      (rVar r fun j : Fin (n + 1) => Complex.reCLM (X j ω)) +
        rVar r fun j : Fin (n + 1) => Complex.imCLM (X j ω) := by
    intro ω
    have e : (fun j : Fin (n + 1) => X j ω) = fun j : Fin (n + 1) =>
        ((Complex.reCLM (X j ω) : ℝ) : ℂ) + Complex.I * ((Complex.imCLM (X j ω) : ℝ) : ℂ) := by
      funext j
      rw [mul_comm]
      exact (Complex.re_add_im _).symm
    rw [e]
    refine (rVar_add_le (by linarith) _ _).trans (add_le_add ?_ ?_)
    · rw [rVar_ofReal]
    · refine le_of_eq (((varNorm r (by linarith)).unimod (Fin (n + 1))
        (fun j => ((Complex.imCLM (X j ω) : ℝ) : ℂ)) Complex.I Complex.norm_I).trans ?_)
      exact rVar_ofReal r fun j : Fin (n + 1) => Complex.imCLM (X j ω)
  calc _ ≤ _ := nrm_mono hP0.le (.of_forall hpt)
    _ ≤ _ := nrm_add_le hP1 hm1.aemeasurable hm2.aemeasurable
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by rw [add_mul]

/-- **Lemma 4.1** (`lem:anchor`): `‖V^r(U_m f : 0 ≤ m ≤ L)‖_p ≤ C ‖f‖_p`, `U_0 = 0`. -/
theorem var_U_le (hL : LepingleTheorem) {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞)
    (hr : 2 < r) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {n L : ℕ} {φ : ℕ → (Fin n → ℤ) → ℝ}, Scales φ L →
      ∀ f : C(Fin n → UnitAddCircle, ℂ), IsTrigPoly f →
      nrm p.toReal (haarN n) (fun z => rVar r fun m : Fin (L + 1) => mult (symU φ L m) f z) ≤
        C * nrm p.toReal (haarN n) fun z => ‖f z‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨C, hC, h⟩ := lepingle_complex hL hp1 hp hr
  refine ⟨C + 2, by finiteness, fun {n L φ} hφ f hf => ?_⟩
  obtain ⟨𝒟⟩ := hφ.dilation hf
  -- the sequence `0, X_0, X_1, …, X_{L-1}`
  let x : Fin (L + 1) → 𝒟.Ω → ℂ := fun m ω => if (m : ℕ) = 0 then 0 else 𝒟.X (m - 1) ω
  have hxm : ∀ m, Measurable (x m) := fun m => by
    simp only [x]
    split_ifs
    exacts [measurable_const, 𝒟.measurable_X _]
  have hGm : Measurable fun ω => rVar r fun m => x m ω := measurable_rVar r hxm
  have hU : ∀ z, (rVar r fun m : Fin (L + 1) => mult (symU φ L m) f z) ≤
      ∫⁻ ω, rVar r (fun m => x m (𝒟.σ z ω)) ∂𝒟.μ := by
    intro z
    have hxi : ∀ m, Integrable (fun ω => x m (𝒟.σ z ω)) 𝒟.μ := fun m => by
      simp only [x]
      split_ifs
      exacts [integrable_zero _ _ _, 𝒟.int_σ _ z]
    refine le_trans (le_of_eq ?_) (rVar_integral_le hr1 hxi)
    congr 1
    funext m
    simp only [x]
    split_ifs with hm
    · have e : symU φ L m = fun _ => 0 := by
        rw [hm]
        exact funext fun y => symU_zero y
      rw [e, mult_zero_symbol, integral_zero]
      rfl
    · rw [𝒟.avg]
      congr 3
      omega
  have h1 := 𝒟.nrm_le hP1 hGm hU
  -- `V^r(0, X_0, …) ≤ V^r(X_0, X_1, …) + 2 |X_0|`
  have h2 : ∀ ω, (rVar r fun m => x m ω) ≤
      (rVar r fun j : Fin (L + 1) => 𝒟.X j ω) + 2 * ‖𝒟.X 0 ω‖ₑ := by
    intro ω
    have e : (fun m => x m ω) = fun m : Fin (L + 1) =>
        𝒟.X (m - 1 : ℕ) ω + if m = 0 then -𝒟.X 0 ω else 0 := by
      funext m
      simp only [x, Fin.ext_iff, Fin.val_zero]
      split_ifs with hm
      · rw [hm]
        simp
      · rw [add_zero]
    rw [e]
    refine (rVar_add_le hr1 _ _).trans (add_le_add ?_ ?_)
    · have hmono : Monotone fun m : Fin (L + 1) => (⟨m - 1, by omega⟩ : Fin (L + 1)) :=
        fun a b hab => by
          have : (a : ℕ) ≤ b := hab
          rw [Fin.mk_le_mk]
          omega
      exact rVar_comp_le hr0 hmono fun j : Fin (L + 1) => 𝒟.X j ω
    · refine (rVar_le_two_mul hr1 _).trans (mul_le_mul' le_rfl (le_of_eq ?_))
      rw [Finset.sum_eq_single (0 : Fin (L + 1))]
      · rw [ite_eq_left rfl, eNorm_neg, ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne',
          ENNReal.rpow_one]
      · intro m _ hm
        rw [ite_eq_right hm, eNorm_zero, ENNReal.zero_rpow_of_pos hr0]
      · exact fun h => absurd (Finset.mem_univ _) h
  have h3 := h 𝒟.Ω 𝒟.μ 𝒟.ℱ 𝒟.X 𝒟.mart (𝒟.memLp p) L
  have h4 : nrm p.toReal 𝒟.μ (fun ω => ‖𝒟.X 0 ω‖ₑ) ≤ nrm p.toReal 𝒟.μ fun ω => ‖𝒟.X L ω‖ₑ := by
    rw [← eLpNorm_eq_nrm hp0 hp.ne (𝒟.measurable_X 0).aestronglyMeasurable,
      ← eLpNorm_eq_nrm hp0 hp.ne (𝒟.measurable_X L).aestronglyMeasurable,
      ← eLpNorm_congr_ae (𝒟.mart.condExp_ae_eq (Nat.zero_le L))]
    exact eLpNorm_condExp_le_eLpNorm _ hp1.le
  rw [𝒟.nrm_last] at h3 h4
  have hm1 : Measurable fun ω => rVar r fun j : Fin (L + 1) => 𝒟.X j ω :=
    measurable_rVar r fun j => 𝒟.measurable_X j
  have hm2 : Measurable fun ω => ‖𝒟.X 0 ω‖ₑ := (𝒟.measurable_X 0).eNorm
  calc _ ≤ _ := h1
    _ ≤ _ := nrm_mono hP0.le (.of_forall h2)
    _ ≤ _ := nrm_add_le hP1 hm1.aemeasurable (hm2.const_mul 2).aemeasurable
    _ ≤ C * nrm p.toReal (haarN n) (fun z => ‖f z‖ₑ) +
          2 * nrm p.toReal (haarN n) (fun z => ‖f z‖ₑ) := by
        rw [nrm_const_mul hP0 _ hm2.aemeasurable]
        exact add_le_add h3 (mul_le_mul' le_rfl h4)
    _ = _ := by rw [add_mul]

/-! ## The errors `W_k = A_k - B_k` -/

/-- `ℓ² ⊂ ℓ^r` for `r ≥ 2`. -/
theorem lr_le_l2 {ι : Type*} (S : Finset ι) (a : ι → ℝ≥0∞) {r : ℝ} (hr : 2 ≤ r) :
    (∑ i ∈ S, a i ^ r) ^ (1 / r) ≤ (∑ i ∈ S, a i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i ∈ S, a i ^ (2 : ℝ) := ⟨_, rfl⟩
  have ha : ∀ i ∈ S, a i ≤ Q ^ (1 / 2 : ℝ) := by
    intro i hi
    have h : a i ^ (2 : ℝ) ≤ Q := by
      rw [hQ]
      exact Finset.single_le_sum (f := fun i => a i ^ (2 : ℝ)) (fun _ _ => zero_le) hi
    have h2 := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h2
  have h1 : ∑ i ∈ S, a i ^ r ≤ (Q ^ (1 / 2 : ℝ)) ^ (r - 2) * Q := by
    calc ∑ i ∈ S, a i ^ r = ∑ i ∈ S, a i ^ (r - 2) * a i ^ (2 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]
          congr 1
          ring
      _ ≤ ∑ i ∈ S, (Q ^ (1 / 2 : ℝ)) ^ (r - 2) * a i ^ (2 : ℝ) :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul' (ENNReal.rpow_le_rpow (ha i hi) (by linarith)) le_rfl
      _ = _ := by rw [← Finset.mul_sum, ← hQ]
  rw [← hQ]
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans (le_of_eq ?_)
  have e : (Q ^ (1 / 2 : ℝ)) ^ (r - 2) * Q = Q ^ (r / 2) := by
    nth_rewrite 2 [← ENNReal.rpow_one Q]
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by nlinarith) zero_le_one]
    congr 1
    ring
  rw [e, ← ENNReal.rpow_mul]
  congr 1
  field_simp

/-- **Formula (4.1)** (`eq:errorSquare`): `‖(∑_{k<d} |W_{k+1} f|²)^{1/2}‖_p ≤ C ‖f‖_p`,
`W_{k+1} = T_{F_{k+1}} - U_{off k}`; from (R2) (`MaximalInequality.sign_bound`) and Khintchine's
inequality. -/
theorem square_W_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {d : ℕ}, 1 ≤ d → ∀ f : C(Fin d → UnitAddCircle, ℂ), IsTrigPoly f →
      nrm p.toReal (haarN d) (fun θ =>
        (∑ k ∈ Finset.range d, ‖AA k f θ - BB k f θ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
          C * nrm p.toReal (haarN d) fun θ => ‖f θ‖ₑ := by
  classical
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨Λ, hΛ, hsign⟩ := sign_bound hp1 hp
  obtain ⟨A', hA'1, hK⟩ := khin hP0
  have hA'0 : 0 < A' := zero_lt_one.trans_le hA'1
  refine ⟨ENNReal.ofReal A' ^ (1 / p.toReal) * Λ, by finiteness, fun {d} hd f hf => ?_⟩
  let w : ℕ → (Fin d → UnitAddCircle) → ℂ := fun k θ => AA k f θ - BB k f θ
  have hwc : ∀ k, Continuous (w k) := fun k => (AA k f).continuous.sub (BB k f).continuous
  let sgn : Finset ℕ → ℕ → ℝ := fun t k => if k ∈ t then 1 else -1
  have hsgn : ∀ t k, |sgn t k| ≤ 1 := fun t k => by
    simp only [sgn]
    split_ifs <;> simp
  -- pointwise inequality
  have hpt : ∀ θ, ((∑ k ∈ Finset.range d, ‖w k θ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p.toReal ≤
      ENNReal.ofReal A' * ((2 : ℝ≥0∞) ^ d)⁻¹ * ∑ t ∈ (Finset.range d).powerset,
        ‖∑ k ∈ Finset.range d, (sgn t k : ℂ) * w k θ‖ₑ ^ p.toReal := by
    intro θ
    have h := (hK d fun k => w k θ).1
    have e1 : ∀ t, ∑ j ∈ Finset.range d, (if j ∈ t then w j θ else -w j θ) =
        ∑ k ∈ Finset.range d, (sgn t k : ℂ) * w k θ := by
      intro t
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [sgn]
      split_ifs <;> simp
    simp only [e1] at h
    rw [inv_mul_le_iff₀ hA'0] at h
    have h2 := ENNReal.ofReal_le_ofReal h
    have e3 : ((∑ k ∈ Finset.range d, ‖w k θ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p.toReal =
        ENNReal.ofReal ((∑ k ∈ Finset.range d, ‖w k θ‖ ^ 2) ^ (p.toReal / 2)) := by
      rw [← ENNReal.rpow_mul, ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ofReal_norm]
      · ring
    rw [e3]
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hA'0.le, div_eq_mul_inv, mul_comm (∑ t ∈ _, _),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
      ← mul_assoc]
    congr 1
    · congr 1
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP0.le, ofReal_norm]
  -- integration
  obtain ⟨N, hN⟩ : ∃ N, N = nrm p.toReal (haarN d) fun θ => ‖f θ‖ₑ := ⟨_, rfl⟩
  have hint : ∀ t, ∫⁻ θ, ‖∑ k ∈ Finset.range d, (sgn t k : ℂ) * w k θ‖ₑ ^ p.toReal ∂haarN d ≤
      (Λ * N) ^ p.toReal := by
    intro t
    rw [← nrm_rpow hP0, hN]
    exact ENNReal.rpow_le_rpow (hsign hd f hf (sgn t) (hsgn t)) hP0.le
  have hmt : ∀ t, Measurable fun θ =>
      ‖∑ k ∈ Finset.range d, (sgn t k : ℂ) * w k θ‖ₑ ^ p.toReal := fun t =>
    (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (hwc k)).measurable.eNorm.pow_const _
  have htot : ∫⁻ θ, ((∑ k ∈ Finset.range d, ‖w k θ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p.toReal
      ∂haarN d ≤ ENNReal.ofReal A' * (Λ * N) ^ p.toReal := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun t _ => hmt t),
      lintegral_finsetSum _ fun t _ => hmt t, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    calc ((2 : ℝ≥0∞) ^ d)⁻¹ * _ ≤ ((2 : ℝ≥0∞) ^ d)⁻¹ *
          ∑ _t ∈ (Finset.range d).powerset, (Λ * N) ^ p.toReal :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun t _ => hint t)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, nsmul_eq_mul,
            ← mul_assoc]
          push_cast
          rw [ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]
  calc _ ≤ (ENNReal.ofReal A' * (Λ * N) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow htot (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hP0.ne', ENNReal.rpow_one, hN, mul_assoc]

/-! ## Endpoints of blocks -/

/-- Endpoints of blocks: `A_0 f = 0`, `A_{k+1} f = AA k f`. -/
def endp {d : ℕ} (f : C(Fin d → UnitAddCircle, ℂ)) (θ : Fin d → UnitAddCircle) (k : ℕ) : ℂ :=
  if k = 0 then 0 else AA (k - 1) f θ

/-- **Variation along the endpoints of blocks**: `‖V^r(A_k f : 0 ≤ k ≤ d)‖_p ≤ C ‖f‖_p`. -/
theorem var_endpoints_le (hL : LepingleTheorem) {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞)
    (hr : 2 < r) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {d : ℕ}, 1 ≤ d →
      ∀ f : C(Fin d → UnitAddCircle, ℂ), IsTrigPoly f →
      nrm p.toReal (haarN d) (fun θ => rVar r fun k : Fin (d + 1) => endp f θ k) ≤
        C * nrm p.toReal (haarN d) fun θ => ‖f θ‖ₑ := by
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨C₁, hC₁, hU⟩ := var_U_le hL hp1 hp hr
  obtain ⟨C₂, hC₂, hW⟩ := square_W_le hp1 hp
  refine ⟨C₁ + 2 * C₂, by finiteness, fun {d} hd f hf => ?_⟩
  let sq : (Fin d → UnitAddCircle) → ℝ≥0∞ := fun θ =>
    (∑ k ∈ Finset.range d, ‖AA k f θ - BB k f θ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hpt : ∀ θ, (rVar r fun k : Fin (d + 1) => endp f θ k) ≤
      (rVar r fun m : Fin (off d + 1) => mult (symU phi (off d) m) f θ) + 2 * sq θ := by
    intro θ
    let ι : Fin (d + 1) → Fin (off d + 1) := fun k =>
      ⟨if (k : ℕ) = 0 then 0 else off (k - 1), by
        split_ifs
        · omega
        · exact Nat.lt_succ_of_le (off_strictMono.monotone (by omega))⟩
    have hι : Monotone ι := by
      intro a b hab
      have hab' : (a : ℕ) ≤ b := hab
      simp only [ι, Fin.mk_le_mk]
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
      · omega
      · exact off_strictMono.monotone (by omega)
    let w : Fin (d + 1) → ℂ := fun k =>
      if (k : ℕ) = 0 then 0 else AA (k - 1) f θ - BB (k - 1) f θ
    have e : (fun k : Fin (d + 1) => endp f θ k) = fun k =>
        mult (symU phi (off d) (ι k)) f θ + w k := by
      funext k
      simp only [endp, ι, w]
      split_ifs with hk
      · have e0 : symU (phi (d := d)) (off d) 0 = fun _ => 0 := funext fun y => symU_zero y
        rw [e0, mult_zero_symbol, add_zero]
        rfl
      · rw [BB]
        ring
    rw [e]
    refine (rVar_add_le hr1 _ _).trans (add_le_add
      (rVar_comp_le hr0 hι fun m : Fin (off d + 1) => mult (symU phi (off d) m) f θ) ?_)
    refine (rVar_le_two_mul hr1 w).trans (mul_le_mul' le_rfl ?_)
    refine le_trans (le_of_eq ?_) (lr_le_l2 (Finset.range d) (fun k => ‖AA k f θ - BB k f θ‖ₑ) hr.le)
    congr 1
    rw [Fin.sum_univ_succ, ← Fin.sum_univ_eq_sum_range fun k => ‖AA k f θ - BB k f θ‖ₑ ^ r]
    simp only [w, Fin.val_zero, ite_true, eNorm_zero, ENNReal.zero_rpow_of_pos hr0, zero_add,
      Fin.val_succ, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  have hm1 : Measurable fun θ =>
      rVar r fun m : Fin (off d + 1) => mult (symU phi (off d) m) f θ :=
    measurable_rVar r fun m => (mult _ f).continuous.measurable
  have hm2 : Measurable sq := Measurable.pow_const (Finset.measurable_fun_sum _ fun k _ =>
    ((AA k f).continuous.sub (BB k f).continuous).measurable.eNorm.pow_const _) _
  calc _ ≤ _ := nrm_mono hP0.le (.of_forall hpt)
    _ ≤ _ := nrm_add_le hP1 hm1.aemeasurable (hm2.const_mul 2).aemeasurable
    _ ≤ C₁ * nrm p.toReal (haarN d) (fun θ => ‖f θ‖ₑ) +
          2 * (C₂ * nrm p.toReal (haarN d) fun θ => ‖f θ‖ₑ) := by
        rw [nrm_const_mul hP0 _ hm2.aemeasurable]
        exact add_le_add (hU scales_phi f hf) (mul_le_mul' le_rfl (hW hd f hf))
    _ = _ := by ring

end VariationBounds
