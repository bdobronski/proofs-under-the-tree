import VariationCompactGroups.TorusMaximal.Scales

/-!
# `L^p` estimates for the scales

Lemma 5.1 (`lem:scales`), Lemma 5.2 (`lem:anchor`) of `maximal-inequality` and the step with `D̃_m`
from Proposition 6.1, for abstract scales `Scales φ L`. Unconditional. Also used by
`variation-bounds`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusMaximal

open TorusBasis

open private mult_sum mult_eq_sum mult_congr_ae integral_mult_mul_conj
  span_charN_topologicalClosure integrable_of_continuous sum_shift_down_eq
  sum_shift_up_eq sum_down_le sum_up_le mult_zero_fun mult_zero_symbol
  from VariationCompactGroups.TorusBasis.CharacterBasis

section Symbols

variable {n : ℕ} {φ : ℕ → (Fin n → ℤ) → ℝ} {L : ℕ}

variable (φ L) in
/-- The symbol `D̃_m = D_{m-1} + D_m + D_{m+1}`. -/
def symDt (m : ℕ) (x : Fin n → ℤ) : ℝ := symD φ L (m - 1) x + symD φ L m x + symD φ L (m + 1) x

theorem symD_zero : symD φ L 0 = fun _ => 0 := by
  funext x
  rw [symD, ite_eq_right (by omega)]

theorem symD_succ_L : symD φ L (L + 1) = fun _ => 0 := by
  funext x
  rw [symD, ite_eq_right (by omega)]

/-- The differences `U_{j+1} f - U_j f` are `D_{j+1} f`. -/
theorem mdiff_U {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) {j : ℕ} (hj : j < L)
    (z : Fin n → UnitAddCircle) :
    mdiff (fun j z => mult (symU φ L (j + 1)) f z) j z = mult (symD φ L (j + 1)) f z := by
  cases j with
  | zero =>
    have e : symD φ L (0 + 1) = symU φ L (0 + 1) := by
      funext y
      rw [symD_of_mem le_rfl hj, Nat.sub_self, symU_zero, sub_zero]
    rw [e]
    rfl
  | succ j =>
    obtain ⟨S, b, rfl⟩ := hf
    simp only [mdiff]
    rw [mult_sum, mult_sum, mult_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [symD_of_mem (m := j + 1 + 1) (by omega) hj, Nat.add_sub_cancel]
    push_cast
    ring

end Symbols

private lemma sum_Icc_eq_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (L : ℕ) :
    ∑ m ∈ Finset.Icc 1 L, g m = ∑ j ∈ Finset.range L, g (j + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 L 1]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- The first inequality of Lemma 5.1 for a polynomial `f`, from the dilation and Lemma 2.2. -/
theorem Scales.square_function_D_trig {n L : ℕ} {φ : ℕ → (Fin n → ℤ) → ℝ} (hφ : Scales φ L)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) {b : ℝ} (hb : SqBound p b)
    {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) :
    eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 L, ‖mult (symD φ L m) f θ‖ ^ 2)) p (haarN n) ≤
      ENNReal.ofReal b * eLpNorm f p (haarN n) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  obtain ⟨𝒟⟩ := hφ.dilation hf
  -- the vector of martingale differences
  let Y : 𝒟.Ω → EuclideanSpace ℂ (Fin L) := fun ω => WithLp.toLp 2 fun j => mdiff 𝒟.X j ω
  have hYm : Measurable Y := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun j => 𝒟.measurable_mdiff j)
  have hYn : ∀ ω, ‖Y ω‖ = √(∑ j ∈ Finset.range L, ‖mdiff 𝒟.X j ω‖ ^ 2) := by
    intro ω
    rw [EuclideanSpace.norm_eq, ← Fin.sum_univ_eq_sum_range fun j => ‖mdiff 𝒟.X j ω‖ ^ 2]
  have hYi : ∀ z, Integrable (fun ω => Y (𝒟.σ z ω)) 𝒟.μ := fun z =>
    (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin L => ℂ).symm.toContinuousLinearMap.integrable_comp
      (Integrable.of_eval fun j => 𝒟.int_mdiff j z)
  have hV : ∀ z, √(∑ m ∈ Finset.Icc 1 L, ‖mult (symD φ L m) f z‖ ^ 2) =
      ‖∫ ω, Y (𝒟.σ z ω) ∂𝒟.μ‖ := by
    intro z
    rw [EuclideanSpace.norm_eq, sum_Icc_eq_range, ← Fin.sum_univ_eq_sum_range
      fun j => ‖mult (symD φ L (j + 1)) f z‖ ^ 2]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    have h1 := (EuclideanSpace.proj (𝕜 := ℂ) j).integral_comp_comm (hYi z)
    have h2 : (∫ ω, Y (𝒟.σ z ω) ∂𝒟.μ) j = ∫ ω, mdiff 𝒟.X j (𝒟.σ z ω) ∂𝒟.μ := h1.symm
    rw [h2, 𝒟.avg_mdiff, mdiff_U hf j.isLt]
  have hc : Continuous fun θ => √(∑ m ∈ Finset.Icc 1 L, ‖mult (symD φ L m) f θ‖ ^ 2) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun m _ =>
      (mult (symD φ L m) f).continuous.norm.pow 2)
  have h1 : nrm p.toReal (haarN n)
      (fun z => ‖√(∑ m ∈ Finset.Icc 1 L, ‖mult (symD φ L m) f z‖ ^ 2)‖ₑ) ≤
      nrm p.toReal 𝒟.μ fun ω => ‖Y ω‖ₑ := by
    refine 𝒟.nrm_le hP1 hYm.eNorm fun z => ?_
    rw [hV, eNorm_norm]
    exact eNorm_integral_le_lintegral_eNorm _
  have h2 := (hb 𝒟.Ω 𝒟.μ 𝒟.ℱ 𝒟.X 𝒟.mart (𝒟.memLp p) L).2
  have h3 : nrm p.toReal 𝒟.μ (fun ω => ‖Y ω‖ₑ) ≤
      eLpNorm (fun ω => √(∑ j ∈ Finset.range (L + 1), ‖mdiff 𝒟.X j ω‖ ^ 2)) p 𝒟.μ := by
    rw [eLpNorm_eq_nrm hp0 hp.ne
      (memLp_square_function fun j _ => 𝒟.memLp p j).2.aestronglyMeasurable]
    refine nrm_mono (by linarith) (.of_forall fun ω => ?_)
    rw [← eNorm_norm (Y ω), hYn, Real.eNorm_of_nonneg (Real.sqrt_nonneg _),
      Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ _)) fun _ _ _ => sq_nonneg _))
  rw [eLpNorm_eq_nrm hp0 hp.ne (𝒟.measurable_X L).aestronglyMeasurable, 𝒟.nrm_last] at h2
  rw [eLpNorm_eq_nrm hp0 hp.ne hc.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne f.continuous.aestronglyMeasurable]
  exact h1.trans (h3.trans h2)

/-- The first inequality of Lemma 5.1 (`lem:scales`) for `f ∈ L^p(𝕋^n)`:
`‖(∑_m |D_m f|²)^{1/2}‖_p ≤ b ‖f‖_p`. The proof is as for
`TorusBasis.Construction.square_function_D_le`. -/
theorem Scales.square_function_D_le {n L : ℕ} {φ : ℕ → (Fin n → ℤ) → ℝ} (hφ : Scales φ L)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p < ∞) {b : ℝ} (hb : SqBound p b)
    (f : Lp ℂ p (haarN n)) :
    eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 L, ‖mult (symD φ L m) f θ‖ ^ 2)) p (haarN n) ≤
      ENNReal.ofReal b * eLpNorm f p (haarN n) := by
  obtain ⟨B, -, hBD⟩ := hφ.exists_support
  -- the left-hand side is the norm of a finite rank operator `Λ`, so it depends continuously on `f`
  let v : (Fin n → ℤ) → C(Fin n → UnitAddCircle, EuclideanSpace ℂ (Finset.Icc 1 L)) := fun y =>
    ⟨fun θ => WithLp.toLp 2 fun m => (symD φ L m y : ℂ) * charN y θ,
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m =>
        continuous_const.mul (charN y).continuous)⟩
  let G : Lp ℂ p (haarN n) → C(Fin n → UnitAddCircle, EuclideanSpace ℂ (Finset.Icc 1 L)) :=
    fun f => ∑ y ∈ B, coeff (haarN n) p (charN y) f • v y
  let Λ : Lp ℂ p (haarN n) → Lp (EuclideanSpace ℂ (Finset.Icc 1 L)) p (haarN n) := fun f =>
    ContinuousMap.toLp p (haarN n) ℂ (G f)
  have hΛ : Continuous Λ := (ContinuousMap.toLp p (haarN n) ℂ).continuous.comp
    (continuous_finsetSum _ fun y _ =>
      (coeff (haarN n) p (charN y)).continuous.smul continuous_const)
  have hG : ∀ (f : Lp ℂ p (haarN n)) θ,
      ‖G f θ‖ = √(∑ m ∈ Finset.Icc 1 L, ‖mult (symD φ L m) f θ‖ ^ 2) := by
    intro f θ
    rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort (Finset.Icc 1 L)
      fun m => ‖mult (symD φ L m) f θ‖ ^ 2]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    congr 2
    rw [mult_eq_sum (hBD m)]
    simp only [G, v, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousMap.coe_mk, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, coeff_apply]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hLHS : ∀ f : Lp ℂ p (haarN n),
      eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 L, ‖mult (symD φ L m) f θ‖ ^ 2)) p
      (haarN n) = ‖Λ f‖ₑ := by
    intro f
    rw [Lp.eNorm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (haarN n) (G f))]
    simp only [← hG]
    rw [eLpNorm_norm]
    exact (G f).continuous.aestronglyMeasurable
  rw [hLHS, ← Lp.eNorm_def]
  have hcl : IsClosed {f : Lp ℂ p (haarN n) | ‖Λ f‖ₑ ≤ ENNReal.ofReal b * ‖f‖ₑ} :=
    isClosed_le (continuous_eNorm.comp hΛ)
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp continuous_eNorm)
  have hspan : ∀ f ∈ Submodule.span ℂ (Set.range fun y : Fin n → ℤ =>
      ContinuousMap.toLp p (haarN n) ℂ (charN y)),
      ‖Λ f‖ₑ ≤ ENNReal.ofReal b * ‖f‖ₑ := by
    intro f hf
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    have e : (a.sum fun y z => z • ContinuousMap.toLp p (haarN n) ℂ (charN y)) =
        ContinuousMap.toLp p (haarN n) ℂ (∑ y ∈ a.support, a y • charN y) := by
      simp only [Finsupp.sum, map_sum, map_smul]
    have hae := ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n)
      (∑ y ∈ a.support, a y • charN y)
    rw [e, ← hLHS, Lp.eNorm_def, eLpNorm_congr_ae hae]
    simp only [mult_congr_ae _ hae]
    exact hφ.square_function_D_trig hp1 hp hb ⟨_, _, rfl⟩
  have hmem : f ∈ (Submodule.span ℂ (Set.range fun y : Fin n → ℤ =>
      ContinuousMap.toLp p (haarN n) ℂ (charN y))).topologicalClosure := by
    rw [span_charN_topologicalClosure hp.ne n]
    exact Submodule.mem_top
  exact closure_minimal (fun g hg => hspan g hg) hcl hmem

/-- The second inequality of Lemma 5.1: `‖∑_m D_m g_m‖_p ≤ b_{p'} ‖(∑_m |g_m|²)^{1/2}‖_p`.
The proof (duality) is as for `TorusBasis.Construction.norm_sum_D_le`. -/
theorem Scales.norm_sum_D_le {n L : ℕ} {φ : ℕ → (Fin n → ℤ) → ℝ} (hφ : Scales φ L)
    {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p p'] (hp1 : 1 < p) (hp : p < ∞)
    {b : ℝ} (hb : SqBound p' b)
    (g : ℕ → Lp ℂ p (haarN n)) :
    eLpNorm (fun θ => ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g m) θ) p (haarN n) ≤
      ENNReal.ofReal b *
        eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 L, ‖g m θ‖ ^ 2)) p (haarN n) := by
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
  obtain ⟨B, -, hBD⟩ := hφ.exists_support
  -- `S = ∑_m D_m g_m` is a trigonometric polynomial
  let S : C(Fin n → UnitAddCircle, ℂ) := ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g m)
  have hS : (fun θ => ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g m) θ) = S := by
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
  have hDh : eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 L, ‖mult (symD φ L m) h θ‖ ^ 2)) p'
      (haarN n) ≤ ENNReal.ofReal b * eLpNorm h p' (haarN n) := by
    have h1 := hφ.square_function_D_le hp1' hp'top.lt_top hb (hhL.toLp h)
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
  let u : (Fin n → UnitAddCircle) → ℝ := fun θ => √(∑ m ∈ Finset.Icc 1 L, ‖g m θ‖ ^ 2)
  let w : (Fin n → UnitAddCircle) → ℝ := fun θ =>
    √(∑ m ∈ Finset.Icc 1 L, ‖mult (symD φ L m) h θ‖ ^ 2)
  have hum : AEStronglyMeasurable u (haarN n) :=
    (memLp_sqrt_sum_sq (Finset.Icc 1 L) g).aestronglyMeasurable
  have hwm : AEStronglyMeasurable w (haarN n) :=
    Continuous.aestronglyMeasurable (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun m _ => (mult (symD φ L m) h).continuous.norm.pow 2))
  have hgw : ∀ m, Integrable (fun θ => g m θ * conj (mult (symD φ L m) h θ)) (haarN n) := fun m =>
    (hgi m).mul_bdd (c := ‖mult (symD φ L m) h‖) (by fun_prop)
      (.of_forall fun θ => by
        rw [RCLike.norm_conj]
        exact (mult (symD φ L m) h).norm_coe_le_norm θ)
  have hhc : Integrable (fun θ => conj (h θ)) (haarN n) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hhi
  have hdual : ∫ θ, S θ * conj (h θ) ∂haarN n =
      ∫ θ, ∑ m ∈ Finset.Icc 1 L, g m θ * conj (mult (symD φ L m) h θ) ∂haarN n := by
    rw [integral_finsetSum _ fun m _ => hgw m]
    have e : ∀ θ, S θ * conj (h θ) =
        ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g m) θ * conj (h θ) := by
      intro θ
      simp only [S, FunLike.coe_sum, Finset.sum_apply, Finset.sum_mul]
    simp only [e]
    rw [integral_finsetSum _ fun m _ => hhc.bdd_mul (c := ‖mult (symD φ L m) (g m)‖)
      (mult (symD φ L m) (g m)).continuous.aestronglyMeasurable
      (.of_forall fun θ => (mult (symD φ L m) (g m)).norm_coe_le_norm θ)]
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
    have h1 : ‖∑ m ∈ Finset.Icc 1 L, g m θ * conj (mult (symD φ L m) h θ)‖ ≤ u θ * w θ := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, RCLike.norm_conj]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have hu0 : 0 ≤ u θ := Real.sqrt_nonneg _
    have hw0 : 0 ≤ w θ := Real.sqrt_nonneg _
    simp only
    rw [← ofReal_norm, ← ofReal_norm (u θ), ← ofReal_norm (w θ), Real.norm_of_nonneg hu0,
      Real.norm_of_nonneg hw0, ← ENNReal.ofReal_mul hu0]
    exact ENNReal.ofReal_le_ofReal h1
  have hI3 : I ≤ eLpNorm u p (haarN n) * (ENNReal.ofReal b * I ^ (1 / P')) := by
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
        ENNReal.ofReal b * eLpNorm u p (haarN n) * I ^ (1 / P') := by
      rw [hsplit]
      refine hI3.trans (le_of_eq ?_)
      ring
    have h2 := mul_le_mul' h1 (le_refl (I ^ (1 / P'))⁻¹)
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hq0 hqt, mul_one, mul_one] at h2

/-- `‖∑_m D̃_m g_m‖_p ≤ 3 b_{p'} ‖(∑_m |g_m|²)^{1/2}‖_p` (a step in the proof of Proposition 6.1).
The proof is as for `TorusBasis.Construction.norm_sum_Dt_le`. -/
theorem Scales.norm_sum_Dt_le {n L : ℕ} {φ : ℕ → (Fin n → ℤ) → ℝ} (hφ : Scales φ L)
    {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p p'] (hp1 : 1 < p) (hp : p < ∞)
    {b : ℝ} (hb : SqBound p' b) (g : ℕ → Lp ℂ p (haarN n)) :
    eLpNorm (fun θ => ∑ m ∈ Finset.Icc 1 L, mult (symDt φ L m) (g m) θ) p (haarN n) ≤
      ENNReal.ofReal (3 * b) *
        eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 L, ‖g m θ‖ ^ 2)) p (haarN n) := by
  obtain ⟨B, -, hBD⟩ := hφ.exists_support
  -- shifted families, padded with zeros
  let g₁ : ℕ → Lp ℂ p (haarN n) := fun m => if m + 1 ≤ L then g (m + 1) else 0
  let g₃ : ℕ → Lp ℂ p (haarN n) := fun m => if 2 ≤ m then g (m - 1) else 0
  have hsplit : ∀ m, mult (symDt φ L m) (g m) = mult (symD φ L (m - 1)) (g m) +
      mult (symD φ L m) (g m) + mult (symD φ L (m + 1)) (g m) := by
    intro m
    have hDt : ∀ y ∉ B, symDt φ L m y = 0 := fun y hy => by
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
  have h1 : ∑ m ∈ Finset.Icc 1 L, mult (symD φ L (m - 1)) (g m) =
      ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g₁ m) := by
    have h := sum_shift_down_eq (fun m => mult (symD φ L m) (g (m + 1))) L
      (by simp only [symD_zero (φ := φ) (L := L)]; exact mult_zero_symbol _)
    refine Eq.trans (Finset.sum_congr rfl fun m hm => ?_) (h.trans
      (Finset.sum_congr rfl fun m _ => ?_))
    · rw [Finset.mem_Icc] at hm
      rw [Nat.sub_add_cancel hm.1]
    · by_cases hm : m + 1 ≤ L
      · simp only [g₁, hm, ite_true]
      · simp only [g₁, hm, ite_false]
        exact (mult_zero_fun _).symm
  have h3 : ∑ m ∈ Finset.Icc 1 L, mult (symD φ L (m + 1)) (g m) =
      ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g₃ m) := by
    have h := sum_shift_up_eq (fun m => mult (symD φ L m) (g (m - 1))) L
      (by simp only [symD_succ_L (φ := φ) (L := L)]; exact mult_zero_symbol _)
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (h.trans
      (Finset.sum_congr rfl fun m _ => ?_))
    · rw [Nat.add_sub_cancel]
    · by_cases hm : 2 ≤ m
      · simp only [g₃, hm, ite_true]
      · simp only [g₃, hm, ite_false]
        exact (mult_zero_fun _).symm
  have hsum : (fun θ => ∑ m ∈ Finset.Icc 1 L, mult (symDt φ L m) (g m) θ) =
      ((fun θ => ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g₁ m) θ) +
        fun θ => ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g m) θ) +
        fun θ => ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g₃ m) θ := by
    have e : ∑ m ∈ Finset.Icc 1 L, mult (symDt φ L m) (g m) =
        ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g₁ m) +
          ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g m) +
          ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g₃ m) := by
      rw [← h1, ← h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => hsplit m
    funext θ
    have e2 := congrArg (fun F : C(Fin n → UnitAddCircle, ℂ) => F θ) e
    simpa only [FunLike.coe_add, FunLike.coe_sum, Pi.add_apply, Finset.sum_apply] using e2
  -- the square function of the shifted family is not larger
  have hle : ∀ g' : ℕ → Lp ℂ p (haarN n),
      (∀ᵐ θ ∂haarN n, ∑ m ∈ Finset.Icc 1 L, ‖g' m θ‖ ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 L, ‖g m θ‖ ^ 2) →
      eLpNorm (fun θ => ∑ m ∈ Finset.Icc 1 L, mult (symD φ L m) (g' m) θ) p (haarN n) ≤
        ENNReal.ofReal b *
          eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 L, ‖g m θ‖ ^ 2)) p (haarN n) := by
    intro g' hg'
    refine (hφ.norm_sum_D_le hp1 hp hb g').trans (mul_le_mul' le_rfl ?_)
    refine eLpNorm_mono_ae_real (memLp_sqrt_sum_sq _ g').aestronglyMeasurable ?_
    filter_upwards [hg'] with θ hθ
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hθ
  have hz : ∀ᵐ θ ∂haarN n, (0 : Lp ℂ p (haarN n)) θ = 0 := Lp.coeFn_zero ℂ p (haarN n)
  have b1 := hle g₁ (by
    filter_upwards [hz] with θ hθ
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
      (sum_down_le (fun m => ‖g m θ‖ ^ 2) (fun _ => sq_nonneg _) L)
    by_cases hm : m + 1 ≤ L
    · simp only [g₁, hm, ite_true]
    · simp only [g₁, hm, ite_false, hθ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow])
  have b2 := hle g (.of_forall fun θ => le_rfl)
  have b3 := hle g₃ (by
    filter_upwards [hz] with θ hθ
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
      (sum_up_le (fun m => ‖g m θ‖ ^ 2) (fun _ => sq_nonneg _) L)
    by_cases hm : 2 ≤ m
    · simp only [g₃, hm, ite_true]
    · simp only [g₃, hm, ite_false, hθ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow])
  rw [hsum]
  refine (eLpNorm_add_le hp1.le).trans ((add_le_add (eLpNorm_add_le hp1.le) le_rfl).trans ?_)
  refine (add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring


/-- **Lemma 5.2** (`lem:anchor`), maximal part: `‖max_{m ≤ L} |U_m f|‖_p ≤ p' ‖f‖_p`. -/
theorem Scales.max_U_le {n L : ℕ} {φ : ℕ → (Fin n → ℤ) → ℝ} (hφ : Scales φ L) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p < ∞) {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) :
    nrm p.toReal (haarN n) (fun θ => ⨆ m : Fin (L + 1), ‖mult (symU φ L m) f θ‖ₑ) ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * nrm p.toReal (haarN n) fun θ => ‖f θ‖ₑ := by
  obtain ⟨𝒟⟩ := hφ.dilation hf
  have hd := doob 𝒟.mart hp1 hp (𝒟.memLp p) L
  rw [𝒟.nrm_last] at hd
  refine le_trans (𝒟.nrm_le (Burkholder.one_lt_toReal hp1 hp.ne).le
    (.iSup fun j : Fin (L + 1) => (𝒟.measurable_X j).eNorm) fun z => iSup_le fun m => ?_) hd
  obtain ⟨m, hm⟩ := m
  cases m with
  | zero =>
    have e : symU φ L 0 = fun _ => 0 := funext fun x => symU_zero x
    simp only [e, mult_zero_symbol]
    simp
  | succ j =>
    simp only
    rw [← 𝒟.avg j z]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω => ?_)
    exact le_iSup (fun i : Fin (L + 1) => ‖𝒟.X i (𝒟.σ z ω)‖ₑ) ⟨j, by omega⟩

/-- **Lemma 5.2** (`lem:anchor`), signs: `‖∑_m t_m D_m f‖_p ≤ b² ‖f‖_p` for constants
`|t_m| ≤ 1`. -/
theorem Scales.signed_D_le {n L : ℕ} {φ : ℕ → (Fin n → ℤ) → ℝ} (hφ : Scales φ L) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p < ∞) {b : ℝ} (hb : SqBound p b) {f : C(Fin n → UnitAddCircle, ℂ)}
    (hf : IsTrigPoly f) (t : ℕ → ℝ) (ht : ∀ m, |t m| ≤ 1) :
    eLpNorm (fun θ => ∑ m ∈ Finset.Icc 1 L, (t m : ℂ) * mult (symD φ L m) f θ) p (haarN n) ≤
      ENNReal.ofReal b * (ENNReal.ofReal b * eLpNorm f p (haarN n)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨𝒟⟩ := hφ.dilation hf
  let t' : ℕ → ℝ := fun j => if j < L then t (j + 1) else 0
  have ht' : ∀ j, |t' j| ≤ 1 := fun j => by
    simp only [t']
    split_ifs
    · exact ht _
    · rw [abs_zero]; exact zero_le_one
  have h1 := hb.transform hp1 𝒟.mart (𝒟.memLp p) t' ht' L
  let Y : 𝒟.Ω → ℂ := fun ω => ∑ j ∈ Finset.range (L + 1), (t' j : ℂ) * mdiff 𝒟.X j ω
  have hYm : Measurable Y :=
    Finset.measurable_fun_sum _ fun j _ => (𝒟.measurable_mdiff j).const_mul _
  have hc : Continuous fun θ => ∑ m ∈ Finset.Icc 1 L, (t m : ℂ) * mult (symD φ L m) f θ :=
    continuous_finsetSum _ fun m _ => continuous_const.mul (mult (symD φ L m) f).continuous
  have hV : ∀ z, ∑ m ∈ Finset.Icc 1 L, (t m : ℂ) * mult (symD φ L m) f z =
      ∫ ω, Y (𝒟.σ z ω) ∂𝒟.μ := by
    intro z
    simp only [Y]
    rw [integral_finsetSum _ fun j _ => (𝒟.int_mdiff j z).const_mul _, Finset.sum_range_succ,
      sum_Icc_eq_range fun m => (t m : ℂ) * mult (symD φ L m) f z]
    have e : t' L = 0 := by simp only [t', lt_irrefl, ite_false]
    rw [e, Complex.ofReal_zero]
    simp only [integral_const_mul, zero_mul, integral_zero, add_zero, 𝒟.avg_mdiff]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [mdiff_U hf hj]
    simp only [t', hj, ite_true]
  rw [eLpNorm_eq_nrm hp0 hp.ne (𝒟.measurable_X L).aestronglyMeasurable, 𝒟.nrm_last,
    eLpNorm_eq_nrm hp0 hp.ne hYm.aestronglyMeasurable] at h1
  rw [eLpNorm_eq_nrm hp0 hp.ne hc.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne f.continuous.aestronglyMeasurable]
  refine le_trans (𝒟.nrm_le (Burkholder.one_lt_toReal hp1 hp.ne).le hYm.eNorm fun z => ?_) h1
  rw [hV]
  exact eNorm_integral_le_lintegral_eNorm _

end TorusMaximal
