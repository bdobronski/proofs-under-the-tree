import VariationCompactGroups.CompactVariation.Dilation
import VariationCompactGroups.TorusVariation.Lepingle
import VariationCompactGroups.TorusVariation.Scales

/-!
# Positive part: `L^p` estimates for scales

A generalisation of `TorusMaximal.ScalesLp` and `TorusVariation.var_U_le` from the torus to a
system of characters `Uklad μ χ` with scales `Skale μ χ φ L` (`CompactVariation.Dilation`).
Everything is unconditional, for polynomials `mulp χ 1 T a`, with constants depending only on `p`
(and `r`):

* `square_D`: the square function `(∑_m |D_m f|²)^{1/2}`;
* `dual_D`, `dual_Dt`: `‖∑_m D_m g_m‖_p`, `‖∑_m D̃_m g_m‖_p ≤ C ‖(∑|g_m|²)^{1/2}‖_p`;
* `signed_D`: `‖∑_m t_m D_m f‖_p` for `|t_m| ≤ 1`;
* `max_U`: `‖max_m |U_m f|‖_p`;
* `var_U`: `‖V^r(U_m f : 0 ≤ m ≤ L)‖_p` for `r > 2`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CompactVariation

open TorusBasis TorusMaximal

open private sum_shift_down_eq sum_shift_up_eq sum_down_le sum_up_le
  from VariationCompactGroups.TorusBasis.CharacterBasis

/-! ## Auxiliary lemmas -/

/-- The square function written in `ℝ≥0∞` and in `ℝ`. -/
theorem sq_enorm {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    (∑ i ∈ s, ‖z i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (√(∑ i ∈ s, ‖z i‖ ^ 2)) := by
  have h : ∀ i, ‖z i‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z i‖ ^ 2) := fun i => by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  simp only [h]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow]

theorem nrm_le_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {P : ℝ} (hP : 0 < P) {G : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, G x ≤ c) : nrm P μ G ≤ c := by
  refine (nrm_mono hP.le (.of_forall h)).trans (le_of_eq ?_)
  rw [nrm, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hP.ne',
    ENNReal.rpow_one]

private lemma sum_Icc_eq_range' {M : Type*} [AddCommMonoid M] (g : ℕ → M) (L : ℕ) :
    ∑ m ∈ Finset.Icc 1 L, g m = ∑ j ∈ Finset.range L, g (j + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 L 1]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

section Charaktery

variable {X I : Type} [MeasurableSpace X] [AddCommGroup I] {μ : Measure X} [IsProbabilityMeasure μ]
  {χ : I → X → ℂ}

theorem integrable_mulp_mul (hu : GroupBasis.CharSystem μ χ) (σ τ : I → ℝ) (T T' : Finset I)
    (a c : I → ℂ) : Integrable (fun x => mulp χ σ T a x * mulp χ τ T' c x) μ := by
  refine Integrable.of_bound ((measurable_mulp T a hu.measurable σ).mul
    (measurable_mulp T' c hu.measurable τ)).aestronglyMeasurable
    ((∑ y ∈ T, ‖(σ y : ℂ) * a y‖) * ∑ y ∈ T', ‖(τ y : ℂ) * c y‖) (.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_mulp_le T a hu.norm_eq_one σ x) (norm_mulp_le T' c hu.norm_eq_one τ x)
    (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- A multiplier with an even symbol can be moved to the other factor. -/
theorem integral_mulp_mul_mulp (hu : GroupBasis.CharSystem μ χ) (σ : I → ℝ) (hσ : ∀ y, σ (-y) = σ y)
    (T T' : Finset I) (a c : I → ℂ) :
    ∫ x, mulp χ σ T a x * mulp χ 1 T' c x ∂μ = ∫ x, mulp χ 1 T a x * mulp χ σ T' c x ∂μ := by
  have hi : ∀ i, Integrable (χ i) μ := fun i =>
    Integrable.of_bound (hu.measurable i).aestronglyMeasurable 1
      (.of_forall fun x => (hu.norm_eq_one i x).le)
  have key : ∀ σ τ : I → ℝ, ∫ x, mulp χ σ T a x * mulp χ τ T' c x ∂μ =
      ∑ y ∈ T, ∑ z ∈ T', (σ y : ℂ) * a y * ((τ z : ℂ) * c z) * ∫ x, χ (y + z) x ∂μ := by
    intro σ τ
    have e : ∀ x, mulp χ σ T a x * mulp χ τ T' c x =
        ∑ y ∈ T, ∑ z ∈ T', (σ y : ℂ) * a y * ((τ z : ℂ) * c z) * χ (y + z) x := by
      intro x
      rw [mulp, mulp, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      rw [hu.map_add]
      ring
    simp only [e]
    rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => (hi _).const_mul _]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ fun z _ => (hi _).const_mul _]
    simp only [integral_const_mul]
  rw [key, key]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases h : y + z = 0
  · have hz : z = -y := (neg_eq_of_add_eq_zero_right h).symm
    subst hz
    simp only [hσ, Pi.one_apply, Complex.ofReal_one]
    ring
  · rw [hu.integral_eq_zero _ h, mul_zero, mul_zero]

omit [IsProbabilityMeasure μ] in
/-- A continuous function of a polynomial can be uniformly approximated by polynomials
(Stone–Weierstrass). -/
theorem exists_poly_approx (hu : GroupBasis.CharSystem μ χ) (T : Finset I) (a : I → ℂ) {F : ℂ → ℂ}
    (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T' : Finset I) (c : I → ℂ), ∀ x, ‖mulp χ 1 T' c x - F (mulp χ 1 T a x)‖ ≤ ε := by
  let s : Set ℂ := Metric.closedBall 0 (∑ y ∈ T, ‖((1 : I → ℝ) y : ℂ) * a y‖)
  have : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hPs : ∀ x, mulp χ 1 T a x ∈ s := fun x =>
    mem_closedBall_zero_iff.mpr (norm_mulp_le T a hu.norm_eq_one 1 x)
  let V : Submodule ℂ (X → ℂ) := Submodule.span ℂ (Set.range χ)
  have hVmul : ∀ u v : X → ℂ, u ∈ V → v ∈ V → u * v ∈ V := by
    intro u v hu' hv'
    simp only [V] at hu' hv' ⊢
    induction hu', hv' using Submodule.span_induction₂ with
    | mem_mem u v hu' hv' =>
      obtain ⟨i, rfl⟩ := hu'
      obtain ⟨j, rfl⟩ := hv'
      refine Submodule.subset_span ⟨i + j, ?_⟩
      funext x
      simp [hu.map_add]
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | add_right _ _ _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
    | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  have hVstar : ∀ u : X → ℂ, u ∈ V → star u ∈ V := by
    intro u hu'
    simp only [V] at hu' ⊢
    induction hu' using Submodule.span_induction with
    | mem u hu' =>
      obtain ⟨i, rfl⟩ := hu'
      refine Submodule.subset_span ⟨-i, ?_⟩
      funext x
      simp [GroupBasis.Przen.map_neg hu]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [star_add]; exact add_mem h1 h2
    | smul r _ _ h => rw [star_smul]; exact Submodule.smul_mem _ _ h
  have hVconst : ∀ r : ℂ, (fun _ : X => r) ∈ V := by
    intro r
    have h : χ 0 ∈ V := Submodule.subset_span ⟨0, rfl⟩
    convert V.smul_mem r h using 1
    funext x
    simp [GroupBasis.Przen.map_zero hu]
  have hPV : mulp χ 1 T a ∈ V := by
    have e : mulp χ 1 T a = ∑ y ∈ T, a y • χ y := by
      funext x
      rw [mulp_one, Finset.sum_apply]
      rfl
    rw [e]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  have hpoly : ∀ G ∈ StarAlgebra.adjoin ℂ {ContinuousMap.restrict s (.id ℂ)},
      (fun x => G ⟨mulp χ 1 T a x, hPs x⟩) ∈ V := by
    intro G hG
    induction hG using StarAlgebra.adjoin_induction with
    | mem G hG => obtain rfl := Set.mem_singleton_iff.mp hG; exact hPV
    | algebraMap r => exact hVconst r
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact hVmul _ _ h1 h2
    | star _ _ h => exact hVstar _ h
  have hdense : ∀ G : C(s, ℂ),
      G ∈ closure (StarAlgebra.adjoin ℂ {ContinuousMap.restrict s (.id ℂ)} : Set C(s, ℂ)) := by
    intro G
    have : G ∈ StarAlgebra.elemental ℂ (ContinuousMap.restrict s (.id ℂ)) := by
      rw [ContinuousMap.elemental_id_eq_top]; trivial
    exact this
  let F' : C(s, ℂ) := ⟨fun z => F z, hF.comp continuous_subtypeVal⟩
  obtain ⟨G, hG, hdist⟩ := Metric.mem_closure_iff.mp (hdense F') ε hε
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hpoly G hG)
  refine ⟨d.support, d, fun x => ?_⟩
  have e : mulp χ 1 d.support d x = G ⟨mulp χ 1 T a x, hPs x⟩ := by
    have h := congrFun hd x
    rw [Finsupp.sum, Finset.sum_apply] at h
    rw [mulp_one]
    exact h
  rw [e, ← dist_eq_norm, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist (f := F') (g := G) ⟨mulp χ 1 T a x, hPs x⟩).trans hdist.le

end Charaktery

/-! ## Estimates for scales, with the constant from `SqBound` -/

section Skale

variable {X I : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
  [AddCommGroup I] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {χ : I → X → ℂ} {φ : ℕ → I → ℝ} {L : ℕ}

/-- Square function: dilation and the martingale square function bound `SqBound` (compare
Lemma E.2 of the paper). -/
theorem square_D_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) {b : ℝ} (hb : SqBound p b)
    (hu : Uklad μ χ) (hs : Skale μ χ φ L) (T : Finset I) (a : I → ℂ) :
    nrm p.toReal μ (fun x =>
        (∑ m ∈ Finset.Icc 1 L, ‖mulp χ (symD φ L m) T a x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal b * nrm p.toReal μ fun x => ‖mulp χ 1 T a x‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  obtain ⟨𝒟⟩ := hs.dilation hu T a
  let Y : 𝒟.Ω → EuclideanSpace ℂ (Fin L) := fun ω => WithLp.toLp 2 fun j => mdiff 𝒟.N j ω
  have hYm : Measurable Y := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun j => 𝒟.measurable_mdiff j)
  have hYn : ∀ ω, ‖Y ω‖ = √(∑ j ∈ Finset.range L, ‖mdiff 𝒟.N j ω‖ ^ 2) := by
    intro ω
    rw [EuclideanSpace.norm_eq, ← Fin.sum_univ_eq_sum_range fun j => ‖mdiff 𝒟.N j ω‖ ^ 2]
  have hYi : ∀ z, Integrable (fun ω => Y (𝒟.σ z ω)) 𝒟.ν := fun z =>
    (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin L => ℂ).symm.toContinuousLinearMap.integrable_comp
      (Integrable.of_eval fun j => 𝒟.int_mdiff j z)
  have hV : ∀ z, √(∑ m ∈ Finset.Icc 1 L, ‖mulp χ (symD φ L m) T a z‖ ^ 2) =
      ‖∫ ω, Y (𝒟.σ z ω) ∂𝒟.ν‖ := by
    intro z
    rw [EuclideanSpace.norm_eq, sum_Icc_eq_range', ← Fin.sum_univ_eq_sum_range
      fun j => ‖mulp χ (symD φ L (j + 1)) T a z‖ ^ 2]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    have h1 := (EuclideanSpace.proj (𝕜 := ℂ) j).integral_comp_comm (hYi z)
    have h2 : (∫ ω, Y (𝒟.σ z ω) ∂𝒟.ν) j = ∫ ω, mdiff 𝒟.N j (𝒟.σ z ω) ∂𝒟.ν := h1.symm
    have h3 : (∫ ω, Y (𝒟.σ z ω) ∂𝒟.ν) j = mulp χ (symD φ L (j + 1)) T a z := by
      rw [h2, 𝒟.avg_mdiff]
      exact mdiff_U T a j.isLt z
    rw [h3]
  have h1 : nrm p.toReal μ (fun z =>
      ENNReal.ofReal (√(∑ m ∈ Finset.Icc 1 L, ‖mulp χ (symD φ L m) T a z‖ ^ 2))) ≤
      nrm p.toReal 𝒟.ν fun ω => ‖Y ω‖ₑ := by
    refine 𝒟.nrm_le hP1 hYm.eNorm fun z => ?_
    rw [hV, ofReal_norm]
    exact eNorm_integral_le_lintegral_eNorm _
  have h2 := (hb 𝒟.Ω 𝒟.ν 𝒟.ℱ 𝒟.N 𝒟.mart (𝒟.memLp p) L).2
  have h3 : nrm p.toReal 𝒟.ν (fun ω => ‖Y ω‖ₑ) ≤
      eLpNorm (fun ω => √(∑ j ∈ Finset.range (L + 1), ‖mdiff 𝒟.N j ω‖ ^ 2)) p 𝒟.ν := by
    rw [eLpNorm_eq_nrm hp0 hp.ne
      (memLp_square_function fun j _ => 𝒟.memLp p j).2.aestronglyMeasurable]
    refine nrm_mono (by linarith) (.of_forall fun ω => ?_)
    rw [← ofReal_norm, hYn, Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ _)) fun _ _ _ => sq_nonneg _))
  rw [eLpNorm_eq_nrm hp0 hp.ne (𝒟.measurable_N L).aestronglyMeasurable, 𝒟.nrm_last] at h2
  simp only [sq_enorm]
  exact h1.trans (h3.trans h2)

/-- The dual inequality for `D_m`. -/
theorem dual_D_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) {b : ℝ}
    (hb : SqBound (ENNReal.ofReal (p.toReal / (p.toReal - 1))) b)
    (hu : Uklad μ χ) (hs : Skale μ χ φ L) (T : Finset I) (a : ℕ → I → ℂ) :
    nrm p.toReal μ (fun x => ‖∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L m) T (a m) x‖ₑ) ≤
      ENNReal.ofReal b * nrm p.toReal μ fun x =>
        (∑ m ∈ Finset.Icc 1 L, ‖mulp χ 1 T (a m) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hP1 : 1 < p.toReal := Burkholder.one_lt_toReal hp1 hp.ne
  obtain ⟨P, hPdef⟩ : ∃ P, P = p.toReal := ⟨_, rfl⟩
  rw [← hPdef] at hb hP1 ⊢
  have hP0 : 0 < P := zero_lt_one.trans hP1
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = P / (P - 1) := ⟨_, rfl⟩
  rw [← hQdef] at hb
  have hc : P.HolderConjugate Q := hQdef ▸ Real.HolderConjugate.conjExponent hP1
  have hQ1 : 1 < Q := hc.symm.lt
  have hQ0 : 0 < Q := zero_lt_one.trans hQ1
  have hp'Q : (ENNReal.ofReal Q).toReal = Q := ENNReal.toReal_ofReal hQ0.le
  have hp1' : 1 < ENNReal.ofReal Q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hQ0).mpr hQ1
  -- `S = ∑_m D_m g_m` is a polynomial
  let c : I → ℂ := fun y => ∑ m ∈ Finset.Icc 1 L, (symD φ L m y : ℂ) * a m y
  have hS : ∀ x, ∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L m) T (a m) x = mulp χ 1 T c x := by
    intro x
    rw [mulp_one]
    simp only [mulp, c, Finset.sum_mul]
    exact Finset.sum_comm
  simp only [hS]
  have hSm : Measurable (mulp χ 1 T c) := measurable_mulp T c hu.measurable 1
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ y ∈ T, ‖((1 : I → ℝ) y : ℂ) * c y‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSb : ∀ x, ‖mulp χ 1 T c x‖ ≤ M := fun x => hM ▸ norm_mulp_le T c hu.norm_eq_one 1 x
  obtain ⟨J, hJdef⟩ : ∃ J, J = ∫⁻ x, ‖mulp χ 1 T c x‖ₑ ^ P ∂μ := ⟨_, rfl⟩
  have hSn : nrm P μ (fun x => ‖mulp χ 1 T c x‖ₑ) = J ^ (1 / P) := by rw [nrm, hJdef]
  have hSP : Integrable (fun x => ‖mulp χ 1 T c x‖ ^ P) μ := by
    refine Integrable.of_bound (hSm.norm.pow_const P).aestronglyMeasurable (M ^ P)
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hSb x) hP0.le
  have hJi : J = ENNReal.ofReal (∫ x, ‖mulp χ 1 T c x‖ ^ P ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hSP
      (.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _), hJdef]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm (mulp χ 1 T c x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP0.le]
  have hJt : J ≠ ∞ := hJi ▸ ENNReal.ofReal_ne_top
  -- square function of the data
  obtain ⟨G, hG⟩ : ∃ G : X → ℝ≥0∞, G = fun x =>
      (∑ m ∈ Finset.Icc 1 L, ‖mulp χ 1 T (a m) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hG]
  have hGm : Measurable G := by
    rw [hG]
    exact (Finset.measurable_fun_sum _ fun m _ =>
      (measurable_mulp T (a m) hu.measurable 1).eNorm.pow_const _).pow_const _
  obtain ⟨A, hA⟩ : ∃ A, A = ENNReal.ofReal b * nrm P μ G := ⟨_, rfl⟩
  rw [← hA]
  have hAt : A ≠ ∞ := by
    rw [hA]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
      (b := ENNReal.ofReal (√(∑ m ∈ Finset.Icc 1 L,
        (∑ y ∈ T, ‖((1 : I → ℝ) y : ℂ) * a m y‖) ^ 2))) ENNReal.ofReal_ne_top
      (nrm_le_of_bound hP0 fun x => ?_))
    rw [hG]
    simp only [sq_enorm]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (Finset.sum_le_sum fun m _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_mulp_le T (a m) hu.norm_eq_one 1 x) 2))
  -- test function
  obtain ⟨w, hw⟩ : ∃ w : X → ℂ, w = fun x => GroupBasis.Przen.dualF P (mulp χ 1 T c x) := ⟨_, rfl⟩
  have hwm : Measurable w := by
    rw [hw]
    exact (GroupBasis.Przen.continuous_dualF hP1).measurable.comp hSm
  have hwQ : nrm Q μ (fun x => ‖w x‖ₑ) = J ^ (1 / Q) := by
    rw [nrm, hJdef]
    congr 1
    refine lintegral_congr fun x => ?_
    have e : ‖w x‖ₑ = ‖mulp χ 1 T c x‖ₑ ^ (P - 1) := by
      rw [hw, ← ofReal_norm, GroupBasis.Przen.norm_dualF hP1,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm]
    rw [e, ← ENNReal.rpow_mul, hc.sub_one_mul_conj]
  have hSw : ∀ x, mulp χ 1 T c x * w x = ((‖mulp χ 1 T c x‖ ^ P : ℝ) : ℂ) := fun x => by
    rw [hw]
    exact GroupBasis.Przen.mul_dualF hP1 _
  have hJw : J = ‖∫ x, mulp χ 1 T c x * w x ∂μ‖ₑ := by
    simp only [hSw]
    rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _), hJi]
  have key : ∀ ε : ℝ, 0 < ε →
      J ≤ A * (J ^ (1 / Q) + ENNReal.ofReal ε) + ENNReal.ofReal (M * ε) := by
    intro ε hε
    obtain ⟨T', d, hd⟩ := exists_poly_approx hu.toCharSystem T c
      (GroupBasis.Przen.continuous_dualF hP1) hε
    have hdw : ∀ x, ‖mulp χ 1 T' d x - w x‖ ≤ ε := fun x => by
      rw [hw]
      exact hd x
    have hpair : ∫ x, mulp χ 1 T c x * mulp χ 1 T' d x ∂μ = ∫ x, ∑ m ∈ Finset.Icc 1 L,
        mulp χ 1 T (a m) x * mulp χ (symD φ L m) T' d x ∂μ := by
      have e : ∀ x, mulp χ 1 T c x * mulp χ 1 T' d x =
          ∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L m) T (a m) x * mulp χ 1 T' d x := fun x => by
        rw [← Finset.sum_mul, hS]
      simp only [e]
      rw [integral_finsetSum _ fun m _ => integrable_mulp_mul hu.toCharSystem _ _ _ _ _ _,
        integral_finsetSum _ fun m _ => integrable_mulp_mul hu.toCharSystem _ _ _ _ _ _]
      exact Finset.sum_congr rfl fun m _ =>
        integral_mulp_mul_mulp hu.toCharSystem _ (hs.symD_even m) T T' (a m) d
    obtain ⟨W, hW⟩ : ∃ W : X → ℝ≥0∞, W = fun x =>
        (∑ m ∈ Finset.Icc 1 L, ‖mulp χ (symD φ L m) T' d x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
      ⟨_, rfl⟩
    have hWm : Measurable W := by
      rw [hW]
      exact (Finset.measurable_fun_sum _ fun m _ =>
        (measurable_mulp T' d hu.measurable _).eNorm.pow_const _).pow_const _
    have h1 : ‖∫ x, mulp χ 1 T c x * mulp χ 1 T' d x ∂μ‖ₑ ≤
        A * nrm Q μ fun x => ‖mulp χ 1 T' d x‖ₑ := by
      rw [hpair]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      have hpt : ∀ x, ‖∑ m ∈ Finset.Icc 1 L,
          mulp χ 1 T (a m) x * mulp χ (symD φ L m) T' d x‖ₑ ≤ (G * W) x := by
        intro x
        rw [Pi.mul_apply, hG, hW]
        simp only [sq_enorm]
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans ?_)
        simp only [norm_mul]
        exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      refine (lintegral_mono hpt).trans ((ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc
        hGm.aemeasurable hWm.aemeasurable).trans ?_)
      have h3 := square_D_le hp1' ENNReal.ofReal_lt_top hb hu hs T' d
      rw [hp'Q, ← hW] at h3
      change nrm P μ G * nrm Q μ W ≤ _
      refine (mul_le_mul' le_rfl h3).trans (le_of_eq ?_)
      rw [hA]
      ring
    have h2 : nrm Q μ (fun x => ‖mulp χ 1 T' d x‖ₑ) ≤ J ^ (1 / Q) + ENNReal.ofReal ε := by
      have hpt : ∀ x, ‖mulp χ 1 T' d x‖ₑ ≤ ‖w x‖ₑ + ENNReal.ofReal ε := fun x => by
        rw [← ofReal_norm, ← ofReal_norm (w x), ← ENNReal.ofReal_add (norm_nonneg _) hε.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖mulp χ 1 T' d x‖ = ‖w x + (mulp χ 1 T' d x - w x)‖ := by rw [add_sub_cancel]
          _ ≤ ‖w x‖ + ‖mulp χ 1 T' d x - w x‖ := norm_add_le _ _
          _ ≤ _ := add_le_add le_rfl (hdw x)
      refine (nrm_mono hQ0.le (.of_forall hpt)).trans ?_
      refine (nrm_add_le hQ1.le hwm.eNorm.aemeasurable aemeasurable_const).trans
        (add_le_add hwQ.le (nrm_le_of_bound hQ0 fun _ => le_rfl))
    have h3 : J ≤ ‖∫ x, mulp χ 1 T c x * mulp χ 1 T' d x ∂μ‖ₑ + ENNReal.ofReal (M * ε) := by
      have i1 : Integrable (fun x => mulp χ 1 T c x * mulp χ 1 T' d x) μ :=
        integrable_mulp_mul hu.toCharSystem _ _ _ _ _ _
      have i2 : Integrable (fun x => mulp χ 1 T c x * (w x - mulp χ 1 T' d x)) μ := by
        refine Integrable.of_bound (hSm.mul (hwm.sub
          (measurable_mulp T' d hu.measurable 1))).aestronglyMeasurable (M * ε)
          (.of_forall fun x => ?_)
        rw [norm_mul]
        exact mul_le_mul (hSb x) (by rw [norm_sub_rev]; exact hdw x) (norm_nonneg _) hM0
      have hb2 : ‖∫ x, mulp χ 1 T c x * (w x - mulp χ 1 T' d x) ∂μ‖ ≤ M * ε := by
        refine (norm_integral_le_of_norm_le_const (C := M * ε) (.of_forall fun x => ?_)).trans
          (by simp)
        rw [norm_mul]
        exact mul_le_mul (hSb x) (by rw [norm_sub_rev]; exact hdw x) (norm_nonneg _) hM0
      have e : ∫ x, mulp χ 1 T c x * w x ∂μ = ∫ x, mulp χ 1 T c x * mulp χ 1 T' d x ∂μ +
          ∫ x, mulp χ 1 T c x * (w x - mulp χ 1 T' d x) ∂μ := by
        rw [← integral_add i1 i2]
        exact integral_congr_ae (.of_forall fun x => by ring)
      rw [hJw, e]
      refine (eNorm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hb2
    exact h3.trans (add_le_add (h1.trans (mul_le_mul' le_rfl h2)) le_rfl)
  have hlim : J ≤ A * J ^ (1 / Q) := by
    have h0 : Tendsto (fun ε : ℝ => A * (J ^ (1 / Q) + ENNReal.ofReal ε) + ENNReal.ofReal (M * ε))
        (𝓝 0) (𝓝 (A * (J ^ (1 / Q) + ENNReal.ofReal 0) + ENNReal.ofReal (M * 0))) :=
      (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (ENNReal.tendsto_ofReal tendsto_id))
        (Or.inr hAt)).add (ENNReal.tendsto_ofReal (tendsto_id.const_mul M))
    rw [ENNReal.ofReal_zero, add_zero, mul_zero, ENNReal.ofReal_zero, add_zero] at h0
    exact ge_of_tendsto (h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  rw [hSn]
  exact absorb hc hJt hlim

/-- The dual inequality for `D̃_m = D_{m-1} + D_m + D_{m+1}`. -/
theorem dual_Dt_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) {b : ℝ}
    (hb : SqBound (ENNReal.ofReal (p.toReal / (p.toReal - 1))) b)
    (hu : Uklad μ χ) (hs : Skale μ χ φ L) (T : Finset I) (a : ℕ → I → ℂ) :
    nrm p.toReal μ (fun x => ‖∑ m ∈ Finset.Icc 1 L, mulp χ (symDt φ L m) T (a m) x‖ₑ) ≤
      (3 * ENNReal.ofReal b) * nrm p.toReal μ fun x =>
        (∑ m ∈ Finset.Icc 1 L, ‖mulp χ 1 T (a m) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  let g₁ : ℕ → I → ℂ := fun m => if m + 1 ≤ L then a (m + 1) else 0
  let g₃ : ℕ → I → ℂ := fun m => if 2 ≤ m then a (m - 1) else 0
  have hz : ∀ (σ : I → ℝ) (x : X), mulp χ σ T 0 x = 0 := fun σ x => by simp [mulp]
  have hsum : ∀ x, ∑ m ∈ Finset.Icc 1 L, mulp χ (symDt φ L m) T (a m) x =
      ((∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L m) T (g₁ m) x) +
        ∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L m) T (a m) x) +
        ∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L m) T (g₃ m) x := by
    intro x
    have hsplit : ∀ m, mulp χ (symDt φ L m) T (a m) x = mulp χ (symD φ L (m - 1)) T (a m) x +
        mulp χ (symD φ L m) T (a m) x + mulp χ (symD φ L (m + 1)) T (a m) x := by
      intro m
      simp only [mulp, symDt, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by push_cast; ring
    have e1 : ∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L (m - 1)) T (a m) x =
        ∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L m) T (g₁ m) x := by
      have h := sum_shift_down_eq (fun k => mulp χ (symD φ L k) T (a (k + 1)) x) L
        (by simp only [symD_zero, mulp_zero_symbol])
      refine Eq.trans (Finset.sum_congr rfl fun m hm => ?_) (h.trans
        (Finset.sum_congr rfl fun m _ => ?_))
      · rw [Finset.mem_Icc] at hm
        rw [Nat.sub_add_cancel hm.1]
      · by_cases hm : m + 1 ≤ L
        · simp only [g₁, hm, ite_true]
        · simp only [g₁, hm, ite_false, hz]
    have e3 : ∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L (m + 1)) T (a m) x =
        ∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L m) T (g₃ m) x := by
      have h := sum_shift_up_eq (fun k => mulp χ (symD φ L k) T (a (k - 1)) x) L
        (by simp only [symD_succ_L, mulp_zero_symbol])
      refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (h.trans
        (Finset.sum_congr rfl fun m _ => ?_))
      · rw [Nat.add_sub_cancel]
      · by_cases hm : 2 ≤ m
        · simp only [g₃, hm, ite_true]
        · simp only [g₃, hm, ite_false, hz]
    rw [← e1, ← e3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => hsplit m
  -- the square function of the shifted family is not larger
  have hle : ∀ g' : ℕ → I → ℂ,
      (∀ x, ∑ m ∈ Finset.Icc 1 L, ‖mulp χ 1 T (g' m) x‖ ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 L, ‖mulp χ 1 T (a m) x‖ ^ 2) →
      nrm p.toReal μ (fun x => ‖∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L m) T (g' m) x‖ₑ) ≤
        ENNReal.ofReal b * nrm p.toReal μ fun x =>
          (∑ m ∈ Finset.Icc 1 L, ‖mulp χ 1 T (a m) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro g' hg'
    refine (dual_D_le hp1 hp hb hu hs T g').trans
      (mul_le_mul' le_rfl (nrm_mono hP0.le (.of_forall fun x => ?_)))
    simp only [sq_enorm]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hg' x))
  have b1 := hle g₁ fun x => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
      (sum_down_le (fun m => ‖mulp χ 1 T (a m) x‖ ^ 2) (fun _ => sq_nonneg _) L)
    by_cases hm : m + 1 ≤ L
    · simp only [g₁, hm, ite_true]
    · simp only [g₁, hm, ite_false, hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
  have b2 := hle a fun x => le_rfl
  have b3 := hle g₃ fun x => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
      (sum_up_le (fun m => ‖mulp χ 1 T (a m) x‖ ^ 2) (fun _ => sq_nonneg _) L)
    by_cases hm : 2 ≤ m
    · simp only [g₃, hm, ite_true]
    · simp only [g₃, hm, ite_false, hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
  have hmeas : ∀ g' : ℕ → I → ℂ, AEMeasurable
      (fun x => ‖∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L m) T (g' m) x‖ₑ) μ := fun g' =>
    (Finset.measurable_fun_sum _ fun m _ =>
      measurable_mulp T (g' m) hu.measurable _).eNorm.aemeasurable
  refine (nrm_mono hP0.le (.of_forall fun x => (le_of_eq (congrArg _ (hsum x))).trans
    ((eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)))).trans ?_
  refine (nrm_add_le hP1 ((hmeas g₁).add (hmeas a)) (hmeas g₃)).trans
    ((add_le_add (nrm_add_le hP1 (hmeas g₁) (hmeas a)) le_rfl).trans ?_)
  refine (add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_)
  ring

/-- Signs: `‖∑_m t_m D_m f‖_p ≤ b² ‖f‖_p`. -/
theorem signed_D_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) {b : ℝ} (hb : SqBound p b)
    (hu : Uklad μ χ) (hs : Skale μ χ φ L) (T : Finset I) (a : I → ℂ) (t : ℕ → ℝ)
    (ht : ∀ m, |t m| ≤ 1) :
    nrm p.toReal μ (fun x =>
        ‖∑ m ∈ Finset.Icc 1 L, (t m : ℂ) * mulp χ (symD φ L m) T a x‖ₑ) ≤
      (ENNReal.ofReal b * ENNReal.ofReal b) *
        nrm p.toReal μ fun x => ‖mulp χ 1 T a x‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨𝒟⟩ := hs.dilation hu T a
  let t' : ℕ → ℝ := fun j => if j < L then t (j + 1) else 0
  have ht' : ∀ j, |t' j| ≤ 1 := fun j => by
    simp only [t']
    split_ifs
    · exact ht _
    · rw [abs_zero]; exact zero_le_one
  have h1 := hb.transform hp1 𝒟.mart (𝒟.memLp p) t' ht' L
  let Y : 𝒟.Ω → ℂ := fun ω => ∑ j ∈ Finset.range (L + 1), (t' j : ℂ) * mdiff 𝒟.N j ω
  have hYm : Measurable Y :=
    Finset.measurable_fun_sum _ fun j _ => (𝒟.measurable_mdiff j).const_mul _
  have hV : ∀ z, ∑ m ∈ Finset.Icc 1 L, (t m : ℂ) * mulp χ (symD φ L m) T a z =
      ∫ ω, Y (𝒟.σ z ω) ∂𝒟.ν := by
    intro z
    simp only [Y]
    rw [integral_finsetSum _ fun j _ => (𝒟.int_mdiff j z).const_mul _, Finset.sum_range_succ,
      sum_Icc_eq_range' fun m => (t m : ℂ) * mulp χ (symD φ L m) T a z]
    have e : t' L = 0 := by simp only [t', lt_irrefl, ite_false]
    rw [e, Complex.ofReal_zero]
    simp only [integral_const_mul, zero_mul, integral_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h3 : ∫ ω, mdiff 𝒟.N j (𝒟.σ z ω) ∂𝒟.ν = mulp χ (symD φ L (j + 1)) T a z := by
      rw [𝒟.avg_mdiff]
      exact mdiff_U T a hj z
    rw [h3]
    simp only [t', hj, ite_true]
  rw [eLpNorm_eq_nrm hp0 hp.ne (𝒟.measurable_N L).aestronglyMeasurable, 𝒟.nrm_last,
    eLpNorm_eq_nrm hp0 hp.ne hYm.aestronglyMeasurable] at h1
  rw [mul_assoc]
  refine le_trans (𝒟.nrm_le (Burkholder.one_lt_toReal hp1 hp.ne).le hYm.eNorm fun z => ?_) h1
  rw [hV]
  exact eNorm_integral_le_lintegral_eNorm _

/-- The maximal function `max_{m ≤ L} |U_m f|`: dilation and Doob's inequality. -/
theorem max_U_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) (hu : Uklad μ χ) (hs : Skale μ χ φ L)
    (T : Finset I) (a : I → ℂ) :
    nrm p.toReal μ (fun x => ⨆ m : Fin (L + 1), ‖mulp χ (symU φ L m) T a x‖ₑ) ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
        nrm p.toReal μ fun x => ‖mulp χ 1 T a x‖ₑ := by
  obtain ⟨𝒟⟩ := hs.dilation hu T a
  have hd := doob 𝒟.mart hp1 hp (𝒟.memLp p) L
  rw [𝒟.nrm_last] at hd
  refine le_trans (𝒟.nrm_le (Burkholder.one_lt_toReal hp1 hp.ne).le
    (.iSup fun j : Fin (L + 1) => (𝒟.measurable_N j).eNorm) fun z => iSup_le fun m => ?_) hd
  obtain ⟨m, hm⟩ := m
  cases m with
  | zero =>
    have e : symU φ L 0 = fun _ => 0 := funext fun y => symU_zero y
    simp only [e, mulp_zero_symbol]
    simp
  | succ j =>
    simp only
    rw [← 𝒟.avg j z]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω => ?_)
    exact le_iSup (fun i : Fin (L + 1) => ‖𝒟.N i (𝒟.σ z ω)‖ₑ) ⟨j, by omega⟩

end Skale

/-! ## Theorems: the constants depend only on `p` and `r` -/

/-- `‖(∑_{m=1}^L |D_m f|²)^{1/2}‖_p ≤ C ‖f‖_p`. -/
theorem square_D {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {X I : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
      [AddCommGroup I] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
      {χ : I → X → ℂ} {φ : ℕ → I → ℝ} {L : ℕ}, Uklad μ χ → Skale μ χ φ L →
      ∀ (T : Finset I) (a : I → ℂ),
      nrm p.toReal μ (fun x =>
          (∑ m ∈ Finset.Icc 1 L, ‖mulp χ (symD φ L m) T a x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
        C * nrm p.toReal μ fun x => ‖mulp χ 1 T a x‖ₑ := by
  obtain ⟨b, -, hb⟩ := exists_sqBound hp1 hp
  exact ⟨ENNReal.ofReal b, ENNReal.ofReal_ne_top, fun hu hs T a =>
    square_D_le hp1 hp hb hu hs T a⟩

private lemma exists_sqBound_dual {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) :
    ∃ b : ℝ, SqBound (ENNReal.ofReal (p.toReal / (p.toReal - 1))) b := by
  have hP1 : 1 < p.toReal := Burkholder.one_lt_toReal hp1 hp.ne
  have hc := Real.HolderConjugate.conjExponent hP1
  have hQ1 : 1 < p.toReal / (p.toReal - 1) := hc.symm.lt
  have h1 : 1 < ENNReal.ofReal (p.toReal / (p.toReal - 1)) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hQ1)).mpr hQ1
  obtain ⟨b, -, hb⟩ := exists_sqBound h1 ENNReal.ofReal_lt_top
  exact ⟨b, hb⟩

/-- `‖∑_{m=1}^L D_m g_m‖_p ≤ C ‖(∑ |g_m|²)^{1/2}‖_p`. -/
theorem dual_D {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {X I : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
      [AddCommGroup I] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
      {χ : I → X → ℂ} {φ : ℕ → I → ℝ} {L : ℕ}, Uklad μ χ → Skale μ χ φ L →
      ∀ (T : Finset I) (a : ℕ → I → ℂ),
      nrm p.toReal μ (fun x => ‖∑ m ∈ Finset.Icc 1 L, mulp χ (symD φ L m) T (a m) x‖ₑ) ≤
        C * nrm p.toReal μ fun x =>
          (∑ m ∈ Finset.Icc 1 L, ‖mulp χ 1 T (a m) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨b, hb⟩ := exists_sqBound_dual hp1 hp
  exact ⟨ENNReal.ofReal b, ENNReal.ofReal_ne_top, fun hu hs T a =>
    dual_D_le hp1 hp hb hu hs T a⟩

/-- `‖∑_{m=1}^L D̃_m g_m‖_p ≤ C ‖(∑ |g_m|²)^{1/2}‖_p`. -/
theorem dual_Dt {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {X I : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
      [AddCommGroup I] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
      {χ : I → X → ℂ} {φ : ℕ → I → ℝ} {L : ℕ}, Uklad μ χ → Skale μ χ φ L →
      ∀ (T : Finset I) (a : ℕ → I → ℂ),
      nrm p.toReal μ (fun x => ‖∑ m ∈ Finset.Icc 1 L, mulp χ (symDt φ L m) T (a m) x‖ₑ) ≤
        C * nrm p.toReal μ fun x =>
          (∑ m ∈ Finset.Icc 1 L, ‖mulp χ 1 T (a m) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨b, hb⟩ := exists_sqBound_dual hp1 hp
  exact ⟨3 * ENNReal.ofReal b, ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top,
    fun hu hs T a => dual_Dt_le hp1 hp hb hu hs T a⟩

/-- `‖∑_{m=1}^L t_m D_m f‖_p ≤ C ‖f‖_p` for constants `|t_m| ≤ 1`. -/
theorem signed_D {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {X I : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
      [AddCommGroup I] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
      {χ : I → X → ℂ} {φ : ℕ → I → ℝ} {L : ℕ}, Uklad μ χ → Skale μ χ φ L →
      ∀ (T : Finset I) (a : I → ℂ) (t : ℕ → ℝ), (∀ m, |t m| ≤ 1) →
      nrm p.toReal μ (fun x =>
          ‖∑ m ∈ Finset.Icc 1 L, (t m : ℂ) * mulp χ (symD φ L m) T a x‖ₑ) ≤
        C * nrm p.toReal μ fun x => ‖mulp χ 1 T a x‖ₑ := by
  obtain ⟨b, -, hb⟩ := exists_sqBound hp1 hp
  exact ⟨ENNReal.ofReal b * ENNReal.ofReal b,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    fun hu hs T a t ht => signed_D_le hp1 hp hb hu hs T a t ht⟩

/-- `‖max_{m ≤ L} |U_m f|‖_p ≤ C ‖f‖_p`. -/
theorem max_U {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {X I : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
      [AddCommGroup I] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
      {χ : I → X → ℂ} {φ : ℕ → I → ℝ} {L : ℕ}, Uklad μ χ → Skale μ χ φ L →
      ∀ (T : Finset I) (a : I → ℂ),
      nrm p.toReal μ (fun x => ⨆ m : Fin (L + 1), ‖mulp χ (symU φ L m) T a x‖ₑ) ≤
        C * nrm p.toReal μ fun x => ‖mulp χ 1 T a x‖ₑ :=
  ⟨ENNReal.ofReal (p.toReal / (p.toReal - 1)), ENNReal.ofReal_ne_top,
    fun hu hs T a => max_U_le hp1 hp hu hs T a⟩

/-- **Variation over scales**: `‖V^r(U_m f : 0 ≤ m ≤ L)‖_p ≤ C ‖f‖_p`, `r > 2`. -/
theorem var_U {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞) (hr : 2 < r) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {X I : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
      [AddCommGroup I] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
      {χ : I → X → ℂ} {φ : ℕ → I → ℝ} {L : ℕ}, Uklad μ χ → Skale μ χ φ L →
      ∀ (T : Finset I) (a : I → ℂ),
      nrm p.toReal μ (fun x => TorusVariation.rVar r fun m : Fin (L + 1) => mulp χ (symU φ L m) T a x) ≤
        C * nrm p.toReal μ fun x => ‖mulp χ 1 T a x‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨C, hC, h⟩ := TorusVariation.lepingle_aux hp1 hp hr
  refine ⟨C + 2, by finiteness, ?_⟩
  intro X I _ _ _ _ _ μ _ _ χ φ L hu hs T a
  obtain ⟨𝒟⟩ := hs.dilation hu T a
  -- the sequence `0, N_0, N_1, …, N_{L-1}`
  let x : Fin (L + 1) → 𝒟.Ω → ℂ := fun m ω => if (m : ℕ) = 0 then 0 else 𝒟.N (m - 1) ω
  have hxm : ∀ m, Measurable (x m) := fun m => by
    simp only [x]
    split_ifs
    exacts [measurable_const, 𝒟.measurable_N _]
  have hGm : Measurable fun ω => TorusVariation.rVar r fun m => x m ω := TorusVariation.measurable_rVar r hxm
  have hU : ∀ z, (TorusVariation.rVar r fun m : Fin (L + 1) => mulp χ (symU φ L m) T a z) ≤
      ∫⁻ ω, TorusVariation.rVar r (fun m => x m (𝒟.σ z ω)) ∂𝒟.ν := by
    intro z
    have hxi : ∀ m, Integrable (fun ω => x m (𝒟.σ z ω)) 𝒟.ν := fun m => by
      simp only [x]
      split_ifs
      exacts [integrable_zero _ _ _, 𝒟.int_σ _ z]
    refine le_trans (le_of_eq ?_) (TorusVariation.rVar_integral_le hr1 hxi)
    congr 1
    funext m
    simp only [x]
    split_ifs with hm
    · have e : symU φ L m = fun _ => 0 := by
        rw [hm]
        exact funext fun y => symU_zero y
      rw [e, mulp_zero_symbol, integral_zero]
    · rw [𝒟.avg]
      congr 3
      omega
  have h1 := 𝒟.nrm_le hP1 hGm hU
  -- `V^r(0, N_0, …) ≤ V^r(N_0, N_1, …) + 2 |N_0|`
  have h2 : ∀ ω, (TorusVariation.rVar r fun m => x m ω) ≤
      (TorusVariation.rVar r fun j : Fin (L + 1) => 𝒟.N j ω) + 2 * ‖𝒟.N 0 ω‖ₑ := by
    intro ω
    have e : (fun m => x m ω) = fun m : Fin (L + 1) =>
        𝒟.N (m - 1 : ℕ) ω + if m = 0 then -𝒟.N 0 ω else 0 := by
      funext m
      simp only [x, Fin.ext_iff, Fin.val_zero]
      split_ifs with hm
      · rw [hm]
        simp
      · rw [add_zero]
    rw [e]
    refine (TorusVariation.rVar_add_le hr1 _ _).trans (add_le_add ?_ ?_)
    · have hmono : Monotone fun m : Fin (L + 1) => (⟨m - 1, by omega⟩ : Fin (L + 1)) :=
        fun a b hab => by
          have : (a : ℕ) ≤ b := hab
          rw [Fin.mk_le_mk]
          omega
      exact TorusVariation.rVar_comp_le hr0 hmono fun j : Fin (L + 1) => 𝒟.N j ω
    · refine (TorusVariation.rVar_le_two_mul hr1 _).trans (mul_le_mul' le_rfl (le_of_eq ?_))
      rw [Finset.sum_eq_single (0 : Fin (L + 1))]
      · rw [ite_eq_left rfl, eNorm_neg, ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne',
          ENNReal.rpow_one]
      · intro m _ hm
        rw [ite_eq_right hm, eNorm_zero, ENNReal.zero_rpow_of_pos hr0]
      · exact fun h => absurd (Finset.mem_univ _) h
  have h3 := h 𝒟.Ω 𝒟.ν 𝒟.ℱ 𝒟.N 𝒟.mart (𝒟.memLp p) L
  have h4 : nrm p.toReal 𝒟.ν (fun ω => ‖𝒟.N 0 ω‖ₑ) ≤
      nrm p.toReal 𝒟.ν fun ω => ‖𝒟.N L ω‖ₑ := by
    rw [← eLpNorm_eq_nrm hp0 hp.ne (𝒟.measurable_N 0).aestronglyMeasurable,
      ← eLpNorm_eq_nrm hp0 hp.ne (𝒟.measurable_N L).aestronglyMeasurable,
      ← eLpNorm_congr_ae (𝒟.mart.condExp_ae_eq (Nat.zero_le L))]
    exact eLpNorm_condExp_le_eLpNorm _ hp1.le
  rw [𝒟.nrm_last] at h3 h4
  have hm1 : Measurable fun ω => TorusVariation.rVar r fun j : Fin (L + 1) => 𝒟.N j ω :=
    TorusVariation.measurable_rVar r fun j => 𝒟.measurable_N j
  have hm2 : Measurable fun ω => ‖𝒟.N 0 ω‖ₑ := (𝒟.measurable_N 0).eNorm
  calc _ ≤ _ := h1
    _ ≤ _ := nrm_mono hP0.le (.of_forall h2)
    _ ≤ _ := nrm_add_le hP1 hm1.aemeasurable (hm2.const_mul 2).aemeasurable
    _ ≤ C * nrm p.toReal μ (fun z => ‖mulp χ 1 T a z‖ₑ) +
          2 * nrm p.toReal μ (fun z => ‖mulp χ 1 T a z‖ₑ) := by
        rw [nrm_const_mul hP0 _ hm2.aemeasurable]
        exact add_le_add h3 (mul_le_mul' le_rfl h4)
    _ = _ := by rw [add_mul]

end CompactVariation

#print axioms CompactVariation.square_D
#print axioms CompactVariation.dual_D
#print axioms CompactVariation.dual_Dt
#print axioms CompactVariation.signed_D
#print axioms CompactVariation.max_U
#print axioms CompactVariation.var_U
