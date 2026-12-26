import VariationCompactGroups.CompactVariation.Assembly
import VariationCompactGroups.CompactVariation.Symbols
import VariationCompactGroups.CompactVariation.ScalesLp

/-!
# Positive part: block endpoints and block sums

Reference: `variation-compact-groups.tex`, Part II, §E5 and §E6
(Proposition E.8, formula (E6.1), Theorem E).
Modelled on `TorusMaximal.Blocks` and `TorusVariation.Scales`.

Model `Md d`, `L = off d`, `f = ∑_{y ∈ T} a_y χ_y`, `A_k f = T_{F_{k+1}} f`, `B_k f = U_{off k} f`.

* `cylinders_model`: Proposition E.5 on the model (`TorusMaximal.exists_cylinders` and Fubini over
  the finite part);
* `sign_bound_model`: Proposition E.8, `‖∑_{k<d} s_k (A_k - B_k) f‖_p ≤ Λ_p ‖f‖_p`, `‖s_k‖ ≤ 1`;
* `square_of_signs`: a square function from an estimate for signs (Khintchine's inequality);
* `konce`: variation along the block endpoints;
* `bloki_unimod`: block sums with coefficients of modulus at most `1`.

Difference from the paper: `bloki_unimod` follows from Abel summation and Proposition E.8 (as in
`TorusMaximal.blocks_signed`), not from the square function; the coefficients may be complex,
because E.8 is proved here for complex `s_k`. Everything is UNCONDITIONAL.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate Nat

noncomputable section

namespace CompactVariation

open private mult_sum from VariationCompactGroups.TorusBasis.CharacterBasis

open private sum_symD_Ik from VariationCompactGroups.CompactVariation.Symbols

/-! ## Truncations as multipliers -/

/-- Truncation to a set `E` is the multiplier with symbol `𝟏_E`. -/
theorem pol_eq_mulp {I X : Type} (χ : I → X → ℂ) (T : Finset I) (a : I → ℂ) (E : Set I) (x : X) :
    pol χ T a E x = mulp χ (ind E) T a x := by
  unfold pol mulp
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ E
  · rw [Set.indicator_of_mem h, ind_of_mem h, Complex.ofReal_one, one_mul]
  · simp only [Set.indicator_of_notMem h, ind_of_notMem h, Complex.ofReal_zero, zero_mul]

private lemma pol_univ_eq_mulp {I X : Type} (χ : I → X → ℂ) (T : Finset I) (a : I → ℂ) (x : X) :
    pol χ T a Set.univ x = mulp χ 1 T a x := by
  rw [pol_univ]
  unfold mulp
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Pi.one_apply, Complex.ofReal_one, one_mul]

private lemma measurable_mulp_model (d : ℕ) (σ : Md d → ℝ) (T : Finset (Md d)) (a : Md d → ℂ) :
    Measurable (mulp (χd d) σ T a) :=
  measurable_mulp T a (uklad_model d).measurable σ

/-! ## Cylinders on the model (Proposition E.5) -/

/-- A multiplier on `𝕋^d` acting on a polynomial whose frequencies are projections of model
frequencies. -/
private lemma mult_fiber {d : ℕ} (T : Finset (Md d)) (c : Md d → ℂ) (σ : (Fin d → ℤ) → ℝ) :
    TorusBasis.mult σ (∑ y ∈ T, c y • TorusBasis.charN y.1 : C(Fin d → UnitAddCircle, ℂ)) =
      ∑ y ∈ T, ((σ y.1 : ℂ) * c y) • TorusBasis.charN y.1 := by
  classical
  have hm : ∀ y ∈ T, y.1 ∈ T.image Prod.fst := fun y hy => Finset.mem_image_of_mem _ hy
  have e1 : (∑ y ∈ T, c y • TorusBasis.charN y.1 : C(Fin d → UnitAddCircle, ℂ)) =
      ∑ s ∈ T.image Prod.fst, (∑ y ∈ T with y.1 = s, c y) • TorusBasis.charN s := by
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]
  have e2 : (∑ y ∈ T, ((σ y.1 : ℂ) * c y) • TorusBasis.charN y.1 : C(Fin d → UnitAddCircle, ℂ)) =
      ∑ s ∈ T.image Prod.fst, ((σ s : ℂ) * ∑ y ∈ T with y.1 = s, c y) • TorusBasis.charN s := by
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]
  rw [e1, e2, mult_sum]

/-- **Proposition E.5 on the model**: the cylindrical projections `T_{H_m}` act on `L^p` in the
vector-valued sense, with a constant depending only on `p`. -/
theorem cylinders_model {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ v : ℝ≥0∞, v ≠ ∞ ∧
    ∀ (d : ℕ) (S : Finset ℕ) (T : Finset (Md d)) (b : ℕ → Md d → ℂ),
    TorusMaximal.nrm p.toReal (μd d) (fun x =>
        (∑ m ∈ S, ‖mulp (χd d) (ind (HH d m)) T (b m) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
      v * TorusMaximal.nrm p.toReal (μd d) fun x =>
        (∑ m ∈ S, ‖mulp (χd d) 1 T (b m) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 ≤ p.toReal := (TorusBasis.Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨v, -, hv⟩ := TorusMaximal.exists_cylinders hp1 hp
  refine ⟨ENNReal.ofReal v, ENNReal.ofReal_ne_top, fun d S T b => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : Xd d → ℝ≥0∞, G = fun x =>
      (∑ m ∈ S, ‖mulp (χd d) (ind (HH d m)) T (b m) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Xd d → ℝ≥0∞, H = fun x =>
      (∑ m ∈ S, ‖mulp (χd d) 1 T (b m) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hG, ← hH]
  have hGm : Measurable G := by
    rw [hG]
    exact (Finset.measurable_fun_sum _ fun m _ =>
      ((measurable_mulp_model d _ T _).eNorm.pow_const _)).pow_const _
  have hHm : Measurable H := by
    rw [hH]
    exact (Finset.measurable_fun_sum _ fun m _ =>
      ((measurable_mulp_model d _ T _).eNorm.pow_const _)).pow_const _
  -- for a fixed finite part `z` this is the estimate on the torus
  have hz : ∀ z : Fin d → ZMod (d !),
      ∫⁻ θ, G (θ, z) ^ p.toReal ∂TorusBasis.haarN d ≤
        ENNReal.ofReal v ^ p.toReal * ∫⁻ θ, H (θ, z) ^ p.toReal ∂TorusBasis.haarN d := by
    intro z
    let c : ℕ → Md d → ℂ := fun m y => b m y * GroupBasis.charF (fun _ : Fin d => d !) y.2 z
    let g : S → C(Fin d → UnitAddCircle, ℂ) := fun m => ∑ y ∈ T, c m y • TorusBasis.charN y.1
    have hg : ∀ m, TorusBasis.IsTrigPoly (g m) := by
      intro m
      classical
      refine ⟨T.image Prod.fst, fun s => ∑ y ∈ T with y.1 = s, c m y, ?_⟩
      have hm : ∀ y ∈ T, y.1 ∈ T.image Prod.fst := fun y hy => Finset.mem_image_of_mem _ hy
      simp only [g]
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]
    have key := hv (κ := S) (fun m => HHz d m) (fun m => cen d m) (fun m => JJ d m)
      (fun m i => isWall_JJ d m i) (fun m y => add_cen_mem_HHz d m y) g hg
    have e1 : ∀ (m : S) θ, mulp (χd d) (ind (HH d m)) T (b m) (θ, z) =
        TorusBasis.mult (TorusBasis.ind (HHz d m)) (g m) θ := by
      intro m θ
      simp only [g]
      rw [mult_fiber]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, mulp]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hi : ind (HH d m) y = TorusBasis.ind (HHz d m) y.1 := rfl
      have hc : χd d y (θ, z) =
          TorusBasis.charN y.1 θ * GroupBasis.charF (fun _ : Fin d => d !) y.2 z := rfl
      rw [hi, hc]
      simp only [c]
      ring
    have e2 : ∀ (m : S) θ, mulp (χd d) 1 T (b m) (θ, z) = g m θ := by
      intro m θ
      simp only [g, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, mulp]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hc : χd d y (θ, z) =
          TorusBasis.charN y.1 θ * GroupBasis.charF (fun _ : Fin d => d !) y.2 z := rfl
      rw [hc, Pi.one_apply, Complex.ofReal_one]
      simp only [c]
      ring
    have hsq : ∀ u : S → C(Fin d → UnitAddCircle, ℂ),
        eLpNorm (fun θ => √(∑ m, ‖u m θ‖ ^ 2)) p (TorusBasis.haarN d) =
          TorusMaximal.nrm p.toReal (TorusBasis.haarN d) fun θ =>
            (∑ m : S, ‖u m θ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      intro u
      have hc : Continuous fun θ => √(∑ m, ‖u m θ‖ ^ 2) :=
        Real.continuous_sqrt.comp (continuous_finsetSum _ fun m _ => (u m).continuous.norm.pow 2)
      rw [TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne hc.aestronglyMeasurable]
      refine congrArg _ (funext fun θ => ?_)
      rw [sq_enorm, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
    have eG : (fun θ => G (θ, z)) = fun θ =>
        (∑ m : S, ‖TorusBasis.mult (TorusBasis.ind (HHz d m)) (g m) θ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      funext θ
      rw [hG]
      dsimp only
      rw [← Finset.sum_coe_sort S]
      simp only [e1]
    have eH : (fun θ => H (θ, z)) = fun θ =>
        (∑ m : S, ‖g m θ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      funext θ
      rw [hH]
      dsimp only
      rw [← Finset.sum_coe_sort S]
      simp only [e2]
    rw [hsq, hsq, ← eG, ← eH] at key
    have h2 := ENNReal.rpow_le_rpow key hP0.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hP0.le, TorusMaximal.nrm_rpow hP0, TorusMaximal.nrm_rpow hP0] at h2
  have htot : ∫⁻ x, G x ^ p.toReal ∂μd d ≤
      ENNReal.ofReal v ^ p.toReal * ∫⁻ x, H x ^ p.toReal ∂μd d := by
    have hm : μd d = (TorusBasis.haarN d).prod (GroupBasis.unifPi fun _ : Fin d => d !) := rfl
    rw [hm, lintegral_prod_symm _ (hGm.pow_const _).aemeasurable,
      lintegral_prod_symm _ (hHm.pow_const _).aemeasurable,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hP0.le ENNReal.ofReal_ne_top)]
    exact lintegral_mono hz
  refine (ENNReal.rpow_le_rpow htot (by positivity : (0 : ℝ) ≤ 1 / p.toReal)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
  rfl

/-! ## A multiplier whose symbol has a small sum of moduli -/

/-- A multiplier with symbol `E` satisfying `∑_y ‖E y‖ ≤ 1` is a contraction on `L^P`. -/
theorem nrm_le_of_sum_le_one {X I : Type} [MeasurableSpace X] [AddCommGroup I] {μ : Measure X}
    [IsProbabilityMeasure μ] {χ : I → X → ℂ} (hu : GroupBasis.CharSystem μ χ) {P : ℝ} (hP : 1 ≤ P)
    (T : Finset I) (a E : I → ℂ) (hE : ∑ y ∈ T, ‖E y‖ ≤ 1) :
    TorusMaximal.nrm P μ (fun x => ‖∑ y ∈ T, E y * a y * χ y x‖ₑ) ≤
      TorusMaximal.nrm P μ fun x => ‖∑ y ∈ T, a y * χ y x‖ₑ := by
  classical
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  obtain ⟨f, hf⟩ : ∃ f : X → ℂ, f = fun x => ∑ y ∈ T, a y * χ y x := ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hf]
    exact Finset.measurable_fun_sum _ fun y _ => (hu.measurable y).const_mul _
  have hfx : ∀ x, ∑ y ∈ T, a y * χ y x = f x := fun x => by rw [hf]
  simp only [hfx]
  obtain ⟨N, hN⟩ : ∃ N, N = TorusMaximal.nrm P μ fun x => ‖f x‖ₑ := ⟨_, rfl⟩
  rw [← hN]
  have hzero : ∀ x, χ 0 x = 1 := by
    intro x
    have h := hu.map_add 0 0 x
    rw [add_zero] at h
    have h0 : χ 0 x ≠ 0 := by
      intro h0
      have h1 := hu.norm_eq_one 0 x
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    exact mul_left_cancel₀ h0 (by rw [mul_one, ← h])
  have hi : ∀ i, Integrable (χ i) μ := fun i =>
    Integrable.of_bound (hu.measurable i).aestronglyMeasurable 1
      (.of_forall fun x => (hu.norm_eq_one i x).le)
  -- coefficients
  have hcoef : ∀ y ∈ T, ∫ x, f x * χ (-y) x ∂μ = a y := by
    intro y hy
    have e : ∀ x, f x * χ (-y) x = ∑ z ∈ T, a z * χ (z + -y) x := by
      intro x
      rw [← hfx, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by rw [hu.map_add, mul_assoc]
    simp only [e]
    rw [integral_finsetSum _ fun z _ => (hi _).const_mul _]
    rw [Finset.sum_eq_single y]
    · rw [integral_const_mul, add_neg_cancel]
      simp only [hzero, integral_const, probReal_univ, one_smul, mul_one]
    · intro z _ hz
      rw [integral_const_mul, hu.integral_eq_zero, mul_zero]
      rw [← sub_eq_add_neg]
      exact sub_ne_zero.2 hz
    · exact fun h => absurd hy h
  have ha : ∀ y ∈ T, ‖a y‖ₑ ≤ N := by
    intro y hy
    have h1 : ‖a y‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
      rw [← hcoef y hy]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun x => ?_))
      rw [eNorm_mul, ← ofReal_norm (χ (-y) x), hu.norm_eq_one, ENNReal.ofReal_one, mul_one]
    refine h1.trans ?_
    have h2 := eLpNorm'_le_eLpNorm'_of_exponent_le (f := f) one_pos hP μ
      hfm.aestronglyMeasurable
    rw [hN]
    simpa only [eLpNorm'_eq_lintegral_eNorm, ENNReal.rpow_one, one_div, inv_one, TorusMaximal.nrm] using h2
  refine nrm_le_of_bound hP0 fun x => ?_
  refine (eNorm_sum_le _ _).trans ?_
  calc ∑ y ∈ T, ‖E y * a y * χ y x‖ₑ ≤ ∑ y ∈ T, ENNReal.ofReal ‖E y‖ * N := by
        refine Finset.sum_le_sum fun y hy => ?_
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm (χ y x), hu.norm_eq_one, ENNReal.ofReal_one,
          mul_one, ← ofReal_norm (E y)]
        exact mul_le_mul' le_rfl (ha y hy)
    _ = ENNReal.ofReal (∑ y ∈ T, ‖E y‖) * N := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun y _ => norm_nonneg _]
    _ ≤ 1 * N := mul_le_mul' (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hE) le_rfl
    _ = N := one_mul N

/-! ## Proposition E.8 -/

/-- `A_k f = T_{F_{k+1}} f`. -/
private def AAq (d : ℕ) (T : Finset (Md d)) (a : Md d → ℂ) (k : ℕ) (x : Xd d) : ℂ :=
  mulp (χd d) (ind {y : Md d | emb d y ∈ F (k + 1)}) T a x

/-- `B_k f = U_{off k} f`. -/
private def BBq (d : ℕ) (T : Finset (Md d)) (a : Md d → ℂ) (k : ℕ) (x : Xd d) : ℂ :=
  mulp (χd d) (symU (phi d) (off d) (off k)) T a x

private lemma measurable_AAq (d : ℕ) (T : Finset (Md d)) (a : Md d → ℂ) (k : ℕ) :
    Measurable (AAq d T a k) :=
  measurable_mulp_model d _ T a

private lemma measurable_BBq (d : ℕ) (T : Finset (Md d)) (a : Md d → ℂ) (k : ℕ) :
    Measurable (BBq d T a k) :=
  measurable_mulp_model d _ T a

/-- **Proposition E.8**: `‖∑_{k<d} s_k (A_k - B_k) f‖_p ≤ Λ_p ‖f‖_p` for `‖s_k‖ ≤ 1`, with a
constant independent of `d`. -/
private theorem sign_bound_model {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ Λ : ℝ≥0∞, Λ ≠ ∞ ∧
    ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ), ∀ s : ℕ → ℂ, (∀ k, ‖s k‖ ≤ 1) →
    TorusMaximal.nrm p.toReal (μd d)
        (fun x => ‖∑ k ∈ Finset.range d, s k * (AAq d T a k x - BBq d T a k x)‖ₑ) ≤
      Λ * TorusMaximal.nrm p.toReal (μd d) fun x => ‖mulp (χd d) 1 T a x‖ₑ := by
  have hP1 : 1 ≤ p.toReal := (TorusBasis.Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := dual_Dt hp1 hp
  obtain ⟨v, hv0, hv⟩ := cylinders_model hp1 hp
  obtain ⟨C₂, hC₂, h2⟩ := square_D hp1 hp
  refine ⟨C₁ * (v * C₂) + 1, by finiteness, fun d hd T a s hs => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = TorusMaximal.nrm p.toReal (μd d) fun x => ‖mulp (χd d) 1 T a x‖ₑ := ⟨_, rfl⟩
  rw [← hN]
  -- `gc m = s_{n_m} D_m f`, `A m = T_{H_m} (gc m)`
  let gc : ℕ → Md d → ℂ := fun m y => s (tr m) * (symD (phi d) (off d) m y : ℂ) * a y
  let A : ℕ → Md d → ℂ := fun m y => (ind (HH d m) y : ℂ) * gc m y
  let E : Md d → ℂ := fun y => ∑ k ∈ Finset.range d, s k * (symE d k y : ℂ)
  let main : Xd d → ℂ := fun x =>
    ∑ m ∈ Finset.Icc 1 (off d), mulp (χd d) (symDt (phi d) (off d) m) T (A m) x
  let rem : Xd d → ℂ := fun x => ∑ y ∈ T, E y * a y * χd d y x
  -- identity on the symbols
  have hsym : ∀ y : Md d,
      ∑ k ∈ Finset.range d, s k *
        ((ind {y : Md d | emb d y ∈ F (k + 1)} y : ℂ) -
          (symU (phi d) (off d) (off k) y : ℂ)) =
      (∑ m ∈ Finset.Icc 1 (off d), (symDt (phi d) (off d) m y : ℂ) *
        ((ind (HH d m) y : ℂ) * (s (tr m) * (symD (phi d) (off d) m y : ℂ)))) + E y := by
    intro y
    simp only [E]
    rw [← sum_Ik, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrArg (fun t : ℝ => (t : ℂ)) (ind_sub_symU_eq d k y)
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul] at h
    rw [h, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [tr_of_mem_Ik hm]
    ring
  have hsplit : ∀ x, ∑ k ∈ Finset.range d, s k * (AAq d T a k x - BBq d T a k x) =
      main x + rem x := by
    intro x
    have eL : ∑ k ∈ Finset.range d, s k * (AAq d T a k x - BBq d T a k x) =
        ∑ y ∈ T, (∑ k ∈ Finset.range d, s k *
          ((ind {y : Md d | emb d y ∈ F (k + 1)} y : ℂ) -
            (symU (phi d) (off d) (off k) y : ℂ))) * (a y * χd d y x) := by
      simp only [AAq, BBq, mulp, Finset.sum_mul]
      rw [Finset.sum_comm (s := T)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have eM : main x = ∑ y ∈ T, (∑ m ∈ Finset.Icc 1 (off d),
        (symDt (phi d) (off d) m y : ℂ) *
          ((ind (HH d m) y : ℂ) * (s (tr m) * (symD (phi d) (off d) m y : ℂ)))) *
          (a y * χd d y x) := by
      simp only [main, A, gc, mulp, Finset.sum_mul]
      rw [Finset.sum_comm (s := T)]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => by ring
    have eR : rem x = ∑ y ∈ T, E y * (a y * χd d y x) :=
      Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
    rw [eL, eM, eR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hsym y, add_mul]
  -- main part
  have hmain : TorusMaximal.nrm p.toReal (μd d) (fun x => ‖main x‖ₑ) ≤ C₁ * (v * C₂) * N := by
    have s1 := h1 (uklad_model d) (skale_phi d) T A
    have s2 := hv d (Finset.Icc 1 (off d)) T gc
    have s3 := h2 (uklad_model d) (skale_phi d) T a
    have e2 : ∀ (m : ℕ) (x : Xd d),
        mulp (χd d) 1 T (A m) x = mulp (χd d) (ind (HH d m)) T (gc m) x := by
      intro m x
      unfold mulp
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [A, Pi.one_apply, Complex.ofReal_one, one_mul]
    have e3 : ∀ (m : ℕ) (x : Xd d),
        mulp (χd d) 1 T (gc m) x = s (tr m) * mulp (χd d) (symD (phi d) (off d) m) T a x := by
      intro m x
      unfold mulp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [gc, Pi.one_apply, Complex.ofReal_one, one_mul]
      ring
    have s4 : TorusMaximal.nrm p.toReal (μd d) (fun x =>
          (∑ m ∈ Finset.Icc 1 (off d), ‖mulp (χd d) 1 T (gc m) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
        C₂ * N := by
      rw [hN]
      refine le_trans (TorusMaximal.nrm_mono hP0.le (.of_forall fun x => ?_)) s3
      refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [e3, eNorm_mul, ← ofReal_norm (s (tr m))]
      refine mul_le_of_le_one_left' ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hs _)
    simp only [e2] at s1
    refine (s1.trans (mul_le_mul' le_rfl (s2.trans (mul_le_mul' le_rfl s4)))).trans (le_of_eq ?_)
    ring
  -- remainder
  have hrem : TorusMaximal.nrm p.toReal (μd d) (fun x => ‖rem x‖ₑ) ≤ N := by
    have hE : ∑ y ∈ T, ‖E y‖ ≤ 1 := by
      refine le_trans (Finset.sum_le_sum fun y _ => ?_) (sum_abs_symE_le hd T)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hs k)
    have h := nrm_le_of_sum_le_one (uklad_model d).toCharSystem hP1 T a E hE
    rw [hN]
    refine h.trans (le_of_eq (congrArg _ (funext fun x => congrArg _ ?_)))
    unfold mulp
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Pi.one_apply, Complex.ofReal_one, one_mul]
  have hmm : Measurable fun x => ‖main x‖ₑ :=
    (Finset.measurable_fun_sum _ fun m _ => measurable_mulp_model d _ T _).eNorm
  have hrm : Measurable fun x => ‖rem x‖ₑ :=
    (Finset.measurable_fun_sum _ fun y _ => ((uklad_model d).measurable y).const_mul _).eNorm
  calc TorusMaximal.nrm p.toReal (μd d)
        (fun x => ‖∑ k ∈ Finset.range d, s k * (AAq d T a k x - BBq d T a k x)‖ₑ)
      ≤ TorusMaximal.nrm p.toReal (μd d) (fun x => ‖main x‖ₑ + ‖rem x‖ₑ) :=
        TorusMaximal.nrm_mono hP0.le (.of_forall fun x => by rw [hsplit]; exact eNorm_add_le _ _)
    _ ≤ _ := TorusMaximal.nrm_add_le hP1 hmm.aemeasurable hrm.aemeasurable
    _ ≤ C₁ * (v * C₂) * N + N := add_le_add hmain hrem
    _ = _ := by rw [add_mul, one_mul]

/-! ## A square function from an estimate for signs -/

/-- If `‖∑_{k<d} s_k w_k‖_P ≤ M` for all signs `s`, then
`‖(∑_{k<d} |w_k|²)^{1/2}‖_P ≤ A_P M` (Khintchine's inequality). -/
theorem square_of_signs {P : ℝ} (hP0 : 0 < P) : ∃ A : ℝ≥0∞, A ≠ ∞ ∧
    ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (d : ℕ) (w : ℕ → α → ℂ),
      (∀ k, Measurable (w k)) → ∀ M : ℝ≥0∞,
      (∀ s : ℕ → ℂ, (∀ k, ‖s k‖ ≤ 1) →
        TorusMaximal.nrm P μ (fun x => ‖∑ k ∈ Finset.range d, s k * w k x‖ₑ) ≤ M) →
      TorusMaximal.nrm P μ (fun x =>
        (∑ k ∈ Finset.range d, ‖w k x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤ A * M := by
  obtain ⟨A', hA'1, hK⟩ := TorusVariation.khin hP0
  have hA'0 : 0 < A' := zero_lt_one.trans_le hA'1
  refine ⟨ENNReal.ofReal A' ^ (1 / P), by finiteness, ?_⟩
  intro α _ μ d w hw M hM
  let sgn : Finset ℕ → ℕ → ℂ := fun t k => if k ∈ t then 1 else -1
  have hsgn : ∀ t k, ‖sgn t k‖ ≤ 1 := fun t k => by
    simp only [sgn]
    split_ifs <;> simp
  have hpt : ∀ x, ((∑ k ∈ Finset.range d, ‖w k x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ P ≤
      ENNReal.ofReal A' * ((2 : ℝ≥0∞) ^ d)⁻¹ * ∑ t ∈ (Finset.range d).powerset,
        ‖∑ k ∈ Finset.range d, sgn t k * w k x‖ₑ ^ P := by
    intro x
    have h := (hK d fun k => w k x).1
    have e1 : ∀ t, ∑ j ∈ Finset.range d, (if j ∈ t then w j x else -w j x) =
        ∑ k ∈ Finset.range d, sgn t k * w k x := by
      intro t
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [sgn]
      split_ifs <;> simp
    simp only [e1] at h
    rw [inv_mul_le_iff₀ hA'0] at h
    have h2 := ENNReal.ofReal_le_ofReal h
    have e3 : ((∑ k ∈ Finset.range d, ‖w k x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ P =
        ENNReal.ofReal ((∑ k ∈ Finset.range d, ‖w k x‖ ^ 2) ^ (P / 2)) := by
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
  have hint : ∀ t, ∫⁻ x, ‖∑ k ∈ Finset.range d, sgn t k * w k x‖ₑ ^ P ∂μ ≤ M ^ P := by
    intro t
    rw [← TorusMaximal.nrm_rpow hP0]
    exact ENNReal.rpow_le_rpow (hM (sgn t) (hsgn t)) hP0.le
  have hmt : ∀ t, Measurable fun x => ‖∑ k ∈ Finset.range d, sgn t k * w k x‖ₑ ^ P := fun t =>
    (Finset.measurable_fun_sum _ fun k _ => (hw k).const_mul _).eNorm.pow_const _
  have htot : ∫⁻ x, ((∑ k ∈ Finset.range d, ‖w k x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ P ∂μ ≤
      ENNReal.ofReal A' * M ^ P := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun t _ => hmt t),
      lintegral_finsetSum _ fun t _ => hmt t, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    calc ((2 : ℝ≥0∞) ^ d)⁻¹ * _ ≤ ((2 : ℝ≥0∞) ^ d)⁻¹ *
          ∑ _t ∈ (Finset.range d).powerset, M ^ P :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun t _ => hint t)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, nsmul_eq_mul,
            ← mul_assoc]
          push_cast
          rw [ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]
  refine (ENNReal.rpow_le_rpow htot (by positivity : (0 : ℝ) ≤ 1 / P)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hP0.ne', ENNReal.rpow_one]

/-! ## Block endpoints -/

/-- The block `h_{k+1} = (T_{F_{k+1}} - T_{F_k}) f`. -/
def blok (d k : ℕ) (T : Finset (Md d)) (a : Md d → ℂ) (x : Xd d) : ℂ :=
  pol (χd d) T a {y | emb d y ∈ F (k + 1) \ F k} x

/-- Theorem E, the variation along the block endpoints. -/
theorem konce {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞) (hr : 2 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ),
    TorusMaximal.nrm p.toReal (μd d) (fun x => TorusVariation.rVar r fun k : Fin (d + 1) =>
        pol (χd d) T a {y | emb d y ∈ F k} x) ≤
      C * TorusMaximal.nrm p.toReal (μd d) fun x => ‖pol (χd d) T a Set.univ x‖ₑ := by
  have hP1 : 1 ≤ p.toReal := (TorusBasis.Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨C₁, hC₁, hU⟩ := var_U hp1 hp hr
  obtain ⟨Λ, hΛ, hsign⟩ := sign_bound_model hp1 hp
  obtain ⟨A, hA, hsq⟩ := square_of_signs hP0
  refine ⟨C₁ + 2 * (A * Λ), by finiteness, fun d hd T a => ?_⟩
  simp only [pol_univ_eq_mulp]
  obtain ⟨N, hN⟩ : ∃ N, N = TorusMaximal.nrm p.toReal (μd d) fun x => ‖mulp (χd d) 1 T a x‖ₑ := ⟨_, rfl⟩
  rw [← hN]
  -- square function of the remainders `W_k = A_k - B_k`
  obtain ⟨Q, hQ⟩ : ∃ Q : Xd d → ℝ≥0∞, Q = fun x =>
      (∑ k ∈ Finset.range d, ‖AAq d T a k x - BBq d T a k x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    ⟨_, rfl⟩
  have hWm : ∀ k, Measurable fun x => AAq d T a k x - BBq d T a k x := fun k =>
    (measurable_AAq d T a k).sub (measurable_BBq d T a k)
  have hQm : Measurable Q := by
    rw [hQ]
    exact (Finset.measurable_fun_sum _ fun k _ => ((hWm k).eNorm.pow_const _)).pow_const _
  have hQle : TorusMaximal.nrm p.toReal (μd d) Q ≤ A * (Λ * N) := by
    rw [hQ]
    refine hsq (μd d) d (fun k x => AAq d T a k x - BBq d T a k x) hWm (Λ * N) fun s hs => ?_
    rw [hN]
    exact hsign d hd T a s hs
  -- the sampled `U_m`
  obtain ⟨V, hV⟩ : ∃ V : Xd d → ℝ≥0∞, V = fun x =>
      TorusVariation.rVar r fun m : Fin (off d + 1) => mulp (χd d) (symU (phi d) (off d) m) T a x :=
    ⟨_, rfl⟩
  have hVm : Measurable V := by
    rw [hV]
    exact TorusVariation.measurable_rVar r fun m => measurable_mulp_model d _ T a
  have hVle : TorusMaximal.nrm p.toReal (μd d) V ≤ C₁ * N := by
    rw [hV, hN]
    exact hU (uklad_model d) (skale_phi d) T a
  have hpt : ∀ x, (TorusVariation.rVar r fun k : Fin (d + 1) => pol (χd d) T a {y | emb d y ∈ F k} x) ≤
      V x + 2 * Q x := by
    intro x
    let B : Fin (d + 1) → ℂ := fun k => BBq d T a ((k : ℕ) - 1) x
    let W : Fin (d + 1) → ℂ := fun k => pol (χd d) T a {y | emb d y ∈ F k} x - B k
    have hW0 : W 0 = 0 := by
      have h1 : pol (χd d) T a {y | emb d y ∈ F ((0 : Fin (d + 1)) : ℕ)} x = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [Set.indicator_of_notMem, zero_mul]
        intro h
        rw [Set.mem_ofPred_eq, Fin.val_zero, F_zero] at h
        exact absurd h (Finset.notMem_empty _)
      have h2 : B 0 = 0 := by
        simp only [B, BBq, Fin.val_zero, Nat.zero_sub, off_zero]
        unfold mulp
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [symU_zero, Complex.ofReal_zero, zero_mul, zero_mul]
      simp only [W]
      rw [h1, h2, sub_zero]
    have hWs : ∀ j : Fin d, W j.succ = AAq d T a j x - BBq d T a j x := by
      intro j
      simp only [W, B, AAq, Fin.val_succ, Nat.add_sub_cancel]
      rw [pol_eq_mulp]
    have e : (fun k : Fin (d + 1) => pol (χd d) T a {y | emb d y ∈ F k} x) =
        fun k => B k + W k := by
      funext k
      simp only [W]
      ring
    rw [e]
    refine (TorusVariation.rVar_add_le hr1 _ _).trans (add_le_add ?_ ?_)
    · have hmono : Monotone fun k : Fin (d + 1) =>
          (⟨off ((k : ℕ) - 1), Nat.lt_succ_of_le (off_strictMono.monotone (by omega))⟩ :
            Fin (off d + 1)) := by
        intro i j hij
        have h : (i : ℕ) ≤ j := hij
        rw [Fin.mk_le_mk]
        exact off_strictMono.monotone (by omega)
      rw [hV]
      exact TorusVariation.rVar_comp_le hr0 hmono
        fun m : Fin (off d + 1) => mulp (χd d) (symU (phi d) (off d) m) T a x
    · refine (TorusVariation.rVar_le_two_mul hr1 _).trans (mul_le_mul' le_rfl ?_)
      refine (TorusVariation.lr_le_l2 _ _ hr.le).trans (le_of_eq ?_)
      rw [hQ]
      dsimp only
      rw [Fin.sum_univ_succ, hW0, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_add,
        ← Fin.sum_univ_eq_sum_range fun k => ‖AAq d T a k x - BBq d T a k x‖ₑ ^ (2 : ℝ)]
      simp only [hWs]
  calc _ ≤ TorusMaximal.nrm p.toReal (μd d) (fun x => V x + 2 * Q x) :=
        TorusMaximal.nrm_mono hP0.le (.of_forall hpt)
    _ ≤ TorusMaximal.nrm p.toReal (μd d) V + TorusMaximal.nrm p.toReal (μd d) (fun x => 2 * Q x) :=
        TorusMaximal.nrm_add_le hP1 hVm.aemeasurable (hQm.const_mul 2).aemeasurable
    _ ≤ C₁ * N + 2 * (A * (Λ * N)) := by
        rw [TorusMaximal.nrm_const_mul hP0 _ hQm.aemeasurable]
        exact add_le_add hVle (mul_le_mul' le_rfl hQle)
    _ = _ := by ring

/-! ## Block sums -/

private lemma blok_eq_mdiff (d : ℕ) (T : Finset (Md d)) (a : Md d → ℂ) (k : ℕ) (x : Xd d) :
    blok d k T a x = TorusBasis.mdiff (fun k (_ : Unit) => AAq d T a k x) k () := by
  cases k with
  | zero =>
    change pol (χd d) T a {y | emb d y ∈ F (0 + 1) \ F 0} x = AAq d T a 0 x
    rw [AAq, ← pol_eq_mulp]
    refine pol_congr _ _ _ (fun y _ => ?_) x
    simp only [Set.mem_ofPred_eq, F_zero, Finset.sdiff_empty]
  | succ k =>
    change pol (χd d) T a {y | emb d y ∈ F (k + 1 + 1) \ F (k + 1)} x =
      AAq d T a (k + 1) x - AAq d T a k x
    unfold AAq mulp pol
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : emb d y ∈ F (k + 1)
    · have h2 : emb d y ∈ F (k + 1 + 1) := F_mono (Nat.le_succ _) h1
      rw [Set.indicator_of_notMem, ind_of_mem, ind_of_mem]
      · ring
      · exact h1
      · exact h2
      · exact fun h => (Finset.mem_sdiff.1 h).2 h1
    · by_cases h2 : emb d y ∈ F (k + 1 + 1)
      · rw [Set.indicator_of_mem, ind_of_mem, ind_of_notMem]
        · push_cast
          ring
        · exact h1
        · exact h2
        · exact Finset.mem_sdiff.2 ⟨h2, h1⟩
      · rw [Set.indicator_of_notMem, ind_of_notMem, ind_of_notMem]
        · ring
        · exact h1
        · exact h2
        · exact fun h => h2 (Finset.mem_sdiff.1 h).1

/-- The part `B`: `∑_k c_k (U_{off k} - U_{off (k-1)}) f = ∑_m t_m D_m f`, `t_m = c_{tr m + 1}`. -/
private lemma sum_mdiff_BBq {d : ℕ} (hd : 1 ≤ d) (T : Finset (Md d)) (a : Md d → ℂ)
    (c : ℕ → ℂ) (x : Xd d) :
    ∑ k ∈ Finset.range d, c k * TorusBasis.mdiff (fun k (_ : Unit) => BBq d T a k x) k () =
      ∑ m ∈ Finset.Icc 1 (off d), (if tr m + 1 < d then c (tr m + 1) else 0) *
        mulp (χd d) (symD (phi d) (off d) m) T a x := by
  obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 := ⟨d - 1, by omega⟩
  have h0 : BBq (q + 1) T a 0 x = 0 := by
    unfold BBq mulp
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [off_zero, symU_zero, Complex.ofReal_zero, zero_mul, zero_mul]
  have hstep : ∀ k < q, BBq (q + 1) T a (k + 1) x - BBq (q + 1) T a k x =
      ∑ m ∈ Ik k, mulp (χd (q + 1)) (symD (phi (q + 1)) (off (q + 1)) m) T a x := by
    intro k hk
    unfold BBq mulp
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h := sum_symD_Ik (d := q + 1) (Nat.lt_succ_of_lt hk) y
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, h]
    push_cast
    ring
  rw [Finset.sum_range_succ', ← sum_Ik, Finset.sum_range_succ]
  simp only [TorusBasis.mdiff, h0, mul_zero, add_zero]
  have hlast : ∑ m ∈ Ik q, (if tr m + 1 < q + 1 then c (tr m + 1) else 0) *
      mulp (χd (q + 1)) (symD (phi (q + 1)) (off (q + 1)) m) T a x = 0 :=
    Finset.sum_eq_zero fun m hm => by
      rw [tr_of_mem_Ik hm, ite_eq_right (lt_irrefl _), zero_mul]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [hstep k hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [tr_of_mem_Ik hm, ite_eq_left (by omega)]

/-- Block sums with coefficients of modulus at most `1`. -/
theorem bloki_unimod {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ), ∀ c : ℕ → ℂ, (∀ k, ‖c k‖ ≤ 1) →
    TorusMaximal.nrm p.toReal (μd d) (fun x => ‖∑ k ∈ Finset.range d, c k * blok d k T a x‖ₑ) ≤
      C * TorusMaximal.nrm p.toReal (μd d) fun x => ‖pol (χd d) T a Set.univ x‖ₑ := by
  have hP1 : 1 ≤ p.toReal := (TorusBasis.Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨Λ, hΛ, hsign⟩ := sign_bound_model hp1 hp
  obtain ⟨C₁, hC₁, hD⟩ := signed_D hp1 hp
  refine ⟨2 * Λ + 2 * C₁, by finiteness, fun d hd T a c hc => ?_⟩
  simp only [pol_univ_eq_mulp]
  obtain ⟨N, hN⟩ : ∃ N, N = TorusMaximal.nrm p.toReal (μd d) fun x => ‖mulp (χd d) 1 T a x‖ₑ := ⟨_, rfl⟩
  rw [← hN]
  obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 := ⟨d - 1, by omega⟩
  -- the coefficients after Abel summation, divided by 2
  let s : ℕ → ℂ := fun k => (c k - if k < q then c (k + 1) else 0) / 2
  have hs : ∀ k, ‖s k‖ ≤ 1 := by
    intro k
    have h2 : ‖(if k < q then c (k + 1) else 0 : ℂ)‖ ≤ 1 := by
      split_ifs
      · exact hc _
      · simp
    have h3 := norm_sub_le (c k) (if k < q then c (k + 1) else 0)
    simp only [s]
    rw [norm_div, RCLike.norm_ofNat, div_le_one (by norm_num : (0 : ℝ) < 2)]
    linarith [hc k]
  let t : ℕ → ℂ := fun m => if tr m + 1 < q + 1 then c (tr m + 1) else 0
  have ht : ∀ m, ‖t m‖ ≤ 1 := by
    intro m
    simp only [t]
    split_ifs
    · exact hc _
    · simp
  obtain ⟨main, hmain⟩ : ∃ main : Xd (q + 1) → ℂ, main = fun x =>
      ∑ k ∈ Finset.range (q + 1), s k * (AAq (q + 1) T a k x - BBq (q + 1) T a k x) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : (ℕ → ℝ) → Xd (q + 1) → ℂ, S = fun u x =>
      ∑ m ∈ Finset.Icc 1 (off (q + 1)),
        (u m : ℂ) * mulp (χd (q + 1)) (symD (phi (q + 1)) (off (q + 1)) m) T a x := ⟨_, rfl⟩
  have hid : ∀ x, ∑ k ∈ Finset.range (q + 1), c k * blok (q + 1) k T a x =
      2 * main x + (S (fun m => (t m).re) x + Complex.I * S (fun m => (t m).im) x) := by
    intro x
    have e : ∀ k, c k - (if k < q then c (k + 1) else 0) = 2 * s k := by
      intro k
      simp only [s]
      ring
    have eS : S (fun m => (t m).re) x + Complex.I * S (fun m => (t m).im) x =
        ∑ k ∈ Finset.range (q + 1), c k *
          TorusBasis.mdiff (fun k (_ : Unit) => BBq (q + 1) T a k x) k () := by
      rw [sum_mdiff_BBq hd T a c x, hS]
      dsimp only
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h := Complex.re_add_im (t m)
      change _ = t m * _
      conv_rhs => rw [← h]
      ring
    rw [eS, hmain]
    simp only [blok_eq_mdiff]
    rw [TorusMaximal.abel_sum c, TorusMaximal.abel_sum c, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e]
    ring
  have hmm : Measurable main := by
    rw [hmain]
    exact Finset.measurable_fun_sum _ fun k _ =>
      ((measurable_AAq _ T a k).sub (measurable_BBq _ T a k)).const_mul _
  have hSm : ∀ u, Measurable (S u) := by
    intro u
    rw [hS]
    exact Finset.measurable_fun_sum _ fun m _ =>
      (measurable_mulp_model _ _ T a).const_mul _
  have hMle : TorusMaximal.nrm p.toReal (μd (q + 1)) (fun x => ‖main x‖ₑ) ≤ Λ * N := by
    rw [hmain, hN]
    exact hsign (q + 1) hd T a s hs
  have hSle : ∀ u : ℕ → ℝ, (∀ m, |u m| ≤ 1) →
      TorusMaximal.nrm p.toReal (μd (q + 1)) (fun x => ‖S u x‖ₑ) ≤ C₁ * N := by
    intro u hu
    rw [hS, hN]
    exact hD (uklad_model _) (skale_phi _) T a u hu
  have h2 : ‖(2 : ℂ)‖ₑ = 2 := by
    rw [← ofReal_norm]
    norm_num
  have hI : ‖Complex.I‖ₑ = 1 := by
    rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
  have hre := hSle (fun m => (t m).re) fun m => (Complex.abs_re_le_norm _).trans (ht m)
  have him := hSle (fun m => (t m).im) fun m => (Complex.abs_im_le_norm _).trans (ht m)
  calc TorusMaximal.nrm p.toReal (μd (q + 1))
        (fun x => ‖∑ k ∈ Finset.range (q + 1), c k * blok (q + 1) k T a x‖ₑ)
      ≤ TorusMaximal.nrm p.toReal (μd (q + 1)) (fun x => 2 * ‖main x‖ₑ +
          (‖S (fun m => (t m).re) x‖ₑ + ‖S (fun m => (t m).im) x‖ₑ)) :=
        TorusMaximal.nrm_mono hP0.le (.of_forall fun x => by
          rw [hid]
          refine (eNorm_add_le _ _).trans ?_
          rw [eNorm_mul, h2]
          refine add_le_add le_rfl ((eNorm_add_le _ _).trans ?_)
          rw [eNorm_mul, hI, one_mul])
    _ ≤ TorusMaximal.nrm p.toReal (μd (q + 1)) (fun x => 2 * ‖main x‖ₑ) +
          TorusMaximal.nrm p.toReal (μd (q + 1))
            (fun x => ‖S (fun m => (t m).re) x‖ₑ + ‖S (fun m => (t m).im) x‖ₑ) :=
        TorusMaximal.nrm_add_le hP1 (hmm.eNorm.const_mul 2).aemeasurable
          ((hSm _).eNorm.add (hSm _).eNorm).aemeasurable
    _ ≤ 2 * (Λ * N) + (C₁ * N + C₁ * N) := by
        rw [TorusMaximal.nrm_const_mul hP0 _ hmm.eNorm.aemeasurable]
        exact add_le_add (mul_le_mul' le_rfl hMle)
          ((TorusMaximal.nrm_add_le hP1 (hSm _).eNorm.aemeasurable (hSm _).eNorm.aemeasurable).trans
            (add_le_add hre him))
    _ = _ := by ring

/-- Type check: `konce` and `bloki_unimod` are exactly the hypotheses of `rdzen`. -/
theorem rdzen_konce (hLex : LexModel) {p : ℝ≥0∞} {r : ℝ} (h : Admissible p r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ),
      (∀ y ∈ T, emb d y ∈ F d) →
      TorusMaximal.nrm p.toReal (μd d) (fun x => TorusVariation.rVar r fun N : ℕ =>
          pol (χd d) T a {y | rkU (emb d y) < N} x) ≤
        C * TorusMaximal.nrm p.toReal (μd d) fun x => ‖pol (χd d) T a Set.univ x‖ₑ :=
  rdzen hLex h (konce h.1 h.2.1 (max_lt_iff.1 h.2.2).1) (bloki_unimod h.1 h.2.1)

end CompactVariation

#print axioms CompactVariation.cylinders_model
#print axioms CompactVariation.konce
#print axioms CompactVariation.bloki_unimod
#print axioms CompactVariation.rdzen_konce
