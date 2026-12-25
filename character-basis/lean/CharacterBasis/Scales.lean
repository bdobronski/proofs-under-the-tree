import CharacterBasis.MainEstimate

/-!
# Separation of scales

Lemma 4.1 of the paper: `Construction.square_function_D_le` and `Construction.norm_sum_D_le`. The
classical inequalities enter through their constants.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-! ## Lemma 4.1 (`lem:scales`): square functions of the scales

The hypotheses are `BurkholderBound` and `KhintchineBound` (for `p` in the first inequality, for
`p'` in the second). `RieszBound` is not needed. The parts on the Fejér kernel, the
martingale and duality need neither hypothesis.

The proof is the proof from the paper written in independent variables. In the paper
`𝒢_j = σ(Z_j, ξ_{L-j}, …, ξ_1)`, where `Z_j = Z_{j-1} + ξ_{L-j+1}`. For `W = Z_L` we have
`Z_j = W - ξ_1 - … - ξ_{L-j}`, so `𝒢_j = σ(W, ξ_1, …, ξ_{L-j})`, and `W, ξ_1, …, ξ_L` are
independent. Hence the probability space is a product, and the filtration is: "the first
coordinates". -/

section ScalesSquare

/-! ### The Fejér kernel -/

/-- The Fejér kernel of order `R` on `𝕋`: `K_R(s) = (1/R) |∑_{0 ≤ k < R} e^{2πiks}|²`. -/
def fejer (R : ℕ) (s : UnitAddCircle) : ℝ :=
  ‖∑ k ∈ Finset.range R, AddCircle.fourier (k : ℤ) s‖ ^ 2 / R

/-- The product of Fejér kernels on `𝕋^n`: `∏_i K_R(θ_i)`. -/
def fejerN (n R : ℕ) (θ : Fin n → UnitAddCircle) : ℝ := ∏ i, fejer R (θ i)

private lemma continuous_fejer (R : ℕ) : Continuous (fejer R) := by
  unfold fejer
  fun_prop

theorem continuous_fejerN (n R : ℕ) : Continuous (fejerN n R) :=
  continuous_finsetProd _ fun i _ => (continuous_fejer R).comp (continuous_apply i)

private lemma fejer_nonneg (R : ℕ) (s : UnitAddCircle) : 0 ≤ fejer R s := by
  unfold fejer
  positivity

/-- The kernel is nonnegative. -/
theorem fejerN_nonneg (n R : ℕ) (θ : Fin n → UnitAddCircle) : 0 ≤ fejerN n R θ :=
  Finset.prod_nonneg fun i _ => fejer_nonneg R (θ i)

private lemma fourier_neg_apply (k : ℤ) (s : UnitAddCircle) :
    AddCircle.fourier k (-s) = conj (AddCircle.fourier k s) := by
  rw [← AddCircle.fourier_neg, AddCircle.fourier_apply, AddCircle.fourier_apply, smul_neg, neg_smul]

/-- The kernel is symmetric. -/
theorem fejerN_neg (n R : ℕ) (θ : Fin n → UnitAddCircle) : fejerN n R (-θ) = fejerN n R θ := by
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [fejer, Pi.neg_apply, fourier_neg_apply, ← map_sum, RCLike.norm_conj]

/-- The number of pairs `(k, k')`, `0 ≤ k, k' < R`, with `k - k' = y` is `(R - |y|)_+`. -/
private lemma count_pairs (R : ℕ) (y : ℤ) :
    ∑ k ∈ Finset.range R, ∑ k' ∈ Finset.range R, (if (k : ℤ) = k' + y then (1 : ℝ) else 0) =
      max ((R : ℝ) - |(y : ℝ)|) 0 := by
  have h1 : ∀ k ∈ Finset.range R, ∑ k' ∈ Finset.range R,
      (if (k : ℤ) = k' + y then (1 : ℝ) else 0) =
        if 0 ≤ (k : ℤ) - y ∧ (k : ℤ) - y < R then 1 else 0 := by
    intro k _
    by_cases h : 0 ≤ (k : ℤ) - y ∧ (k : ℤ) - y < R
    · rw [ite_eq_left h, Finset.sum_eq_single ((k : ℤ) - y).toNat]
      · rw [ite_eq_left (by omega)]
      · intro k' _ hk'
        rw [ite_eq_right (by omega)]
      · intro h'
        rw [Finset.mem_range] at h'
        omega
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun k' hk' => ?_
      rw [Finset.mem_range] at hk'
      rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (Finset.range R).filter (fun k : ℕ => 0 ≤ (k : ℤ) - y ∧ (k : ℤ) - y < R) =
      Finset.Ico (max 0 y).toNat (min (R : ℤ) (R + y)).toNat := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h2, Nat.card_Ico]
  have h3 : (((min (R : ℤ) (R + y)).toNat - (max 0 y).toNat : ℕ) : ℤ) = max ((R : ℤ) - |y|) 0 := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  exact_mod_cast h3

/-- The Fourier coefficients of the Fejér kernel: `(1 - |y|/R)_+`. -/
private lemma integral_fejer_mul_conj {R : ℕ} (hR : 1 ≤ R) (y : ℤ) :
    ∫ s, (fejer R s : ℂ) * conj (AddCircle.fourier y s) ∂AddCircle.haarAddCircle =
      ((max (1 - |(y : ℝ)| / (R : ℝ)) 0 : ℝ) : ℂ) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have e : ∀ s : UnitAddCircle, (fejer R s : ℂ) * conj (AddCircle.fourier y s) =
      ∑ k ∈ Finset.range R, ∑ k' ∈ Finset.range R, ((R : ℂ)⁻¹ *
        (AddCircle.fourier (k : ℤ) s * conj (AddCircle.fourier ((k' : ℤ) + y) s))) := by
    intro s
    have h1 : (fejer R s : ℂ) = (R : ℂ)⁻¹ * ((∑ k ∈ Finset.range R, AddCircle.fourier (k : ℤ) s) *
        ∑ k' ∈ Finset.range R, conj (AddCircle.fourier (k' : ℤ) s)) := by
      rw [← map_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq, fejer]
      push_cast
      ring
    rw [h1, Finset.sum_mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [AddCircle.fourier_add, map_mul]
    ring
  have hc : ∀ k k' : ℕ, Integrable (fun s : UnitAddCircle => (R : ℂ)⁻¹ *
      (AddCircle.fourier (k : ℤ) s * conj (AddCircle.fourier ((k' : ℤ) + y) s)))
      AddCircle.haarAddCircle := fun k k' =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  simp only [e]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hc k k']
  simp only [integral_finsetSum _ fun k' _ => hc _ k', integral_const_mul,
    integral_fourier_mul_conj]
  have h2 := count_pairs R y
  have h3 : max (1 - |(y : ℝ)| / (R : ℝ)) 0 = (R : ℝ)⁻¹ * max ((R : ℝ) - |(y : ℝ)|) 0 := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hR0.le), mul_zero, mul_sub, inv_mul_cancel₀ hR0.ne',
      inv_mul_eq_div]
  rw [h3, ← h2]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  split_ifs <;> simp

/-- **The symbol of convolution with the product of Fejér kernels**:
`∫ ∏_i K_R(θ_i) \overline{χ_y(θ)} dθ = ∏_i (1 - |y_i|/R)_+`. -/
theorem integral_fejerN_mul_conj {n R : ℕ} (hR : 1 ≤ R) (y : Fin n → ℤ) :
    ∫ θ, (fejerN n R θ : ℂ) * conj (charN y θ) ∂haarN n =
      ((∏ i, max (1 - |(y i : ℝ)| / (R : ℝ)) 0 : ℝ) : ℂ) := by
  have e : ∀ θ : Fin n → UnitAddCircle, (fejerN n R θ : ℂ) * conj (charN y θ) =
      ∏ i, ((fejer R (θ i) : ℂ) * conj (AddCircle.fourier (y i) (θ i))) := by
    intro θ
    simp only [fejerN, charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, map_prod,
      Complex.ofReal_prod, Finset.prod_mul_distrib]
  simp only [e, haarN]
  rw [integral_fintype_prod_eq_prod
    (fun i (s : UnitAddCircle) => (fejer R s : ℂ) * conj (AddCircle.fourier (y i) s))]
  simp only [integral_fejer_mul_conj hR, Complex.ofReal_prod]

private lemma charN_zero {n : ℕ} : charN (0 : Fin n → ℤ) = 1 := UnitAddTorus.mFourier_zero

/-- The kernel has integral `1`. Together with `fejerN_nonneg` and `fejerN_neg`: it is a symmetric
probability density ("The kernel is a symmetric probability density"). -/
theorem integral_fejerN {n R : ℕ} (hR : 1 ≤ R) : ∫ θ, fejerN n R θ ∂haarN n = 1 := by
  have h := integral_fejerN_mul_conj (n := n) hR 0
  simp only [charN_zero, one_apply, map_one, mul_one, Pi.zero_apply, Int.cast_zero,
    abs_zero, zero_div, sub_zero, max_eq_left zero_le_one, Finset.prod_const_one,
    Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

private lemma isTrigPoly_iff {n : ℕ} (f : C(Fin n → UnitAddCircle, ℂ)) :
    IsTrigPoly f ↔ f ∈ Submodule.span ℂ (Set.range (charN (n := n))) := by
  constructor
  · rintro ⟨S, a, rfl⟩
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  · intro h
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    exact ⟨c.support, c, rfl⟩

private def fejerC (n R : ℕ) : C(Fin n → UnitAddCircle, ℂ) :=
  ⟨fun θ => (fejerN n R θ : ℂ), Complex.continuous_ofReal.comp (continuous_fejerN n R)⟩

private lemma charN_sub_apply {n : ℕ} (y z : Fin n → ℤ) (θ : Fin n → UnitAddCircle) :
    charN (y - z) θ = charN y θ * conj (charN z θ) := by
  have h : charN (-z) θ = conj (charN z θ) := UnitAddTorus.mFourier_neg
  rw [sub_eq_add_neg, charN_add, mul_apply, h]

private lemma isTrigPoly_fejerC (n R : ℕ) : IsTrigPoly (fejerC n R) := by
  classical
  let P : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => Finset.range R
  have e : fejerC n R = ∑ k ∈ P, ∑ k' ∈ P, ((R : ℂ)⁻¹ ^ n) •
      charN ((fun i => (k i : ℤ)) - fun i => (k' i : ℤ)) := by
    ext θ
    have h1 : ∏ i, ∑ k ∈ Finset.range R, AddCircle.fourier (k : ℤ) (θ i) =
        ∑ k ∈ P, charN (fun i => (k i : ℤ)) θ := by
      rw [Finset.prod_univ_sum]
      rfl
    have h2 : (fejerN n R θ : ℂ) = (R : ℂ)⁻¹ ^ n *
        ((∑ k ∈ P, charN (fun i => (k i : ℤ)) θ) *
          conj (∑ k ∈ P, charN (fun i => (k i : ℤ)) θ)) := by
      rw [← h1, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_prod, ← Finset.prod_pow, fejerN]
      simp only [fejer, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    change (fejerN n R θ : ℂ) = _
    rw [h2, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    simp only [Finset.mul_sum, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, charN_sub_apply]
  rw [e, isTrigPoly_iff]
  exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun k' _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private lemma phi_eq_zero {n N : ℕ} (D : Construction n N) (hn : 1 ≤ n) (hN : 1 ≤ N) {l : ℕ}
    (h1 : 1 ≤ l) (hL : l ≤ D.L) : ∀ y ∉ Construction.ball n (D.R l), D.phi l y = 0 := by
  intro y hy
  have hR : D.R l < absMax y := not_le.mp fun h => hy (Construction.mem_ball_of_le h)
  have hR0 : (0 : ℝ) < D.R l := by exact_mod_cast Construction.R_pos D hn hN h1 hL
  have : ∃ i, (D.R l : ℝ) ≤ |(y i : ℝ)| := by
    by_contra h
    push Not at h
    have h2 : absMax y ≤ D.R l := Finset.sup_le fun i _ => by
      have h3 := h i
      have h4 : |y i| < (D.R l : ℤ) := by exact_mod_cast h3
      rw [Int.abs_eq_natAbs] at h4
      omega
    omega
  obtain ⟨i, hi⟩ := this
  refine Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right ?_)
  linarith [(one_le_div hR0).mpr hi]

/-- **`Φ_l` is convolution with the product of Fejér kernels** of order `R_l` (the paper: "Let `Φ_l`
be convolution on `𝕋^n` with the product of Fejér kernels with symbol `∏_i (1 - |x_i|/R_l)_+`"):
`(Φ_l f)(θ) = ∫ ∏_i K_{R_l}(η_i) f(θ - η) dη` for every integrable function `f`. -/
theorem Construction.mult_phi_eq_conv {n N : ℕ} (D : Construction n N) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {l : ℕ} (h1 : 1 ≤ l) (hL : l ≤ D.L) {f : (Fin n → UnitAddCircle) → ℂ}
    (hf : Integrable f (haarN n)) (θ : Fin n → UnitAddCircle) :
    mult (D.phi l) f θ = ∫ η, (fejerN n (D.R l) η : ℂ) * f (θ - η) ∂haarN n := by
  have hR : 1 ≤ D.R l := Construction.R_pos D hn hN h1 hL
  have hz := phi_eq_zero D hn hN h1 hL
  have hK : ∀ y, fhat (fejerC n (D.R l)) y = (D.phi l y : ℂ) := fun y =>
    integral_fejerN_mul_conj hR y
  have hKs := IsTrigPoly.eq_sum (isTrigPoly_fejerC n (D.R l))
    (S := Construction.ball n (D.R l))
    fun y hy => by rw [hK, hz y hy, Complex.ofReal_zero]
  have hreg : (AddCircle.haarAddCircle : Measure UnitAddCircle).Regular := by
    unfold AddCircle.haarAddCircle
    infer_instance
  have hneg : (AddCircle.haarAddCircle : Measure UnitAddCircle).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  have hinv : (haarN n).IsNegInvariant := by unfold haarN; infer_instance
  have hinv2 : (haarN n).IsAddLeftInvariant := by unfold haarN; infer_instance
  have e1 : ∫ η, (fejerN n (D.R l) η : ℂ) * f (θ - η) ∂haarN n =
      ∫ x, (fejerN n (D.R l) (θ - x) : ℂ) * f x ∂haarN n := by
    rw [← integral_sub_left_eq_self (fun η => (fejerN n (D.R l) η : ℂ) * f (θ - η)) (haarN n) θ]
    simp only [sub_sub_cancel]
  have e2 : ∀ x, (fejerN n (D.R l) (θ - x) : ℂ) * f x =
      ∑ y ∈ Construction.ball n (D.R l),
        ((D.phi l y : ℂ) * charN y θ) * (f x * conj (charN y x)) := by
    intro x
    have h2 : (fejerN n (D.R l) (θ - x) : ℂ) = fejerC n (D.R l) (θ - x) := rfl
    have h3 : ∀ y : Fin n → ℤ, charN y (θ - x) = charN y θ * conj (charN y x) := by
      intro y
      simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, map_prod,
        ← Finset.prod_mul_distrib, Pi.sub_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← fourier_neg_apply, sub_eq_add_neg]
      simp only [AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
    rw [h2, hKs]
    simp only [hK, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, h3, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hi : ∀ y : Fin n → ℤ, Integrable (fun x => f x * conj (charN y x)) (haarN n) := fun y =>
    hf.mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun x => by rw [RCLike.norm_conj, norm_charN_apply])
  rw [e1]
  simp only [e2]
  rw [integral_finsetSum _ fun y _ => (hi y).const_mul _, mult_eq_sum hz]
  simp only [integral_const_mul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-! ### The martingale in independent variables

`Ω = (𝕋^n)^{L+1}` with the product measure `μ_0 ⊗ … ⊗ μ_L`; the coordinate `ω_0` is `W = Z_L`, and
`ω_l` is `ξ_l`, `1 ≤ l ≤ L`. -/

section Walk

variable {n L : ℕ}

/-- `Z_0 = W - ξ_1 - … - ξ_L`. -/
private def walkZ (ω : Fin (L + 1) → Fin n → UnitAddCircle) : Fin n → UnitAddCircle :=
  ω 0 - ∑ i : Fin L, ω i.succ

private lemma continuous_walkZ : Continuous (walkZ (n := n) (L := L)) := by
  unfold walkZ
  fun_prop

private def idxLE (L j : ℕ) : Finset (Fin (L + 1)) := Finset.univ.filter fun i => (i : ℕ) ≤ j

private def preMap (n L j : ℕ) (ω : Fin (L + 1) → Fin n → UnitAddCircle) :
    idxLE L j → Fin n → UnitAddCircle := fun i => ω i

private lemma measurable_preMap (n L j : ℕ) : Measurable (preMap n L j) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : Fin (L + 1))

/-- The "first coordinates" filtration: `ℱ_j = σ(W, ξ_1, …, ξ_j)`; in the paper `𝒢_{L-j}`. -/
private def preFiltration (n L : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin (L + 1) → Fin n → UnitAddCircle)) where
  seq j := MeasurableSpace.comap (preMap n L j) inferInstance
  mono' := by
    rintro i j hij _ ⟨B, hB, rfl⟩
    have hsub : ∀ k ∈ idxLE L i, k ∈ idxLE L j := fun k hk => by
      simp only [idxLE, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
    have hr : Measurable fun (u : idxLE L j → Fin n → UnitAddCircle) (k : idxLE L i) =>
        u ⟨k, hsub k k.property⟩ := Measurable.of_eval fun k => measurable_pi_apply _
    exact ⟨_, hr hB, rfl⟩
  le' j := (measurable_preMap n L j).comap_le

variable (μ : Fin (L + 1) → Measure (Fin n → UnitAddCircle)) [∀ i, IsProbabilityMeasure (μ i)]

private lemma integrable_pi_of_continuous {E : Type*} [NormedAddCommGroup E]
    {u : (Fin (L + 1) → Fin n → UnitAddCircle) → E} (hu : Continuous u) :
    Integrable u (Measure.pi μ) :=
  hu.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The conditional expectation of a product of functions of separate variables: the later variables
are integrated out. -/
private lemma condExp_prod (F : Fin (L + 1) → C(Fin n → UnitAddCircle, ℂ)) (j : ℕ) :
    (Measure.pi μ)[fun ω => ∏ i, F i (ω i) | preFiltration n L j] =ᵐ[Measure.pi μ]
      fun ω => ∏ i : Fin (L + 1), if (i : ℕ) ≤ j then F i (ω i) else ∫ θ, F i θ ∂μ i := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = idxLE L j := ⟨_, rfl⟩
  have hmem : ∀ i : Fin (L + 1), i ∈ S ↔ (i : ℕ) ≤ j := fun i => by
    rw [hS]
    simp only [idxLE, Finset.mem_filter, Finset.mem_univ, true_and]
  let a : (Fin (L + 1) → Fin n → UnitAddCircle) → ℂ := fun ω => ∏ i ∈ S, F i (ω i)
  let b : (Fin (L + 1) → Fin n → UnitAddCircle) → ℂ := fun ω => ∏ i ∈ Sᶜ, F i (ω i)
  have hab : (fun ω => ∏ i, F i (ω i)) = fun ω => ContinuousLinearMap.mul ℝ ℂ (a ω) (b ω) := by
    funext ω
    exact (Finset.prod_mul_prod_compl S fun i => F i (ω i)).symm
  have hac : Continuous a := by fun_prop
  have hbc : Continuous b := by fun_prop
  have ham : StronglyMeasurable[preFiltration n L j] a := by
    have hc : Continuous fun u : idxLE L j → Fin n → UnitAddCircle =>
        ∏ i : idxLE L j, F i (u i) := by fun_prop
    have e : a = (fun u : idxLE L j → Fin n → UnitAddCircle => ∏ i : idxLE L j, F i (u i)) ∘
        preMap n L j := by
      funext ω
      simp only [a, hS, Function.comp, preMap]
      exact (Finset.prod_coe_sort (idxLE L j) fun i => F i (ω i)).symm
    rw [e]
    exact hc.stronglyMeasurable.comp_measurable (comap_measurable _)
  let r : (Fin (L + 1) → Fin n → UnitAddCircle) → (Sᶜ : Finset (Fin (L + 1))) →
      Fin n → UnitAddCircle := fun ω i => ω i
  have hbm : StronglyMeasurable[MeasurableSpace.comap r inferInstance] b := by
    have hc : Continuous fun u : (Sᶜ : Finset (Fin (L + 1))) → Fin n → UnitAddCircle =>
        ∏ i : (Sᶜ : Finset (Fin (L + 1))), F i (u i) := by fun_prop
    have e : b = (fun u : (Sᶜ : Finset (Fin (L + 1))) → Fin n → UnitAddCircle =>
        ∏ i : (Sᶜ : Finset (Fin (L + 1))), F i (u i)) ∘ r := by
      funext ω
      simp only [b, Function.comp, r]
      exact (Finset.prod_coe_sort Sᶜ fun i => F i (ω i)).symm
    rw [e]
    exact hc.stronglyMeasurable.comp_measurable (comap_measurable _)
  have hind : ProbabilityTheory.Indep (MeasurableSpace.comap r inferInstance)
      (preFiltration n L j) (Measure.pi μ) := by
    have h1 : ProbabilityTheory.iIndepFun
        (fun (i : Fin (L + 1)) (ω : Fin (L + 1) → Fin n → UnitAddCircle) => ω i) (Measure.pi μ) :=
      ProbabilityTheory.iIndepFun_pi (X := fun _ θ => θ) fun i => aemeasurable_id
    have h2 := h1.indepFun_finset Sᶜ (idxLE L j) (by rw [← hS]; exact disjoint_compl_left)
      fun i => measurable_pi_apply i
    exact (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mp h2
  have hrm : Measurable r := Measurable.of_eval fun i => measurable_pi_apply (i : Fin (L + 1))
  have hb1 := condExp_indep_eq (μ := Measure.pi μ) hrm.comap_le ((preFiltration n L).le j) hbm hind
  have hbint : ∫ ω, b ω ∂Measure.pi μ =
      ∏ i : Fin (L + 1), if (i : ℕ) ≤ j then (1 : ℂ) else ∫ θ, F i θ ∂μ i := by
    have e : ∀ ω, b ω = ∏ i : Fin (L + 1),
        (if (i : ℕ) ≤ j then (1 : C(Fin n → UnitAddCircle, ℂ)) else F i)
        (ω i) := by
      intro ω
      rw [← Finset.prod_mul_prod_compl S]
      rw [Finset.prod_eq_one fun i hi => ?_, one_mul]
      · exact Finset.prod_congr rfl fun i hi => by
          rw [ite_eq_right fun h => Finset.mem_compl.mp hi ((hmem i).mpr h)]
      · rw [ite_eq_left ((hmem i).mp hi)]
        rfl
    simp only [e]
    rw [integral_fintype_prod_eq_prod fun (i : Fin (L + 1)) (θ : Fin n → UnitAddCircle) =>
      (if (i : ℕ) ≤ j then (1 : C(Fin n → UnitAddCircle, ℂ)) else F i) θ]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · simp
    · rfl
  rw [hab]
  have h3 := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) ham
    (integrable_pi_of_continuous μ (hac.mul hbc)) (integrable_pi_of_continuous μ hbc)
  filter_upwards [h3, hb1] with ω h4 h5
  rw [h4, h5, hbint]
  simp only [ContinuousLinearMap.mul_apply', a]
  rw [← Finset.prod_mul_prod_compl S
      fun i : Fin (L + 1) => if (i : ℕ) ≤ j then F i (ω i) else ∫ θ, F i θ ∂μ i,
    ← Finset.prod_mul_prod_compl S
      fun i : Fin (L + 1) => if (i : ℕ) ≤ j then (1 : ℂ) else ∫ θ, F i θ ∂μ i,
    Finset.prod_eq_one (s := S) fun i hi => ite_eq_left ((hmem i).mp hi), one_mul]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => (ite_eq_left ((hmem i).mp hi)).symm
  · refine Finset.prod_congr rfl fun i hi => ?_
    have h : ¬ (i : ℕ) ≤ j := fun h => Finset.mem_compl.mp hi ((hmem i).mpr h)
    rw [ite_eq_right h, ite_eq_right h]

/-- Shift: `W := z + ξ_1 + … + ξ_L`, that is `Z_0 = z`; this is the notation
`J^* = E[· | Z_0 = z]`. -/
private def shift (z : Fin n → UnitAddCircle) (ω : Fin (L + 1) → Fin n → UnitAddCircle) :
    Fin (L + 1) → Fin n → UnitAddCircle := Fin.cons (z + ∑ i : Fin L, ω i.succ) fun i => ω i.succ

private lemma continuous_shift :
    Continuous fun q : (Fin n → UnitAddCircle) × (Fin (L + 1) → Fin n → UnitAddCircle) =>
      shift q.1 q.2 := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [shift, Fin.cons_zero]
    fun_prop
  · simp only [shift, Fin.cons_succ]
    fun_prop

private lemma walkZ_shift (z : Fin n → UnitAddCircle) (ω : Fin (L + 1) → Fin n → UnitAddCircle) :
    walkZ (shift z ω) = z := by
  simp only [walkZ, shift, Fin.cons_zero, Fin.cons_succ, add_sub_cancel_right]

/-- `Z_0` is uniformly distributed and `J^*` preserves the integral:
`∫ (∫ Φ(shift z ω) dμ(ω)) dz = ∫ Φ dμ`. -/
private lemma lintegral_shift (h0 : μ 0 = haarN n)
    {Φ : (Fin (L + 1) → Fin n → UnitAddCircle) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ z, ∫⁻ ω, Φ (shift z ω) ∂Measure.pi μ ∂haarN n = ∫⁻ ω, Φ ω ∂Measure.pi μ := by
  have hinv : (haarN n).IsAddRightInvariant := by unfold haarN; infer_instance
  obtain ⟨ν, hν⟩ : ∃ ν, ν = Measure.pi fun i : Fin L => μ ((0 : Fin (L + 1)).succAbove i) :=
    ⟨_, rfl⟩
  have hνp : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have mp := measurePreserving_piFinSuccAbove μ 0
  rw [h0, ← hν] at mp
  let Ψ : (Fin n → UnitAddCircle) × (Fin L → Fin n → UnitAddCircle) → ℝ≥0∞ :=
    fun q => Φ (Fin.cons q.1 q.2)
  have hcons : Measurable fun q : (Fin n → UnitAddCircle) × (Fin L → Fin n → UnitAddCircle) =>
      (Fin.cons q.1 q.2 : Fin (L + 1) → Fin n → UnitAddCircle) := by
    refine Measurable.of_eval fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact measurable_fst
    · simp only [Fin.cons_succ]
      exact (measurable_pi_apply i).comp measurable_snd
  have hΨ : Measurable Ψ := hΦ.comp hcons
  have hsum : Measurable fun q : (Fin n → UnitAddCircle) × (Fin L → Fin n → UnitAddCircle) =>
      (q.1 + ∑ i, q.2 i, q.2) :=
    (measurable_fst.add (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp measurable_snd)).prodMk measurable_snd
  have hR : ∫⁻ ω, Φ ω ∂Measure.pi μ = ∫⁻ ξ, ∫⁻ z, Ψ (z, ξ) ∂haarN n ∂ν := by
    rw [← lintegral_prod_symm _ hΨ.aemeasurable, ← mp.lintegral_comp hΨ]
    refine lintegral_congr fun ω => ?_
    refine congrArg Φ ?_
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rfl
  have hLz : ∀ z, ∫⁻ ω, Φ (shift z ω) ∂Measure.pi μ = ∫⁻ ξ, Ψ (z + ∑ i, ξ i, ξ) ∂ν := by
    intro z
    have hm : Measurable fun q : (Fin n → UnitAddCircle) × (Fin L → Fin n → UnitAddCircle) =>
        Ψ (z + ∑ i, q.2 i, q.2) :=
      (hΨ.comp hsum).comp (measurable_const.prodMk measurable_snd)
    have h1 : ∫⁻ ω, Φ (shift z ω) ∂Measure.pi μ =
        ∫⁻ q, Ψ (z + ∑ i, q.2 i, q.2) ∂((haarN n).prod ν) := by
      rw [← mp.lintegral_comp hm]
      rfl
    rw [h1, lintegral_prod _ hm.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  simp only [hLz]
  have hsw := lintegral_lintegral_swap (μ := haarN n) (ν := ν)
    (f := fun z ξ => Ψ (z + ∑ i, ξ i, ξ)) (hΨ.comp hsum).aemeasurable
  rw [hR, hsw]
  refine lintegral_congr fun ξ => ?_
  exact lintegral_add_right_eq_self (fun z => Ψ (z, ξ)) (∑ i, ξ i)

/-- Contractivity of `J^*` in `L^p(ℓ²)`: for `V_j(z) = ∫ q_j(shift z ω) dμ(ω)`
`‖(∑_j |V_j|²)^{1/2}‖_p ≤ ‖(∑_j |q_j|²)^{1/2}‖_p` (Jensen's inequality and `lintegral_shift`). -/
private lemma eLpNorm_avg_le (h0 : μ 0 = haarN n) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (S : Finset ℕ) {q : ℕ → (Fin (L + 1) → Fin n → UnitAddCircle) → ℂ}
    (hq : ∀ j, Continuous (q j)) {V : ℕ → (Fin n → UnitAddCircle) → ℂ} (hVc : ∀ j, Continuous (V j))
    (hV : ∀ j ∈ S, ∀ z, V j z = ∫ ω, q j (shift z ω) ∂Measure.pi μ) :
    eLpNorm (fun z => √(∑ j ∈ S, ‖V j z‖ ^ 2)) p (haarN n) ≤
      eLpNorm (fun ω => √(∑ j ∈ S, ‖q j ω‖ ^ 2)) p (Measure.pi μ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hP1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp hp1
  let Q : (Fin (L + 1) → Fin n → UnitAddCircle) → EuclideanSpace ℂ S := fun ω =>
    WithLp.toLp 2 fun j => q j ω
  have hQc : Continuous Q := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => hq j)
  have hnorm : ∀ ω, ‖Q ω‖ = √(∑ j ∈ S, ‖q j ω‖ ^ 2) := by
    intro ω
    rw [EuclideanSpace.norm_eq]
    exact congrArg _ (Finset.sum_coe_sort S fun j => ‖q j ω‖ ^ 2)
  have hsc : ∀ z, Continuous fun ω : Fin (L + 1) → Fin n → UnitAddCircle => shift z ω := fun z =>
    continuous_shift.comp (continuous_const.prodMk continuous_id)
  have hpt : ∀ z, ‖√(∑ j ∈ S, ‖V j z‖ ^ 2)‖ₑ ^ p.toReal ≤
      ∫⁻ ω, ‖Q (shift z ω)‖ₑ ^ p.toReal ∂Measure.pi μ := by
    intro z
    have hint : Integrable (fun ω => Q (shift z ω)) (Measure.pi μ) :=
      integrable_pi_of_continuous μ (hQc.comp (hsc z))
    have hI : √(∑ j ∈ S, ‖V j z‖ ^ 2) = ‖∫ ω, Q (shift z ω) ∂Measure.pi μ‖ := by
      rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort S fun j => ‖V j z‖ ^ 2]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      have h1 := (EuclideanSpace.proj (𝕜 := ℂ) j).integral_comp_comm hint
      have h2 : (∫ ω, Q (shift z ω) ∂Measure.pi μ) j =
          ∫ ω, q j (shift z ω) ∂Measure.pi μ := h1.symm
      rw [h2, hV j j.property z]
    rw [hI, eNorm_norm]
    have h3 : eLpNorm' (fun ω => Q (shift z ω)) 1 (Measure.pi μ) ≤
        eLpNorm' (fun ω => Q (shift z ω)) p.toReal (Measure.pi μ) :=
      eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hP1 _ hint.aestronglyMeasurable
    rw [eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at h3
    simp only [ENNReal.rpow_one, one_div, inv_one] at h3
    have h4 := (eNorm_integral_le_lintegral_eNorm fun ω => Q (shift z ω)).trans h3
    have h5 := ENNReal.rpow_le_rpow h4 hP.le
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hP.ne', ENNReal.rpow_one] at h5
  have hVm : AEStronglyMeasurable (fun z => √(∑ j ∈ S, ‖V j z‖ ^ 2)) (haarN n) :=
    Continuous.aestronglyMeasurable (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun j _ => (hVc j).norm.pow 2))
  have hqm : AEStronglyMeasurable (fun ω => √(∑ j ∈ S, ‖q j ω‖ ^ 2)) (Measure.pi μ) :=
    Continuous.aestronglyMeasurable (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun j _ => (hq j).norm.pow 2))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hVm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hqm]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_shift μ h0 (Φ := fun ω => ‖Q ω‖ₑ ^ p.toReal)
    (hQc.measurable.eNorm.pow_const _)]
  exact lintegral_congr fun ω => by rw [← eNorm_norm, hnorm]

variable (a : ℕ → (Fin n → ℤ) → ℝ)

/-- The term of the martingale corresponding to the character `χ_y`: the variables `ω_0, …, ω_j`
remain, and the later ones are replaced by the factors `φ_l(y)`. -/
private def pterm (y : Fin n → ℤ) (j : ℕ) (ω : Fin (L + 1) → Fin n → UnitAddCircle) : ℂ :=
  charN y (ω 0) * ∏ i : Fin L, if (i : ℕ) + 1 ≤ j then charN (-y) (ω i.succ) else (a (i + 1) y : ℂ)

/-- The martingale `N_j = E[f(Z_0) | ℱ_j]` for `f = ∑_{y ∈ S} b_y χ_y`. -/
private def nproc (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) (j : ℕ)
    (ω : Fin (L + 1) → Fin n → UnitAddCircle) : ℂ := ∑ y ∈ S, b y * pterm a y j ω

private lemma continuous_pterm (y : Fin n → ℤ) (j : ℕ) : Continuous (pterm (L := L) a y j) := by
  unfold pterm
  refine Continuous.mul (by fun_prop) (continuous_finsetProd _ fun i _ => ?_)
  split_ifs
  · fun_prop
  · exact continuous_const

private lemma continuous_nproc (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) (j : ℕ) :
    Continuous (nproc (L := L) a S b j) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_pterm a y j)

private lemma charN_add_apply (y : Fin n → ℤ) (θ η : Fin n → UnitAddCircle) :
    charN y (θ + η) = charN y θ * charN y η := by
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma charN_sum_apply (y : Fin n → ℤ) (ξ : Fin L → Fin n → UnitAddCircle) :
    charN y (∑ i, ξ i) = ∏ i, charN y (ξ i) := by
  classical
  have h : ∀ s : Finset (Fin L), charN y (∑ i ∈ s, ξ i) = ∏ i ∈ s, charN y (ξ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [charN, UnitAddTorus.mFourier]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, charN_add_apply, ih]
  exact h Finset.univ

private lemma charN_mul_charN_neg (y : Fin n → ℤ) (θ : Fin n → UnitAddCircle) :
    charN y θ * charN (-y) θ = 1 := by
  have h : charN (y + -y) θ = charN y θ * charN (-y) θ := by rw [charN_add]; rfl
  rw [← h, add_neg_cancel, charN_zero]
  rfl

lemma charN_neg_arg (y : Fin n → ℤ) (θ : Fin n → UnitAddCircle) :
    charN y (-θ) = charN (-y) θ := by
  have h1 := charN_add_apply y θ (-θ)
  have h2 := charN_mul_charN_neg y θ
  have h3 : charN y (0 : Fin n → UnitAddCircle) = 1 := by simp [charN, UnitAddTorus.mFourier]
  rw [add_neg_cancel, h3] at h1
  have h4 : charN y θ ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact zero_ne_one h2
  exact mul_left_cancel₀ h4 (h1.symm.trans h2.symm)

/-- The last term of the martingale is `f(Z_0)`. -/
private lemma nproc_last (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ)
    (ω : Fin (L + 1) → Fin n → UnitAddCircle) :
    nproc a S b L ω = (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) (walkZ ω) := by
  simp only [nproc, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [walkZ, sub_eq_add_neg, charN_add_apply, charN_neg_arg, charN_sum_apply, pterm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => ite_eq_left (by omega)

variable {a}

/-- `E[N_L | ℱ_j] = N_j`. -/
private lemma condExp_nproc_last
    (ha : ∀ i : Fin L, ∀ y, ∫ θ, charN y θ ∂μ i.succ = (a (i + 1) y : ℂ))
    (hs : ∀ l y, a l (-y) = a l y) (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) (j : ℕ) :
    (Measure.pi μ)[nproc a S b L | preFiltration n L j] =ᵐ[Measure.pi μ] nproc a S b j := by
  have hterm : ∀ y, (Measure.pi μ)[pterm a y L | preFiltration n L j] =ᵐ[Measure.pi μ]
      pterm a y j := by
    intro y
    let F : Fin (L + 1) → C(Fin n → UnitAddCircle, ℂ) := Fin.cons (charN y) fun _ => charN (-y)
    have h := condExp_prod μ F j
    have e1 : (fun ω => ∏ i, F i (ω i)) = pterm a y L := by
      funext ω
      rw [Fin.prod_univ_succ, pterm]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (by omega)).symm
    have e2 : (fun ω : Fin (L + 1) → Fin n → UnitAddCircle => ∏ i : Fin (L + 1),
        if (i : ℕ) ≤ j then F i (ω i) else ∫ θ, F i θ ∂μ i) = pterm a y j := by
      funext ω
      rw [Fin.prod_univ_succ, pterm]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, F, Fin.cons_succ, ha, hs]
    rwa [e1, e2] at h
  have e : nproc a S b L = ∑ y ∈ S, b y • pterm (L := L) a y L := by
    funext ω
    simp only [nproc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  refine (condExp_finsetSum (fun y _ => (integrable_pi_of_continuous μ
    (continuous_pterm a y L)).smul (b y)) _).trans ?_
  have h2 : ∀ y ∈ S, (Measure.pi μ)[b y • pterm (L := L) a y L | preFiltration n L j]
      =ᵐ[Measure.pi μ] b y • pterm a y j := fun y _ =>
    (condExp_smul (b y) _ _).trans ((hterm y).const_smul (b y))
  filter_upwards [(Finset.eventually_all S).mpr h2] with ω hω
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl hω

private lemma stronglyMeasurable_nproc (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) (j : ℕ) :
    StronglyMeasurable[preFiltration n L j] (nproc a S b j) := by
  have hmem : ∀ i : Fin (L + 1), (i : ℕ) ≤ j →
      Measurable[preFiltration n L j] fun ω : Fin (L + 1) → Fin n → UnitAddCircle => ω i := by
    intro i hi
    have hi' : i ∈ idxLE L j := by
      simp only [idxLE, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi
    exact (measurable_pi_apply (⟨i, hi'⟩ : idxLE L j)).comp (comap_measurable (preMap n L j))
  refine Finset.stronglyMeasurable_fun_sum _ fun y _ => ?_
  refine StronglyMeasurable.const_mul ?_ _
  refine StronglyMeasurable.mul ?_ (Finset.stronglyMeasurable_fun_prod _ fun i _ => ?_)
  · exact (charN y).continuous.stronglyMeasurable.comp_measurable (hmem 0 (by simp))
  · split_ifs with h
    · exact (charN (-y)).continuous.stronglyMeasurable.comp_measurable
        (hmem i.succ (by rw [Fin.val_succ]; exact h))
    · exact stronglyMeasurable_const

/-- `J^* N_j`: the multiplier with symbol `∏_{l > j} φ_l²`. -/
private lemma integral_nproc_shift
    (ha : ∀ i : Fin L, ∀ y, ∫ θ, charN y θ ∂μ i.succ = (a (i + 1) y : ℂ))
    (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) (j : ℕ) (z : Fin n → UnitAddCircle) :
    ∫ ω, nproc a S b j (shift z ω) ∂Measure.pi μ =
      mult (fun y => ∏ i : Fin L, if (i : ℕ) + 1 ≤ j then 1 else a (i + 1) y ^ 2)
        (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) z := by
  have hsc : Continuous fun ω : Fin (L + 1) → Fin n → UnitAddCircle => shift z ω :=
    continuous_shift.comp (continuous_const.prodMk continuous_id)
  have hterm : ∀ y, ∫ ω, pterm a y j (shift z ω) ∂Measure.pi μ =
      charN y z * ((∏ i : Fin L, if (i : ℕ) + 1 ≤ j then 1 else a (i + 1) y ^ 2 : ℝ) : ℂ) := by
    intro y
    let G : Fin (L + 1) → C(Fin n → UnitAddCircle, ℂ) := Fin.cons 1 fun i =>
      if (i : ℕ) + 1 ≤ j then 1 else (a (i + 1) y : ℂ) • charN y
    have e : ∀ ω : Fin (L + 1) → Fin n → UnitAddCircle,
        pterm a y j (shift z ω) = charN y z * ∏ i, G i (ω i) := by
      intro ω
      simp only [pterm, shift, Fin.cons_zero, Fin.cons_succ]
      rw [charN_add_apply, charN_sum_apply, mul_assoc, ← Finset.prod_mul_distrib,
        Fin.prod_univ_succ]
      congr 1
      have h0 : G 0 (ω 0) = 1 := rfl
      rw [h0, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [G, Fin.cons_succ]
      split_ifs
      · rw [charN_mul_charN_neg]
        rfl
      · rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp only [e]
    rw [integral_const_mul, integral_fintype_prod_eq_prod fun i => G i, Fin.prod_univ_succ]
    have h0 : ∫ θ, G 0 θ ∂μ 0 = 1 := by simp [G]
    rw [h0, one_mul, Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [G, Fin.cons_succ]
    split_ifs
    · simp
    · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, ha]
      push_cast
      ring
  have hc : ∀ y, Integrable (fun ω => b y * pterm a y j (shift z ω)) (Measure.pi μ) := fun y =>
    integrable_pi_of_continuous μ (continuous_const.mul ((continuous_pterm a y j).comp hsc))
  simp only [nproc]
  rw [integral_finsetSum _ fun y _ => hc y, mult_sum]
  simp only [integral_const_mul, hterm, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Lemma 2.2 with `M = 1` for the martingale `N_0, …, N_L`. -/
private lemma eLpNorm_mdiff_nproc_le (h0 : μ 0 = haarN n)
    (ha : ∀ i : Fin L, ∀ y, ∫ θ, charN y θ ∂μ i.succ = (a (i + 1) y : ℂ))
    (hs : ∀ l y, a l (-y) = a l y) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {c A : ℝ}
    (hB : BurkholderBound.{0} p c) (hK : KhintchineBound.{0} p A) (S : Finset (Fin n → ℤ))
    (b : (Fin n → ℤ) → ℂ) :
    eLpNorm (fun ω => √(∑ j ∈ Finset.range (L + 1), ‖mdiff (nproc a S b) j ω‖ ^ 2)) p
        (Measure.pi μ) ≤
      ENNReal.ofReal (bBG p c A) *
        eLpNorm (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) p (haarN n) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℂ Unit, ‖v‖ = 1 :=
    ⟨EuclideanSpace.single () 1, by simp⟩
  let ℓ : ℂ →L[ℝ] EuclideanSpace ℂ Unit :=
    (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  let X : ℕ → (Fin (L + 1) → Fin n → UnitAddCircle) → EuclideanSpace ℂ Unit := fun j ω =>
    ℓ (nproc a S b j ω)
  have hℓ : ∀ z : ℂ, ‖ℓ z‖ = ‖z‖ := fun z => by
    change ‖z • v‖ = ‖z‖
    rw [norm_smul, hv, mul_one]
  have hint : ∀ j, Integrable (nproc a S b j) (Measure.pi μ) := fun j =>
    integrable_pi_of_continuous μ (continuous_nproc a S b j)
  have hXc : ∀ j, Continuous (X j) := fun j => ℓ.continuous.comp (continuous_nproc a S b j)
  have h1 := square_function_finite hp1 hp hB hK Unit (Fin (L + 1) → Fin n → UnitAddCircle)
    (Measure.pi μ) L (preFiltration n L) X
    (fun j _ => ℓ.continuous.comp_stronglyMeasurable (stronglyMeasurable_nproc S b j))
    (fun i j hij _ => by
      have h2 : (Measure.pi μ)[nproc a S b j | preFiltration n L i] =ᵐ[Measure.pi μ]
          nproc a S b i :=
        (condExp_congr_ae (condExp_nproc_last μ ha hs S b j).symm).trans
          ((condExp_condExp_of_le ((preFiltration n L).mono hij) ((preFiltration n L).le j)).trans
            (condExp_nproc_last μ ha hs S b i))
      exact (ℓ.comp_condExp_comm (hint j)).symm.trans (h2.fun_comp ℓ))
    (fun j _ => MemLp.of_bound (hXc j).aestronglyMeasurable
      ‖(⟨_, hXc j⟩ : C(Fin (L + 1) → Fin n → UnitAddCircle, _))‖
      (.of_forall fun ω => ContinuousMap.norm_coe_le_norm ⟨_, hXc j⟩ ω))
  have e1 : ∀ j ω, ‖mdiff X j ω‖ = ‖mdiff (nproc a S b) j ω‖ := by
    intro j ω
    cases j with
    | zero => exact hℓ _
    | succ j =>
      simp only [mdiff, X]
      rw [← map_sub, hℓ]
  simp only [e1, sum_mdiff] at h1
  refine h1.2.trans (mul_le_mul' le_rfl (le_of_eq ?_))
  have hf := (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)).continuous
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hXc L).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable]
  congr 1
  have e2 : ∀ ω, ‖X L ω‖ₑ =
      ‖(∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) (walkZ ω)‖ₑ := by
    intro ω
    rw [← eNorm_norm, hℓ, nproc_last, eNorm_norm]
  simp only [e2]
  rw [← lintegral_shift μ h0 (Φ := fun ω =>
    ‖(∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) (walkZ ω)‖ₑ ^ p.toReal)
    ((hf.comp continuous_walkZ).measurable.eNorm.pow_const _)]
  simp only [walkZ_shift, lintegral_const, measure_univ, mul_one]

end Walk

/-! ### The first inequality -/

/-- The distribution of `ξ_l`: the measure with density `∏_i K_R(θ_i)` with respect to Haar
measure. -/
def fejerMeasure (n R : ℕ) : Measure (Fin n → UnitAddCircle) :=
  (haarN n).withDensity fun θ => ENNReal.ofReal (fejerN n R θ)

private lemma isProbabilityMeasure_fejer {n R : ℕ} (hR : 1 ≤ R) :
    IsProbabilityMeasure (fejerMeasure n R) := by
  constructor
  rw [fejerMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous (continuous_fejerN n R))
      (.of_forall (fejerN_nonneg n R)), integral_fejerN hR, ENNReal.ofReal_one]

private lemma integral_charN_fejer {n R : ℕ} (hR : 1 ≤ R) (y : Fin n → ℤ) :
    ∫ θ, charN y θ ∂fejerMeasure n R =
      ((∏ i, max (1 - |(y i : ℝ)| / (R : ℝ)) 0 : ℝ) : ℂ) := by
  have hm : Measurable fun θ => ENNReal.ofReal (fejerN n R θ) :=
    (continuous_fejerN n R).measurable.ennreal_ofReal
  rw [fejerMeasure, integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := integral_fejerN_mul_conj hR (-y)
  simp only [Pi.neg_apply, Int.cast_neg, abs_neg] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  have h2 : conj (charN (-y) θ) = charN y θ := by
    have h3 : charN (-y) θ = conj (charN y θ) := UnitAddTorus.mFourier_neg
    rw [h3, Complex.conj_conj]
  simp only [h2, ENNReal.toReal_ofReal (fejerN_nonneg n R θ), Complex.real_smul]

lemma mult_congr_ae {n : ℕ} (σ : (Fin n → ℤ) → ℝ) {f g : (Fin n → UnitAddCircle) → ℂ}
    (h : f =ᵐ[haarN n] g) : mult σ f = mult σ g := by
  refine finsum_congr fun y => ?_
  have : ∫ x, f x * conj (charN y x) ∂haarN n = ∫ x, g x * conj (charN y x) ∂haarN n :=
    integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])
  rw [this]

namespace Construction

variable {n N : ℕ} (D : Construction n N)

private lemma prod_eq_symU {j : ℕ} (y : Fin n → ℤ) :
    ∏ i : Fin D.L, (if (i : ℕ) + 1 ≤ j then 1 else D.phi (i + 1) y ^ 2) = D.symU (j + 1) y := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i + 1 ≤ j then 1 else D.phi (i + 1) y ^ 2) D.L,
    Finset.range_eq_Ico, Finset.prod_Ico_add' (fun l => if l ≤ j then 1 else D.phi l y ^ 2) 0 D.L 1,
    symU, ite_eq_right (Nat.succ_ne_zero j)]
  have h : ∀ l, (if l ≤ j then (1 : ℝ) else D.phi l y ^ 2) =
      if ¬ l ≤ j then D.phi l y ^ 2 else 1 := fun l => by split_ifs <;> rfl
  simp only [h]
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  omega

private lemma phi_neg (l : ℕ) (y : Fin n → ℤ) : D.phi l (-y) = D.phi l y := by
  simp only [phi, Pi.neg_apply, Int.cast_neg, abs_neg]

/-- The first inequality of Lemma 4.1 for the polynomial `f = ∑_{y ∈ S} b_y χ_y`. -/
private lemma square_function_D_trig {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {c A : ℝ}
    (hB : BurkholderBound.{0} p c) (hK : KhintchineBound.{0} p A) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (S : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) :
    eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L,
        ‖mult (D.symD m) (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) θ‖ ^ 2)) p
        (haarN n) ≤
      ENNReal.ofReal (bBG p c A) *
        eLpNorm (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) p (haarN n) := by
  have hR : ∀ i : Fin D.L, 1 ≤ D.R (i + 1) := fun i =>
    Construction.R_pos D hn hN (by omega) (by omega)
  let μ : Fin (D.L + 1) → Measure (Fin n → UnitAddCircle) :=
    Fin.cons (haarN n) fun i => fejerMeasure n (D.R (i + 1))
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact inferInstanceAs (IsProbabilityMeasure (haarN n))
    · exact isProbabilityMeasure_fejer (hR i)
  have h0 : μ 0 = haarN n := rfl
  have ha : ∀ i : Fin D.L, ∀ y, ∫ θ, charN y θ ∂μ i.succ = (D.phi (i + 1) y : ℂ) := fun i y =>
    integral_charN_fejer (hR i) y
  let f : C(Fin n → UnitAddCircle, ℂ) := ∑ y ∈ S, b y • charN y
  let q : ℕ → (Fin (D.L + 1) → Fin n → UnitAddCircle) → ℂ := mdiff (nproc D.phi S b)
  have hNc : ∀ j, Continuous (nproc (L := D.L) D.phi S b j) := continuous_nproc D.phi S b
  have hq : ∀ j, Continuous (q j) := by
    intro j
    cases j with
    | zero => exact hNc 0
    | succ j => exact (hNc (j + 1)).sub (hNc j)
  have hsc : ∀ z, Continuous fun ω : Fin (D.L + 1) → Fin n → UnitAddCircle => shift z ω := fun z =>
    continuous_shift.comp (continuous_const.prodMk continuous_id)
  -- `J^* N_j = U_{j+1} f`
  have hU : ∀ j z, ∫ ω, nproc D.phi S b j (shift z ω) ∂Measure.pi μ =
      mult (D.symU (j + 1)) f z := by
    intro j z
    rw [integral_nproc_shift μ ha S b j z]
    simp only [prod_eq_symU]
    rfl
  -- `J^* δ_m = D_m f`
  have hV : ∀ j ∈ Finset.range D.L, ∀ z, mult (D.symD (j + 1)) f z =
      ∫ ω, q j (shift z ω) ∂Measure.pi μ := by
    intro j hj z
    rw [Finset.mem_range] at hj
    cases j with
    | zero =>
      have e : D.symD (0 + 1) = D.symU (0 + 1) := by
        funext y
        rw [symD, ite_eq_left ⟨le_rfl, hj⟩, Nat.add_sub_cancel, Construction.symU_zero, sub_zero]
      rw [e]
      exact (hU 0 z).symm
    | succ j =>
      have e : ∫ ω, q (j + 1) (shift z ω) ∂Measure.pi μ =
          mult (D.symU (j + 1 + 1)) f z - mult (D.symU (j + 1)) f z := by
        rw [← hU, ← hU]
        exact integral_sub (integrable_pi_of_continuous μ ((hNc (j + 1)).comp (hsc z)))
          (integrable_pi_of_continuous μ ((hNc j).comp (hsc z)))
      rw [e]
      simp only [f]
      rw [mult_sum, mult_sum, mult_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [symD, ite_eq_left ⟨by omega, hj⟩, Nat.add_sub_cancel]
      push_cast
      ring
  have h1 := eLpNorm_avg_le μ h0 hp1.le hp (Finset.range D.L) hq
    (V := fun j z => mult (D.symD (j + 1)) f z)
    (fun j => (mult (D.symD (j + 1)) f).continuous) hV
  have h2 := eLpNorm_mdiff_nproc_le μ h0 ha (D.phi_neg) hp1 hp hB hK S b
  have e1 : (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2)) =
      fun θ => √(∑ j ∈ Finset.range D.L, ‖mult (D.symD (j + 1)) f θ‖ ^ 2) := by
    funext θ
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun m => ‖mult (D.symD m) f θ‖ ^ 2) 0 D.L 1]
    refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have h3 : eLpNorm (fun ω => √(∑ j ∈ Finset.range D.L, ‖q j ω‖ ^ 2)) p (Measure.pi μ) ≤
      eLpNorm (fun ω => √(∑ j ∈ Finset.range (D.L + 1), ‖q j ω‖ ^ 2)) p (Measure.pi μ) := by
    refine eLpNorm_mono_real (Continuous.aestronglyMeasurable (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun j _ => (hq j).norm.pow 2))) fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ _)) fun _ _ _ => sq_nonneg _)
  change eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2)) p (haarN n) ≤ _
  rw [e1]
  exact h1.trans (h3.trans h2)

/-- **Lemma 4.1** (`lem:scales`), the first inequality, from `BurkholderBound p c`
and `KhintchineBound p A`: `‖(∑_{m=1}^L |D_m f|²)^{1/2}‖_p ≤ b_p ‖f‖_p` for every `f ∈ L^p(𝕋^n)`,
`1 < p < ∞`, `b_p = bBG p c A`. -/
theorem square_function_D_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p < ∞) {c A : ℝ}
    (hB : BurkholderBound.{0} p c) (hK : KhintchineBound.{0} p A) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (f : Lp ℂ p (haarN n)) :
    eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2)) p (haarN n) ≤
      ENNReal.ofReal (bBG p c A) * eLpNorm f p (haarN n) := by
  obtain ⟨B, -, hBD, -⟩ := Construction.exists_finset D hn hN
  -- the left side is the norm of a finite-rank operator `Λ`, so it depends continuously on `f`
  let v : (Fin n → ℤ) → C(Fin n → UnitAddCircle, EuclideanSpace ℂ (Finset.Icc 1 D.L)) := fun y =>
    ⟨fun θ => WithLp.toLp 2 fun m => (D.symD m y : ℂ) * charN y θ,
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m =>
        continuous_const.mul (charN y).continuous)⟩
  let G : Lp ℂ p (haarN n) → C(Fin n → UnitAddCircle, EuclideanSpace ℂ (Finset.Icc 1 D.L)) :=
    fun f => ∑ y ∈ B, coeff (haarN n) p (charN y) f • v y
  let Λ : Lp ℂ p (haarN n) → Lp (EuclideanSpace ℂ (Finset.Icc 1 D.L)) p (haarN n) := fun f =>
    ContinuousMap.toLp p (haarN n) ℂ (G f)
  have hΛ : Continuous Λ := (ContinuousMap.toLp p (haarN n) ℂ).continuous.comp
    (continuous_finsetSum _ fun y _ =>
      (coeff (haarN n) p (charN y)).continuous.smul continuous_const)
  have hG : ∀ (f : Lp ℂ p (haarN n)) θ,
      ‖G f θ‖ = √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2) := by
    intro f θ
    rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort (Finset.Icc 1 D.L)
      fun m => ‖mult (D.symD m) f θ‖ ^ 2]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    congr 2
    rw [mult_eq_sum (hBD m)]
    simp only [G, v, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousMap.coe_mk, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, coeff_apply]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hLHS : ∀ f : Lp ℂ p (haarN n),
      eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2)) p
      (haarN n) = ‖Λ f‖ₑ := by
    intro f
    rw [Lp.eNorm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (haarN n) (G f))]
    simp only [← hG]
    rw [eLpNorm_norm]
    exact (G f).continuous.aestronglyMeasurable
  rw [hLHS, ← Lp.eNorm_def]
  have hcl : IsClosed {f : Lp ℂ p (haarN n) | ‖Λ f‖ₑ ≤ ENNReal.ofReal (bBG p c A) * ‖f‖ₑ} :=
    isClosed_le (continuous_eNorm.comp hΛ)
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp continuous_eNorm)
  have hspan : ∀ f ∈ Submodule.span ℂ (Set.range fun y : Fin n → ℤ =>
      ContinuousMap.toLp p (haarN n) ℂ (charN y)),
      ‖Λ f‖ₑ ≤ ENNReal.ofReal (bBG p c A) * ‖f‖ₑ := by
    intro f hf
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    have e : (a.sum fun y z => z • ContinuousMap.toLp p (haarN n) ℂ (charN y)) =
        ContinuousMap.toLp p (haarN n) ℂ (∑ y ∈ a.support, a y • charN y) := by
      simp only [Finsupp.sum, map_sum, map_smul]
    have hae := ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n)
      (∑ y ∈ a.support, a y • charN y)
    rw [e, ← hLHS, Lp.eNorm_def, eLpNorm_congr_ae hae]
    simp only [mult_congr_ae _ hae]
    exact D.square_function_D_trig hp1 hp.ne hB hK hn hN a.support a
  have hmem : f ∈ (Submodule.span ℂ (Set.range fun y : Fin n → ℤ =>
      ContinuousMap.toLp p (haarN n) ℂ (charN y))).topologicalClosure := by
    rw [span_charN_topologicalClosure hp.ne n]
    exact Submodule.mem_top
  exact closure_minimal (fun g hg => hspan g hg) hcl hmem

end Construction

/-! ### The second inequality: duality -/

/-- A multiplier with a real symbol is self-adjoint: `∫ (T_σ u) \bar w = ∫ u \overline{T_σ w}`. -/
private lemma integral_mult_mul_conj {n : ℕ} {σ : (Fin n → ℤ) → ℝ} {B : Finset (Fin n → ℤ)}
    (hσ : ∀ y ∉ B, σ y = 0) {u w : (Fin n → UnitAddCircle) → ℂ} (hu : Integrable u (haarN n))
    (hw : Integrable w (haarN n)) :
    ∫ θ, mult σ u θ * conj (w θ) ∂haarN n = ∫ θ, u θ * conj (mult σ w θ) ∂haarN n := by
  have hw' : Integrable (fun θ => conj (w θ)) (haarN n) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hw
  have i1 : ∀ y : Fin n → ℤ, Integrable (fun θ => charN y θ * conj (w θ)) (haarN n) := fun y =>
    hw'.bdd_mul (c := 1) (by fun_prop) (.of_forall fun θ => (norm_charN_apply y θ).le)
  have i2 : ∀ y : Fin n → ℤ, Integrable (fun θ => u θ * conj (charN y θ)) (haarN n) := fun y =>
    hu.mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun θ => by rw [RCLike.norm_conj, norm_charN_apply])
  have h3 : ∀ y : Fin n → ℤ, conj (∫ x, w x * conj (charN y x) ∂haarN n) =
      ∫ θ, charN y θ * conj (w θ) ∂haarN n := by
    intro y
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only [map_mul, Complex.conj_conj, mul_comm]
  rw [mult_eq_sum hσ, mult_eq_sum hσ]
  have e1 : ∀ θ, (∑ y ∈ B, ((σ y : ℂ) * ∫ x, u x * conj (charN y x) ∂haarN n) • charN y :
      C(Fin n → UnitAddCircle, ℂ)) θ * conj (w θ) =
      ∑ y ∈ B, ((σ y : ℂ) * ∫ x, u x * conj (charN y x) ∂haarN n) *
        (charN y θ * conj (w θ)) := by
    intro θ
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, mul_assoc]
  have e2 : ∀ θ, u θ * conj ((∑ y ∈ B, ((σ y : ℂ) * ∫ x, w x * conj (charN y x) ∂haarN n) •
      charN y : C(Fin n → UnitAddCircle, ℂ)) θ) =
      ∑ y ∈ B, ((σ y : ℂ) * conj (∫ x, w x * conj (charN y x) ∂haarN n)) *
        (u θ * conj (charN y θ)) := by
    intro θ
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [e1, e2]
  rw [integral_finsetSum _ fun y _ => (i1 y).const_mul _,
    integral_finsetSum _ fun y _ => (i2 y).const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_const_mul, h3]
  ring

/-- **Lemma 4.1** (`lem:scales`), the second inequality, from `BurkholderBound p' c'`
and `KhintchineBound p' A'`, where `1/p + 1/p' = 1`:
`‖∑_{m=1}^L D_m g_m‖_p ≤ b_{p'} ‖(∑_{m=1}^L |g_m|²)^{1/2}‖_p` for all
`g_1, …, g_L ∈ L^p(𝕋^n)`, `1 < p < ∞`, `b_{p'} = bBG p' c' A'`. -/
theorem Construction.norm_sum_D_le {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p p']
    (hp1 : 1 < p) (hp : p < ∞) {c' A' : ℝ} (hB : BurkholderBound.{0} p' c')
    (hK : KhintchineBound.{0} p' A') {n N : ℕ} (D : Construction n N) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (g : ℕ → Lp ℂ p (haarN n)) :
    eLpNorm (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) θ) p (haarN n) ≤
      ENNReal.ofReal (bBG p' c' A') *
        eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) p (haarN n) := by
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
  obtain ⟨B, -, hBD, -⟩ := Construction.exists_finset D hn hN
  -- `S = ∑_m D_m g_m` is a trigonometric polynomial
  let S : C(Fin n → UnitAddCircle, ℂ) := ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m)
  have hS : (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) θ) = S := by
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
  have hDh : eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) h θ‖ ^ 2)) p'
      (haarN n) ≤ ENNReal.ofReal (bBG p' c' A') * eLpNorm h p' (haarN n) := by
    have h1 := D.square_function_D_le hp1' hp'top.lt_top hB hK hn hN (hhL.toLp h)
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
  let u : (Fin n → UnitAddCircle) → ℝ := fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)
  let w : (Fin n → UnitAddCircle) → ℝ := fun θ =>
    √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) h θ‖ ^ 2)
  have hum : AEStronglyMeasurable u (haarN n) :=
    (memLp_sqrt_sum_sq (Finset.Icc 1 D.L) g).aestronglyMeasurable
  have hwm : AEStronglyMeasurable w (haarN n) :=
    Continuous.aestronglyMeasurable (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun m _ => (mult (D.symD m) h).continuous.norm.pow 2))
  have hgw : ∀ m, Integrable (fun θ => g m θ * conj (mult (D.symD m) h θ)) (haarN n) := fun m =>
    (hgi m).mul_bdd (c := ‖mult (D.symD m) h‖) (by fun_prop)
      (.of_forall fun θ => by
        rw [RCLike.norm_conj]
        exact (mult (D.symD m) h).norm_coe_le_norm θ)
  have hhc : Integrable (fun θ => conj (h θ)) (haarN n) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hhi
  have hdual : ∫ θ, S θ * conj (h θ) ∂haarN n =
      ∫ θ, ∑ m ∈ Finset.Icc 1 D.L, g m θ * conj (mult (D.symD m) h θ) ∂haarN n := by
    rw [integral_finsetSum _ fun m _ => hgw m]
    have e : ∀ θ, S θ * conj (h θ) =
        ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) θ * conj (h θ) := by
      intro θ
      simp only [S, FunLike.coe_sum, Finset.sum_apply, Finset.sum_mul]
    simp only [e]
    rw [integral_finsetSum _ fun m _ => hhc.bdd_mul (c := ‖mult (D.symD m) (g m)‖)
      (mult (D.symD m) (g m)).continuous.aestronglyMeasurable
      (.of_forall fun θ => (mult (D.symD m) (g m)).norm_coe_le_norm θ)]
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
    have h1 : ‖∑ m ∈ Finset.Icc 1 D.L, g m θ * conj (mult (D.symD m) h θ)‖ ≤ u θ * w θ := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, RCLike.norm_conj]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have hu0 : 0 ≤ u θ := Real.sqrt_nonneg _
    have hw0 : 0 ≤ w θ := Real.sqrt_nonneg _
    simp only
    rw [← ofReal_norm, ← ofReal_norm (u θ), ← ofReal_norm (w θ), Real.norm_of_nonneg hu0,
      Real.norm_of_nonneg hw0, ← ENNReal.ofReal_mul hu0]
    exact ENNReal.ofReal_le_ofReal h1
  have hI3 : I ≤ eLpNorm u p (haarN n) * (ENNReal.ofReal (bBG p' c' A') * I ^ (1 / P')) := by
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
        ENNReal.ofReal (bBG p' c' A') * eLpNorm u p (haarN n) * I ^ (1 / P') := by
      rw [hsplit]
      refine hI3.trans (le_of_eq ?_)
      ring
    have h2 := mul_le_mul' h1 (le_refl (I ^ (1 / P'))⁻¹)
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hq0 hqt, mul_one, mul_one] at h2

/-! ### Sanity checks -/

/-- Sanity check: the right side of the second inequality is finite, and the left side is the norm
of a continuous function, so both inequalities of Lemma 4.1 concern finite numbers. -/
theorem Construction.memLp_scales {p : ℝ≥0∞} {n N : ℕ} (D : Construction n N)
    (f : Lp ℂ p (haarN n)) (g : ℕ → Lp ℂ p (haarN n)) :
    MemLp (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2)) p (haarN n) ∧
      MemLp (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) θ) p (haarN n) ∧
      MemLp (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) p (haarN n) := by
  have hcont : ∀ {E : Type} [NormedAddCommGroup E] {u : (Fin n → UnitAddCircle) → E},
      Continuous u → MemLp u p (haarN n) := fun {E} _ {u} hu =>
    MemLp.of_bound hu.aestronglyMeasurable ‖(⟨u, hu⟩ : C(Fin n → UnitAddCircle, E))‖
      (.of_forall fun θ => ContinuousMap.norm_coe_le_norm ⟨u, hu⟩ θ)
  exact ⟨hcont (Real.continuous_sqrt.comp (continuous_finsetSum _ fun m _ =>
      (mult (D.symD m) f).continuous.norm.pow 2)),
    hcont (continuous_finsetSum _ fun m _ => (mult (D.symD m) (g m)).continuous),
    memLp_sqrt_sum_sq _ g⟩

/-- Sanity check: for `p = p' = 2` both inequalities of Lemma 4.1 without any hypotheses, with the
constant `bBG 2 1 1 = 1`. -/
theorem Construction.scales_two {n N : ℕ} (D : Construction n N) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (f : Lp ℂ 2 (haarN n)) (g : ℕ → Lp ℂ 2 (haarN n)) :
    eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (D.symD m) f θ‖ ^ 2)) 2 (haarN n) ≤
        eLpNorm f 2 (haarN n) ∧
      eLpNorm (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) θ) 2 (haarN n) ≤
        eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) 2 (haarN n) := by
  have hb : bBG 2 1 1 = 1 := by simp [bBG]
  have h1 := D.square_function_D_le ENNReal.one_lt_two ENNReal.ofNat_lt_top burkholderBound_two
    khintchineBound_two hn hN f
  have h2 := D.norm_sum_D_le (p := 2) (p' := 2) ENNReal.one_lt_two ENNReal.ofNat_lt_top
    burkholderBound_two khintchineBound_two hn hN g
  rw [hb, ENNReal.ofReal_one, one_mul] at h1 h2
  exact ⟨h1, h2⟩

end ScalesSquare

end CharacterBasis
