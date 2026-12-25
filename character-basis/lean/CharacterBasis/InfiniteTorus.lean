import CharacterBasis.Scales

/-!
# Analysis on the infinite-dimensional torus

Transfer of multiplier norms, density of trigonometric polynomials and a criterion for a basis,
used in the proof of Theorem 1.1.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-! ## Theorem 1.1 (`thm:basis`): analysis on `𝕋^∞`

The steps of the proof of Theorem 1.1 that do not depend on the enumeration. -/

section InfiniteTorus

/-! ### Transferring the multiplier norm to a torus with more variables -/

/-- The common form of the averaging `E_n` from the proof of Thm. 1.1. Let `π : X → Y` carry the
measure `μ` to `ν`, and let the characters `χX (ι i)` be the compositions `χY i ∘ π`. Then the norm
of `T_F` on `L^p(X)` is `≤` the norm on `L^p(Y)`. Proof: `T_F = T_F E`, where `E = E[· | π]` is a
contraction of `L^p`. (In the paper the norms are equal; here the upper bound suffices.) -/
theorem norm_multiplier_map_le {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {π : X → Y} (hπ : MeasurePreserving π μ ν) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {I J : Type*} {χX : J → C(X, ℂ)} {χY : I → C(Y, ℂ)} (ι : I ↪ J)
    (hχ : ∀ i x, χX (ι i) x = χY i (π x)) (F : Finset I) :
    ‖multiplier μ p χX (F.map ι)‖ ≤ ‖multiplier ν p χY F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  have hp1 : 1 ≤ p := Fact.out
  have hle : MeasurableSpace.comap π inferInstance ≤ (inferInstance : MeasurableSpace X) :=
    hπ.measurable.comap_le
  have hfi : Integrable f μ := (Lp.memLp f).integrable hp1
  -- `E f = E[f | π] = g ∘ π`
  obtain ⟨g, hgm, hg⟩ := (stronglyMeasurable_condExp (μ := μ) (f := f)
    (m := MeasurableSpace.comap π inferInstance)).exists_eq_measurable_comp
  have hnorm : eLpNorm g p ν ≤ eLpNorm f p μ := by
    rw [← eLpNorm_comp_measurePreserving hgm.aestronglyMeasurable hπ, ← hg]
    exact eLpNorm_condExp_le_eLpNorm f hp1
  have hgL : MemLp g p ν := by
    rw [← hπ.map_eq]
    refine (memLp_map_measure_iff hgm.aestronglyMeasurable hπ.measurable.aemeasurable).mpr ?_
    rw [← hg]
    exact (Lp.memLp f).condExp hp1
  -- the Fourier coefficients do not change
  have hcoeff : ∀ i, coeff μ p (χX (ι i)) f = coeff ν p (χY i) (hgL.toLp g) := by
    intro i
    have hsm : StronglyMeasurable[MeasurableSpace.comap π inferInstance]
        fun x => conj (χX (ι i) x) := by
      have e : (fun x => conj (χX (ι i) x)) = (fun y => conj (χY i y)) ∘ π := by
        funext x
        simp only [Function.comp, hχ]
      rw [e]
      exact (Measurable.stronglyMeasurable (by fun_prop)).comp_measurable (comap_measurable π)
    have hprod : Integrable (fun x => ContinuousLinearMap.mul ℝ ℂ (conj (χX (ι i) x)) (f x)) μ :=
      hfi.bdd_mul (c := ‖χX (ι i)‖) (by fun_prop)
        (.of_forall fun x => by
          rw [RCLike.norm_conj]
          exact (χX (ι i)).norm_coe_le_norm x)
    have h1 := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hsm hprod hfi
    have h2 := integral_condExp hle (μ := μ)
      (f := fun x => ContinuousLinearMap.mul ℝ ℂ (conj (χX (ι i) x)) (f x))
    rw [integral_congr_ae h1] at h2
    have h3 : ∫ x, (fun y => g y * conj (χY i y)) (π x) ∂μ = ∫ y, g y * conj (χY i y) ∂ν := by
      rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable]
      exact (hgm.mul (Measurable.stronglyMeasurable (by fun_prop))).aestronglyMeasurable
    calc coeff μ p (χX (ι i)) f = ∫ x, f x * conj (χX (ι i) x) ∂μ := rfl
      _ = ∫ x, ContinuousLinearMap.mul ℝ ℂ (conj (χX (ι i) x)) (f x) ∂μ :=
          integral_congr_ae (.of_forall fun x => mul_comm _ _)
      _ = ∫ x, (fun y => g y * conj (χY i y)) (π x) ∂μ := by
          rw [← h2]
          refine integral_congr_ae (.of_forall fun x => ?_)
          have h4 := congrFun hg x
          simp only [Function.comp] at h4
          simp only [ContinuousLinearMap.mul_apply', h4, hχ]
          exact mul_comm _ _
      _ = ∫ y, g y * conj (χY i y) ∂ν := h3
      _ = coeff ν p (χY i) (hgL.toLp g) := by
          rw [coeff_apply]
          refine integral_congr_ae ?_
          filter_upwards [hgL.coeFn_toLp] with y hy
          rw [hy]
  -- `T_F f = (T_F g) ∘ π`
  let GX : C(X, ℂ) := ∑ i ∈ F, coeff ν p (χY i) (hgL.toLp g) • χX (ι i)
  let GY : C(Y, ℂ) := ∑ i ∈ F, coeff ν p (χY i) (hgL.toLp g) • χY i
  have e1 : multiplier μ p χX (F.map ι) f = ContinuousMap.toLp p μ ℂ GX := by
    simp only [multiplier_apply, Finset.sum_map, hcoeff, GX, map_sum, map_smul]
  have e2 : multiplier ν p χY F (hgL.toLp g) = ContinuousMap.toLp p ν ℂ GY := by
    simp only [multiplier_apply, GY, map_sum, map_smul]
  have e3 : (GX : X → ℂ) = GY ∘ π := by
    funext x
    simp only [GX, GY, Function.comp, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, hχ]
  have e4 : ‖ContinuousMap.toLp p μ ℂ GX‖ = ‖ContinuousMap.toLp p ν ℂ GY‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp μ GX),
      eLpNorm_congr_ae (ContinuousMap.coeFn_toLp ν GY), e3,
      eLpNorm_comp_measurePreserving GY.continuous.aestronglyMeasurable hπ]
  rw [e1, e4, ← e2]
  refine ((multiplier ν p χY F).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hnorm

/-! ### `ℤ^n ⊂ ℤ^(∞)` -/

/-- `ℤ^n` as a subgroup of `ℤ^(∞)`: padding with zeros ("by adding zeros"). -/
def emb (n : ℕ) : (Fin n → ℤ) ↪ (ℕ →₀ ℤ) where
  toFun y := Finsupp.onFinset (Finset.range n) (fun j => if h : j < n then y ⟨j, h⟩ else 0)
    fun j hj => by
      by_contra h
      rw [Finset.mem_range] at h
      exact hj (dite_eq_right h)
  inj' y z h := by
    funext i
    have h1 := DFunLike.congr_fun h (i : ℕ)
    simpa only [Finsupp.onFinset_apply, i.isLt, dite_true, Fin.eta] using h1

theorem emb_apply {n : ℕ} (y : Fin n → ℤ) (j : ℕ) :
    emb n y j = if h : j < n then y ⟨j, h⟩ else 0 := rfl

lemma emb_apply_fin {n : ℕ} (y : Fin n → ℤ) (i : Fin n) : emb n y i = y i := by
  rw [emb_apply, dite_eq_left i.isLt]

/-- `y ∈ ℤ^(∞)` belongs to `ℤ^n` if and only if `y_j = 0` for `j ≥ n`. -/
theorem mem_range_emb {n : ℕ} (y : ℕ →₀ ℤ) : y ∈ Set.range (emb n) ↔ ∀ j, n ≤ j → y j = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ j hj
    rw [emb_apply, dite_eq_right (not_lt.mpr hj)]
  · intro h
    refine ⟨fun i => y i, Finsupp.ext fun j => ?_⟩
    rw [emb_apply]
    split_ifs with hj
    · rfl
    · exact (h j (not_lt.mp hj)).symm

/-- The projection `𝕋^∞ → 𝕋^n` onto the first `n` variables. -/
def projT (n : ℕ) (θ : ℕ → UnitAddCircle) : Fin n → UnitAddCircle := fun i => θ i

private lemma continuous_projT (n : ℕ) : Continuous (projT n) :=
  continuous_pi fun i => continuous_apply (i : ℕ)

theorem measurePreserving_projT (n : ℕ) : MeasurePreserving (projT n) haarInf (haarN n) := by
  refine ⟨(continuous_projT n).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (continuous_projT n).measurable (MeasurableSet.univ_pi hs)]
  have e : projT n ⁻¹' Set.univ.pi s =
      Set.pi (Finset.range n) fun j => if h : j < n then s ⟨j, h⟩ else Set.univ := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, projT, Finset.coe_range,
      Set.mem_Iio]
    constructor
    · intro h j hj
      rw [dite_eq_left hj]
      exact h ⟨j, hj⟩
    · intro h i
      have := h i i.isLt
      rwa [dite_eq_left i.isLt] at this
  rw [e, haarInf, Measure.infinitePi_pi _ fun j _ => by
    split_ifs
    · exact hs _
    · exact MeasurableSet.univ, Finset.prod_range]
  exact Finset.prod_congr rfl fun i _ => by rw [dite_eq_left i.isLt]

/-- The character `χ_y`, `y ∈ ℤ^n`, on `𝕋^∞` depends only on the first `n` variables. -/
theorem charInf_emb {n : ℕ} (y : Fin n → ℤ) (θ : ℕ → UnitAddCircle) :
    charInf (emb n y) θ = charN y (projT n θ) := by
  have hs : (emb n y).support ⊆ Finset.range n := fun j hj => by
    rw [Finsupp.mem_support_iff, emb_apply] at hj
    by_contra h
    rw [Finset.mem_range] at h
    exact hj (dite_eq_right h)
  rw [charInf_eq_prod _ hs, Finset.prod_range]
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, projT, emb_apply_fin]

/-- `T_F` on `L^p(𝕋^∞)` for a finite `F ⊂ ℤ^(∞)`: `T_F f = ∑_{y ∈ F} \hat f(y) χ_y`. -/
def TInf (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Finset (ℕ →₀ ℤ)) :
    Lp ℂ p haarInf →L[ℂ] Lp ℂ p haarInf := multiplier haarInf p charInf F

/-- **Transferring the norm from `𝕋^n` to `𝕋^∞`**: for a finite `F ⊂ ℤ^n` the norm of `T_F` on
`L^p(𝕋^∞)` is `≤ ‖F‖_p`. (The paper states equality; only `≤` is used in the proof.) -/
theorem norm_TInf_emb_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (F : Finset (Fin n → ℤ)) :
    ‖TInf p (F.map (emb n))‖ ≤ ‖T p F‖ :=
  norm_multiplier_map_le (measurePreserving_projT n) (emb n) charInf_emb F

/-! ### Lexicographic segments -/

private lemma isNegInvariant_haarN (n : ℕ) : (haarN n).IsNegInvariant := by
  have hreg : (AddCircle.haarAddCircle : Measure UnitAddCircle).Regular := by
    unfold AddCircle.haarAddCircle
    infer_instance
  have hneg : (AddCircle.haarAddCircle : Measure UnitAddCircle).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  unfold haarN
  infer_instance

/-- **The multiplier `𝟏{x ≤_lex a}`** has norm `≤ ρ` on `L^p(𝕋^n)` (hypothesis:
`RieszBound p ρ`). As in the paper: from Lemma 2.3 by the reflection `θ ↦ -θ`. -/
theorem exists_lexLe {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ} (hR : RieszBound p ρ) {n : ℕ}
    (a : Fin n → ℤ) : ∃ Q : Lp ℂ p (haarN n) →L[ℂ] Lp ℂ p (haarN n),
      (∀ x, Q (ContinuousMap.toLp p (haarN n) ℂ (charN x)) =
        if toLex x ≤ toLex a then ContinuousMap.toLp p (haarN n) ℂ (charN x) else 0) ∧
      ‖Q‖ ≤ ρ := by
  have hinv := isNegInvariant_haarN n
  obtain ⟨Q, hQ, -, hQn⟩ := exists_lexProjLp hp hR (-a)
  -- reflection
  let R : Lp ℂ p (haarN n) →ₗᵢ[ℂ] Lp ℂ p (haarN n) :=
    Lp.compMeasurePreservingₗᵢ ℂ (fun θ => -θ) (Measure.measurePreserving_neg (haarN n))
  have hRχ : ∀ x, R (ContinuousMap.toLp p (haarN n) ℂ (charN x)) =
      ContinuousMap.toLp p (haarN n) ℂ (charN (-x)) := by
    intro x
    refine Lp.ext ?_
    have h1 : R (ContinuousMap.toLp p (haarN n) ℂ (charN x)) =ᵐ[haarN n]
        (ContinuousMap.toLp p (haarN n) ℂ (charN x)) ∘ fun θ => -θ :=
      Lp.coeFn_compMeasurePreserving _ (Measure.measurePreserving_neg (haarN n))
    have h2 := (Measure.measurePreserving_neg (haarN n)).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n) (charN x))
    filter_upwards [h1, h2, ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n) (charN (-x))]
      with θ h3 h4 h5
    rw [h3, h4, h5]
    exact charN_neg_arg x θ
  refine ⟨R.toContinuousLinearMap ∘L Q ∘L R.toContinuousLinearMap, fun x => ?_, ?_⟩
  · have hiff : toLex (-x) ≥ toLex (-a) ↔ toLex x ≤ toLex a := by
      rw [toLex_neg, toLex_neg, ge_iff_le, neg_le_neg_iff]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hRχ, hQ,
      hiff]
    split_ifs
    · rw [hRχ, neg_neg]
    · exact map_zero R
  · refine ContinuousLinearMap.opNorm_le_bound _ (RieszBound.nonneg hp hR) fun f => ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]
    refine (Q.le_of_opNorm_le hQn _).trans (le_of_eq ?_)
    rw [LinearIsometry.norm_map]

/-- **Partial sums inside a block, on `𝕋^n`**: for `G ⊂ G' ⊂ ℤ^n` and `a ∈ ℤ^n` the set
`G ∪ {x ∈ G' ∖ G : x ≤_lex a}` has symbol `𝟏_G + (𝟏_{G'} - 𝟏_G) 𝟏{x ≤_lex a}`, so its norm is
`≤ ‖G‖_p + (‖G'‖_p + ‖G‖_p) ρ`. -/
theorem norm_T_block_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ} (hR : RieszBound p ρ)
    {n : ℕ} [DecidableEq (Fin n → ℤ)] {G G' : Finset (Fin n → ℤ)} (hG : G ⊆ G') (a : Fin n → ℤ) :
    ‖T p (G ∪ (G' \ G).filter fun x => toLex x ≤ toLex a)‖ ≤
      ‖T p G‖ + (‖T p G'‖ + ‖T p G‖) * ρ := by
  obtain ⟨Q, hQ, hQn⟩ := exists_lexLe hp hR a
  have e : T p (G ∪ (G' \ G).filter fun x => toLex x ≤ toLex a) =
      T p G + (T p G' - T p G) ∘L Q := by
    refine eq_of_eq_on_charN hp fun y => ?_
    rw [T_char, add_apply, ContinuousLinearMap.comp_apply, hQ, T_char]
    by_cases h1 : y ∈ G
    · have h2 := hG h1
      by_cases h3 : toLex y ≤ toLex a
      · simp only [h3, ite_true, sub_apply, T_char, h1, h2, sub_self, add_zero,
          Finset.mem_union, true_or]
      · simp only [h3, ite_false, map_zero, add_zero, h1, ite_true, Finset.mem_union, true_or]
    · by_cases h3 : toLex y ≤ toLex a
      · by_cases h2 : y ∈ G' <;>
        simp [h3, sub_apply, T_char, h1, h2]
      · simp [h3, h1]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_sub_le _ _) hQn (norm_nonneg _) (by positivity))

/-! ### Density of trigonometric polynomials in `L^p(𝕋^∞)` -/

private lemma charInf_add (y z : ℕ →₀ ℤ) : charInf (y + z) = charInf y * charInf z := by
  classical
  ext θ
  rw [mul_apply, charInf_eq_prod (y + z) Finsupp.support_add,
    charInf_eq_prod y Finset.subset_union_left, charInf_eq_prod z Finset.subset_union_right,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [add_apply, AddCircle.fourier_add]

private lemma charInf_neg (y : ℕ →₀ ℤ) (θ : ℕ → UnitAddCircle) :
    charInf (-y) θ = conj (charInf y θ) := by
  rw [charInf_eq_prod (-y) (Finsupp.support_neg y).le]
  simp only [charInf, ContinuousMap.coe_mk, map_prod, neg_apply, AddCircle.fourier_neg]

private lemma charInf_zero : charInf 0 = 1 := by
  ext θ
  simp [charInf]

/-- Trigonometric polynomials are uniformly dense in `C(𝕋^∞)` (Stone–Weierstrass). -/
theorem span_charInf_dense : (Submodule.span ℂ (Set.range charInf)).topologicalClosure = ⊤ := by
  let A : StarSubalgebra ℂ C(ℕ → UnitAddCircle, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (Set.range charInf)
      star_mem' := by
        change Algebra.adjoin ℂ (Set.range charInf) ≤ star (Algebra.adjoin ℂ (Set.range charInf))
        refine Algebra.adjoin_le ?_
        rintro _ ⟨y, rfl⟩
        refine Algebra.subset_adjoin ⟨-y, ?_⟩
        ext θ
        exact charInf_neg y θ }
  have hA : A.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range charInf) := by
    change Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range charInf)) = _
    refine Algebra.adjoin_eq_span_of_subset (R := ℂ) (A := C(ℕ → UnitAddCircle, ℂ)) ?_
    refine Set.Subset.trans (fun x hx => ?_) Submodule.subset_span
    refine Submonoid.closure_induction (fun _ h => h) ⟨0, charInf_zero⟩ ?_ hx
    rintro _ _ _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨y + z, charInf_add y z⟩
  have hsep : A.SeparatesPoints := by
    intro θ η hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    refine ⟨_, ⟨charInf (Finsupp.single j 1),
      Algebra.subset_adjoin ⟨Finsupp.single j 1, rfl⟩, rfl⟩, ?_⟩
    have h : ∀ ξ : ℕ → UnitAddCircle,
        charInf (Finsupp.single j 1) ξ = AddCircle.toCircle (ξ j) := by
      intro ξ
      rw [charInf_eq_prod _ Finsupp.support_single_subset, Finset.prod_singleton,
        Finsupp.single_eq_same, AddCircle.fourier_one]
    simp only [h, ne_eq]
    exact fun h' => hj (AddCircle.injective_toCircle one_ne_zero (Circle.ext h'))
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  rw [← hA]
  exact congrArg (fun B : StarSubalgebra ℂ C(ℕ → UnitAddCircle, ℂ) =>
    Subalgebra.toSubmodule B.toSubalgebra) h

/-- **Trigonometric polynomials are dense in `L^p(𝕋^∞)`**, `1 ≤ p < ∞`. -/
theorem span_charInfLp_dense {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (Submodule.span ℂ (Set.range (charInfLp p))).topologicalClosure = ⊤ := by
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def, charInfLp] using!
    (ContinuousMap.toLp_denseRange ℂ haarInf ℂ hp).topologicalClosure_map_submodule
      span_charInf_dense

/-! ### The basis criterion -/

/-- `S_j = T_{G_j}`, where `G_j` consists of the first `j` elements of the enumeration `e`. -/
def partialSum (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ℕ ≃ (ℕ →₀ ℤ)) (j : ℕ) :
    Lp ℂ p haarInf →L[ℂ] Lp ℂ p haarInf := TInf p ((Finset.range j).map e.toEmbedding)

/-- `S_j f = ∑_{l < j} \hat f(e_l) χ_{e_l}`. -/
theorem partialSum_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ℕ ≃ (ℕ →₀ ℤ)) (j : ℕ)
    (f : Lp ℂ p haarInf) : partialSum p e j f =
      ∑ l ∈ Finset.range j, coeff haarInf p (charInf (e l)) f • charInfLp p (e l) := by
  rw [partialSum, TInf, multiplier_apply, Finset.sum_map]
  rfl

private lemma partialSum_char (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ℕ ≃ (ℕ →₀ ℤ)) (y : ℕ →₀ ℤ) {j : ℕ}
    (hj : e.symm y < j) : partialSum p e j (charInfLp p y) = charInfLp p y := by
  rw [partialSum_apply]
  simp only [charInfLp, coeff_toLp, integral_charInf_mul_conj, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro l _ hl
    exact ite_eq_right fun h => hl (by rw [h, e.symm_apply_apply])
  · exact fun h => absurd (Finset.mem_range.mpr hj) h

/-- **The basis criterion**: if the partial sum operators in the enumeration `e` are uniformly
bounded on `L^p(𝕋^∞)`, `p < ∞`, then the characters in this order form a Schauder basis. -/
theorem isSchauderBasis_of_partialSum_bounded {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (e : ℕ ≃ (ℕ →₀ ℤ)) {B : ℝ} (hB : ∀ j, ‖partialSum p e j‖ ≤ B) :
    IsSchauderBasis fun l => charInfLp p (e l) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  -- convergence on polynomials
  have hpoly : ∀ g ∈ Submodule.span ℂ (Set.range (charInfLp p)),
      Tendsto (fun j => partialSum p e j g) atTop (𝓝 g) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (e.symm y)] with j hj
      exact (partialSum_char p e y hj).symm
    | zero => simp only [map_zero]; exact tendsto_const_nhds
    | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
    | smul c x _ hx => simp only [map_smul]; exact hx.const_smul c
  -- density and the uniform bound
  have hall : ∀ f : Lp ℂ p haarInf, Tendsto (fun j => partialSum p e j f) atTop (𝓝 f) := by
    intro f
    have hf : f ∈ closure (Submodule.span ℂ (Set.range (charInfLp p)) : Set (Lp ℂ p haarInf)) := by
      have h : f ∈ (Submodule.span ℂ (Set.range (charInfLp p))).topologicalClosure := by
        rw [span_charInfLp_dense hp]
        exact Submodule.mem_top
      exact h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / (2 * (B + 1))) (by positivity)
    obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.mp (hpoly g hg) (ε / 2) (by positivity)
    refine ⟨j₀, fun j hj => ?_⟩
    have h1 := hj₀ j hj
    rw [dist_eq_norm] at h1 hfg ⊢
    have h2 : ‖partialSum p e j (f - g)‖ ≤ B * ‖f - g‖ :=
      (partialSum p e j).le_of_opNorm_le (hB j) _
    have h3 : partialSum p e j f - f = partialSum p e j (f - g) + (partialSum p e j g - g) -
        (f - g) := by
      rw [map_sub]
      abel
    have h4 : (B + 1) * ‖f - g‖ < ε / 2 := by
      have h5 := mul_lt_mul_of_pos_left hfg (show 0 < B + 1 by linarith)
      refine h5.trans_le (le_of_eq ?_)
      field_simp
    rw [h3]
    calc ‖partialSum p e j (f - g) + (partialSum p e j g - g) - (f - g)‖
        ≤ ‖partialSum p e j (f - g)‖ + ‖partialSum p e j g - g‖ + ‖f - g‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε := by nlinarith
  intro f
  refine ⟨fun l => coeff haarInf p (charInf (e l)) f, ?_, fun a ha => ?_⟩
  · have h := hall f
    simp only [partialSum_apply] at h
    exact h
  · funext l
    exact coeff_of_tendsto p e f a ha l

end InfiniteTorus

end CharacterBasis
