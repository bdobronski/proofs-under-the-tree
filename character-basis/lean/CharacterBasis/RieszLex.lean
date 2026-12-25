import CharacterBasis.LexArithmetic
import CharacterBasis.Tree

/-!
# Lexicographic half-spaces

Lemma 2.3 of the paper. The one-dimensional theorem of M. Riesz enters as the explicit hypothesis
`RieszBound p ρ`; it is proved in `CharacterBasis.Riesz`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-! ## Lemma 2.3 (`lem:lex`): the norm of `P_w`

`P_w` is the multiplier with symbol `𝟏_{y ≥_lex w}`. Lemma 2.3 says that
`P_w g = χ_w P_0(χ_{-w} g)` and `‖P_w‖_{L^p → L^p} ≤ ρ_p`, where `ρ_p` is the norm of the
one-dimensional Riesz projection. The finiteness of `ρ_p` for `1 < p < ∞` is the classical theorem
of M. Riesz. Here it enters as an explicit hypothesis `RieszBound p ρ`; it is proved as
`rieszTheorem`. The identity `P_w g = χ_w P_0(χ_{-w} g)` does not require the hypothesis. -/

section RieszLex

/-- **The inequality of M. Riesz with constant `ρ`.**
`RieszBound p ρ` says that the Riesz projection onto the frequencies `k ≥ 0` on the
ONE-DIMENSIONAL torus has `L^p` norm at most `ρ` on trigonometric polynomials: for every finite
`S ⊂ ℤ` and coefficients `a_k ∈ ℂ`
`‖∑_{k ∈ S, k ≥ 0} a_k e^{2πiks}‖_p ≤ ρ ‖∑_{k ∈ S} a_k e^{2πiks}‖_p`.
For every `1 < p < ∞` such a `ρ` exists (M. Riesz); the smallest one is `ρ_p` of the paper. For
`p = 1` and `p = ∞` there is no such `ρ`. The value `ρ_p = 1/sin(π/p)` is not used anywhere. -/
def RieszBound (p : ℝ≥0∞) [Fact (1 ≤ p)] (ρ : ℝ) : Prop :=
  ∀ (S : Finset ℤ) (a : ℤ → ℂ),
    ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ
        (∑ k ∈ S with 0 ≤ k, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ)))‖ ≤
      ρ * ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ
        (∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ)))‖

/-- Trigonometric polynomial on `𝕋^n`: a finite linear combination of characters
(Conventions). -/
def IsTrigPoly {n : ℕ} (f : C(Fin n → UnitAddCircle, ℂ)) : Prop :=
  ∃ (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ), f = ∑ y ∈ S, a y • charN y

/-- `\hat f(y) = ∫ f \overline{χ_y}` for a continuous function `f` on `𝕋^n` (Conventions). -/
def fhat {n : ℕ} (f : C(Fin n → UnitAddCircle, ℂ)) (y : Fin n → ℤ) : ℂ :=
  ∫ x, f x * conj (charN y x) ∂haarN n

/-- `P_w f = ∑_y 𝟏_{y ≥_lex w} \hat f(y) χ_y`: the multiplier with symbol `𝟏_{y ≥_lex w}` on
trigonometric polynomials `f` (for these the sum is finite; for other `f` the definition is
irrelevant). The lexicographic order is `toLex`, as in the section `LexArithmetic`. -/
def lexProj {n : ℕ} (w : Fin n → ℤ) (f : C(Fin n → UnitAddCircle, ℂ)) :
    C(Fin n → UnitAddCircle, ℂ) :=
  ∑ᶠ y : Fin n → ℤ, (if toLex y ≥ toLex w then fhat f y else 0) • charN y

lemma fhat_sum {n : ℕ} (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (y : Fin n → ℤ) :
    fhat (∑ z ∈ S, a z • charN z) y = if y ∈ S then a y else 0 := by
  classical
  have h : fhat (∑ z ∈ S, a z • charN z) y =
      coeff (haarN n) 1 (charN y) (ContinuousMap.toLp 1 (haarN n) ℂ (∑ z ∈ S, a z • charN z)) :=
    (coeff_toLp _ _ _ _).symm
  rw [h]
  simp only [map_sum, map_smul, coeff_toLp, integral_charN_mul_conj, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq']

/-- On the polynomial `∑_{y ∈ S} a_y χ_y` the operator `P_w` keeps the terms with
`y ≥_lex w`. -/
private lemma lexProj_sum {n : ℕ} (w : Fin n → ℤ) (S : Finset (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) :
    lexProj w (∑ y ∈ S, a y • charN y) = ∑ y ∈ S with toLex y ≥ toLex w, a y • charN y := by
  classical
  rw [lexProj, finsum_eq_sum_of_support_subset (s := S), Finset.sum_filter]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [fhat_sum]
    simp only [hy, ite_true, ite_smul, zero_smul]
  · intro y hy
    by_contra hyS
    refine hy ?_
    have hyS : y ∉ S := hyS
    simp only [fhat_sum, hyS, ite_false, ite_self, zero_smul]

lemma charN_add {n : ℕ} (y z : Fin n → ℤ) : charN (y + z) = charN y * charN z := by
  ext x
  exact UnitAddTorus.mFourier_add

lemma norm_charN_apply {n : ℕ} (y : Fin n → ℤ) (x : Fin n → UnitAddCircle) :
    ‖charN y x‖ = 1 := by
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod,
    AddCircle.fourier_apply, Circle.norm_coe, Finset.prod_const_one]

private lemma toLex_sub_nonneg {n : ℕ} (y w : Fin n → ℤ) :
    toLex (y - w) ≥ toLex (0 : Fin n → ℤ) ↔ toLex y ≥ toLex w := by
  rw [toLex_sub, toLex_zero, ge_iff_le, ge_iff_le, sub_nonneg]

/-- `‖g‖_p^p = ∫ |g|^p` for a continuous function `g`. -/
lemma norm_toLp_rpow {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (g : C(X, ℂ)) :
    ‖ContinuousMap.toLp p μ ℂ g‖ ^ p.toReal = ∫ x, ‖g x‖ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hae := ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ g
  have hint : 0 ≤ ∫ x, ‖g x‖ ^ p.toReal ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, eLpNorm_congr_ae hae,
    MemLp.eLpNorm_eq_integral_rpow_norm hp0 hp ((memLp_congr_ae hae).1 (Lp.memLp _)),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint _), Real.rpow_inv_rpow hint hP.ne']

/-- The point `θ + s v` of the line with direction `v ∈ ℤ^n`. -/
private def line {n : ℕ} (v : Fin n → ℤ) (θ : Fin n → UnitAddCircle) (s : UnitAddCircle) :
    Fin n → UnitAddCircle := θ + fun l => v l • s

private lemma continuous_line {n : ℕ} (v : Fin n → ℤ) :
    Continuous fun q : (Fin n → UnitAddCircle) × UnitAddCircle => line v q.1 q.2 := by
  unfold line
  fun_prop

/-- `χ_y(θ + s v) = χ_y(θ) e^{2πi s (y·v)}`. -/
lemma charN_line {n : ℕ} (y v : Fin n → ℤ) (θ : Fin n → UnitAddCircle)
    (s : UnitAddCircle) :
    charN y (line v θ s) = charN y θ * AddCircle.fourier (∑ l, y l * v l) s := by
  have hsum : ∀ (t : Finset (Fin n)), AddCircle.fourier (∑ l ∈ t, y l * v l) s =
      ∏ l ∈ t, AddCircle.fourier (y l * v l) s := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, Finset.prod_empty, AddCircle.fourier_zero]
    | cons i t hi ih => rw [Finset.sum_cons, Finset.prod_cons, AddCircle.fourier_add, ih]
  rw [hsum]
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, line, Pi.add_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, mul_smul]

/-- Fubini and invariance of Haar measure: `∫ G = ∫ (∫ G(θ + s v) ds) dθ`. -/
private lemma integral_eq_integral_line {n : ℕ} (v : Fin n → ℤ) {G : (Fin n → UnitAddCircle) → ℝ}
    (hG : Continuous G) :
    Integrable (fun θ => ∫ s, G (line v θ s) ∂AddCircle.haarAddCircle) (haarN n) ∧
    ∫ θ, G θ ∂haarN n = ∫ θ, ∫ s, G (line v θ s) ∂AddCircle.haarAddCircle ∂haarN n := by
  have : (haarN n).IsAddRightInvariant := by unfold haarN; infer_instance
  have hint : Integrable (Function.uncurry fun θ s => G (line v θ s))
      ((haarN n).prod (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
    (hG.comp (continuous_line v)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  simp only [line, integral_add_right_eq_self, integral_const, probReal_univ, one_smul]

lemma RieszBound.nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ}
    (hR : RieszBound p ρ) : 0 ≤ ρ := by
  have h := hR {0} fun _ => 1
  have hP : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hs : ({0} : Finset ℤ).filter (fun k => 0 ≤ k) = {0} := by decide
  rw [hs] at h
  set u := ContinuousMap.toLp p AddCircle.haarAddCircle ℂ
    (∑ k ∈ ({0} : Finset ℤ), (1 : ℂ) • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) with hu
  have h1 : ‖u‖ ^ p.toReal = 1 := by
    rw [hu, norm_toLp_rpow _ hp]
    simp only [Finset.sum_singleton, one_smul, AddCircle.fourier_zero, norm_one, Real.one_rpow,
      integral_const, probReal_univ]
  have h2 : 0 < ‖u‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0, Real.zero_rpow hP.ne'] at h1
    exact zero_ne_one h1
  exact zero_le_one.trans (le_of_mul_le_mul_right (by rwa [one_mul]) h2)

/-- `RieszBound` for sums indexed by an arbitrary finite set, with repeated frequencies
`m i`. -/
lemma RieszBound.sum {p : ℝ≥0∞} [Fact (1 ≤ p)] {ρ : ℝ} (hR : RieszBound p ρ)
    {ι : Type*} (S : Finset ι) (m : ι → ℤ) (c : ι → ℂ) :
    ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ
        (∑ i ∈ S with 0 ≤ m i, c i • (AddCircle.fourier (m i) : C(UnitAddCircle, ℂ)))‖ ≤
      ρ * ‖ContinuousMap.toLp p AddCircle.haarAddCircle ℂ
        (∑ i ∈ S, c i • (AddCircle.fourier (m i) : C(UnitAddCircle, ℂ)))‖ := by
  classical
  have key : ∀ u : ℤ → C(UnitAddCircle, ℂ),
      ∑ k ∈ S.image m, (∑ i ∈ S with m i = k, c i) • u k = ∑ i ∈ S, c i • u (m i) := by
    intro u
    rw [← Finset.sum_fiberwise_of_maps_to (g := m) (t := S.image m)
      fun i hi => Finset.mem_image_of_mem m hi]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  have h := hR (S.image m) fun k => ∑ i ∈ S with m i = k, c i
  have h1 := key fun k => if 0 ≤ k then AddCircle.fourier k else 0
  simp only [smul_ite, smul_zero, ← Finset.sum_filter] at h1
  rwa [h1, key] at h

/-- The bound for `P_0` on sums: the core of the proof of Lemma 2.3 (restriction to the lines
`s ↦ θ + s v`, `v = lexVec K n`). -/
private lemma norm_sum_nonneg_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ}
    (hR : RieszBound p ρ) {n : ℕ} (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    ‖ContinuousMap.toLp p (haarN n) ℂ
        (∑ y ∈ S with toLex y ≥ toLex (0 : Fin n → ℤ), a y • charN y)‖ ≤
      ρ * ‖ContinuousMap.toLp p (haarN n) ℂ (∑ y ∈ S, a y • charN y)‖ := by
  have hρ := hR.nonneg hp
  have hP : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  -- `K` bounds the spectrum, `v` is the vector from the paper
  let K : ℕ := S.sup absMax
  let v : Fin n → ℤ := lexVec K n
  have hK : ∀ y ∈ S, ∀ l, |y l| ≤ (K : ℤ) := fun y hy l =>
    (Construction.abs_le_absMax y l).trans (by exact_mod_cast Finset.le_sup (f := absMax) hy)
  have hS : S.filter (fun y => toLex y ≥ toLex (0 : Fin n → ℤ)) =
      S.filter (fun y => 0 ≤ ∑ l, y l * v l) :=
    Finset.filter_congr fun y hy => toLex_nonneg_iff_sum_mul_lexVec_nonneg K y (hK y hy)
  rw [hS]
  set F₀ := ∑ y ∈ S with 0 ≤ ∑ l, y l * v l, a y • charN y with hF₀
  set F := ∑ y ∈ S, a y • charN y with hF
  have hcont : ∀ g : C(Fin n → UnitAddCircle, ℂ), Continuous fun θ => ‖g θ‖ ^ p.toReal :=
    fun g => g.continuous.norm.rpow_const fun _ => .inr hP.le
  -- on the line `s ↦ θ + s v` the function is a polynomial in one variable
  have hline : ∀ (A : Finset (Fin n → ℤ)) (θ : Fin n → UnitAddCircle) (s : UnitAddCircle),
      (∑ y ∈ A, a y • charN y) (line v θ s) =
      (∑ y ∈ A, (a y * charN y θ) •
        (AddCircle.fourier (∑ l, y l * v l) : C(UnitAddCircle, ℂ))) s := by
    intro A θ s
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      charN_line, smul_eq_mul, mul_assoc]
  -- the Riesz inequality on each line
  have hθ : ∀ θ : Fin n → UnitAddCircle,
      ∫ s, ‖F₀ (line v θ s)‖ ^ p.toReal ∂AddCircle.haarAddCircle ≤
      ρ ^ p.toReal * ∫ s, ‖F (line v θ s)‖ ^ p.toReal ∂AddCircle.haarAddCircle := by
    intro θ
    simp only [hF₀, hF, hline]
    rw [← norm_toLp_rpow _ hp, ← norm_toLp_rpow _ hp, ← Real.mul_rpow hρ (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hR.sum S _ _) hP.le
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _)) hP).mp ?_
  rw [Real.mul_rpow hρ (norm_nonneg _), norm_toLp_rpow _ hp, norm_toLp_rpow _ hp]
  obtain ⟨hi₀, he₀⟩ := integral_eq_integral_line v (hcont F₀)
  obtain ⟨hi, he⟩ := integral_eq_integral_line v (hcont F)
  rw [he₀, he, ← integral_const_mul]
  exact integral_mono hi₀ (hi.const_mul _) hθ

private lemma norm_toLp_charN_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (w : Fin n → ℤ)
    (g : C(Fin n → UnitAddCircle, ℂ)) :
    ‖ContinuousMap.toLp p (haarN n) ℂ (charN w * g)‖ = ‖ContinuousMap.toLp p (haarN n) ℂ g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp _ _),
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp _ _)]
  congr 1
  refine eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (.of_forall fun x => ?_)
  rw [mul_apply, norm_mul, norm_charN_apply, one_mul]

lemma charN_mul_sum {n : ℕ} (w : Fin n → ℤ) (S : Finset (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) :
    charN (-w) * ∑ y ∈ S, a y • charN y =
      ∑ z ∈ S.map (Equiv.subRight w).toEmbedding, a (z + w) • charN z := by
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_add_cancel]
  rw [mul_smul_comm, ← charN_add, neg_add_eq_sub]

lemma span_charN_topologicalClosure {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    (Submodule.span ℂ (Set.range fun y : Fin n → ℤ =>
      ContinuousMap.toLp p (haarN n) ℂ (charN y))).topologicalClosure = ⊤ := by
  simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def, charN] using
    (ContinuousMap.toLp_denseRange ℂ (haarN n) ℂ hp).topologicalClosure_map_submodule
      UnitAddTorus.span_mFourier_closure_eq_top

/-- Sanity check: `P_w χ_y = χ_y` for `y ≥_lex w` and `P_w χ_y = 0` otherwise. -/
theorem lexProj_charN {n : ℕ} (w y : Fin n → ℤ) :
    lexProj w (charN y) = if toLex y ≥ toLex w then charN y else 0 := by
  have h := lexProj_sum w {y} fun _ => 1
  rw [Finset.sum_singleton, one_smul, Finset.sum_filter, Finset.sum_singleton, one_smul] at h
  exact h

/-- **Lemma 2.3, the identity** (no assumptions): `P_w g = χ_w P_0(χ_{-w} g)` for trigonometric
polynomials `g`. -/
theorem lexProj_eq_mul_lexProj_zero {n : ℕ} (w : Fin n → ℤ) {g : C(Fin n → UnitAddCircle, ℂ)}
    (hg : IsTrigPoly g) : lexProj w g = charN w * lexProj 0 (charN (-w) * g) := by
  obtain ⟨S, a, rfl⟩ := hg
  rw [charN_mul_sum, lexProj_sum, lexProj_sum, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_add_cancel, toLex_sub_nonneg]
  split_ifs
  · rw [mul_smul_comm, ← charN_add, add_sub_cancel]
  · rw [mul_zero]

/-- **Lemma 2.3, the bound on polynomials** (hypothesis: `RieszBound p ρ`).
`‖P_w f‖_p ≤ ρ ‖f‖_p` for every `n`, `w ∈ ℤ^n` and trigonometric polynomial `f`, with the same
constant `ρ` as in dimension one. -/
theorem norm_lexProj_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ} (hR : RieszBound p ρ)
    {n : ℕ} (w : Fin n → ℤ) {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) :
    ‖ContinuousMap.toLp p (haarN n) ℂ (lexProj w f)‖ ≤
      ρ * ‖ContinuousMap.toLp p (haarN n) ℂ f‖ := by
  rw [lexProj_eq_mul_lexProj_zero w hf, norm_toLp_charN_mul]
  obtain ⟨S, a, rfl⟩ := hf
  rw [← norm_toLp_charN_mul (-w) (∑ y ∈ S, a y • charN y), charN_mul_sum, lexProj_sum]
  exact norm_sum_nonneg_le hp hR _ _

/-- **Lemma 2.3, the operator on all of `L^p(𝕋^n)`** (hypothesis: `RieszBound p ρ`).
There is a bounded operator `Q` on `L^p(𝕋^n)` which has symbol `𝟏_{y ≥_lex w}` on characters,
agrees with `P_w` on trigonometric polynomials and satisfies `‖Q‖ ≤ ρ`. -/
theorem exists_lexProjLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ} (hR : RieszBound p ρ)
    {n : ℕ} (w : Fin n → ℤ) :
    ∃ Q : Lp ℂ p (haarN n) →L[ℂ] Lp ℂ p (haarN n),
      (∀ y, Q (ContinuousMap.toLp p (haarN n) ℂ (charN y)) =
        if toLex y ≥ toLex w then ContinuousMap.toLp p (haarN n) ℂ (charN y) else 0) ∧
      (∀ f, IsTrigPoly f → Q (ContinuousMap.toLp p (haarN n) ℂ f) =
        ContinuousMap.toLp p (haarN n) ℂ (lexProj w f)) ∧
      ‖Q‖ ≤ ρ := by
  let e : ((Fin n → ℤ) →₀ ℂ) →ₗ[ℂ] Lp ℂ p (haarN n) :=
    Finsupp.linearCombination ℂ fun y => ContinuousMap.toLp p (haarN n) ℂ (charN y)
  let q : ((Fin n → ℤ) →₀ ℂ) →ₗ[ℂ] Lp ℂ p (haarN n) :=
    Finsupp.linearCombination ℂ fun y =>
      if toLex y ≥ toLex w then ContinuousMap.toLp p (haarN n) ℂ (charN y) else 0
  have hdense : DenseRange e := by
    have h := span_charN_topologicalClosure hp n
    rw [← Finsupp.range_linearCombination] at h
    have h2 := Submodule.dense_iff_topologicalClosure_eq_top.mpr h
    rwa [LinearMap.coe_range] at h2
  have he : ∀ a, e a = ContinuousMap.toLp p (haarN n) ℂ (∑ y ∈ a.support, a y • charN y) := by
    intro a
    simp only [e, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  have hq : ∀ a, q a =
      ContinuousMap.toLp p (haarN n) ℂ (lexProj w (∑ y ∈ a.support, a y • charN y)) := by
    intro a
    simp only [q, Finsupp.linearCombination_apply, Finsupp.sum, lexProj_sum, Finset.sum_filter,
      map_sum, smul_ite, smul_zero, apply_ite (ContinuousMap.toLp p (haarN n) ℂ), map_smul,
      map_zero]
  have hbound : ∀ a, ‖q a‖ ≤ ρ * ‖e a‖ := by
    intro a
    rw [he, hq]
    exact norm_lexProj_le hp hR w ⟨_, _, rfl⟩
  have hext : ∀ a, q.extendOfNorm e (e a) = q a := LinearMap.extendOfNorm_eq hdense ⟨ρ, hbound⟩
  have hchar : ∀ y, q.extendOfNorm e (ContinuousMap.toLp p (haarN n) ℂ (charN y)) =
      if toLex y ≥ toLex w then ContinuousMap.toLp p (haarN n) ℂ (charN y) else 0 := by
    intro y
    have h := hext (Finsupp.single y 1)
    simpa only [e, q, Finsupp.linearCombination_single, one_smul] using h
  refine ⟨q.extendOfNorm e, hchar, ?_,
    LinearMap.opNorm_extendOfNorm_le hdense (hR.nonneg hp) hbound⟩
  rintro f ⟨S, a, rfl⟩
  rw [lexProj_sum, Finset.sum_filter]
  simp only [map_sum, map_smul, hchar, smul_ite, smul_zero,
    apply_ite (ContinuousMap.toLp p (haarN n) ℂ), map_zero]

/-- Sanity check: a bounded operator on `L^p(𝕋^n)`, `p < ∞`, is determined by its values on
characters. Hence the `Q` of `exists_lexProjLp` is unique. -/
theorem eq_of_eq_on_charN {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {n : ℕ}
    {Q Q' : Lp ℂ p (haarN n) →L[ℂ] Lp ℂ p (haarN n)}
    (h : ∀ y, Q (ContinuousMap.toLp p (haarN n) ℂ (charN y)) =
      Q' (ContinuousMap.toLp p (haarN n) ℂ (charN y))) : Q = Q' := by
  refine ContinuousLinearMap.ext_on (s := Set.range fun y : Fin n → ℤ =>
    ContinuousMap.toLp p (haarN n) ℂ (charN y)) ?_ ?_
  · exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (span_charN_topologicalClosure hp n)
  · rintro _ ⟨y, rfl⟩
    exact h y

end RieszLex

end CharacterBasis
