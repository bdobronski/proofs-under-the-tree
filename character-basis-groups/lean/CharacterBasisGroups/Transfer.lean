import CharacterBasisGroups.Basic

/-!
# Lemma 5.1 (`lem:transfer`): transfer of multiplier norms between character systems

The proof of `TransferStatement`. Let `P` (on `X`, frequencies `f j`) and `Q` (on `Y`, frequencies
`j`) be polynomials with the same coefficients, and let `Φ : ℂ → ℂ` be continuous. Then the moments
`∫ Φ(P) χ_{f j}` and `∫ Φ(Q) ψ_j` are equal, and `∫ Φ(P) χ_i = 0` for `i ∉ f(J)`, by the
Stone–Weierstrass theorem (`moment`, (5.1) in the paper). The rest is Hölder's inequality.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasisGroups

namespace TransferAux

section Basic

variable {I X : Type*} [AddCommGroup I] [MeasurableSpace X] {μ : Measure X} {χ : I → X → ℂ}

theorem map_zero (h : CharSystem μ χ) (x : X) : χ 0 x = 1 := by
  have h1 := h.map_add 0 0 x
  have h2 : χ 0 x ≠ 0 := by
    intro h0
    have := h.norm_eq_one 0 x
    simp [h0] at this
  rw [add_zero] at h1
  exact (mul_eq_left₀ h2).mp h1.symm

theorem map_neg (h : CharSystem μ χ) (i : I) (x : X) : χ (-i) x = conj (χ i x) := by
  have h1 := h.map_add i (-i) x
  rw [add_neg_cancel, map_zero h] at h1
  have h2 : χ i x * conj (χ i x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_eq_one]; simp
  have h3 : χ i x ≠ 0 := left_ne_zero_of_mul_eq_one h2
  exact mul_left_cancel₀ h3 (h1.symm.trans h2.symm)

open scoped Classical in
theorem integral_char [IsProbabilityMeasure μ] (h : CharSystem μ χ) (i : I) :
    ∫ x, χ i x ∂μ = if i = 0 then 1 else 0 := by
  split_ifs with hi
  · subst hi; simp [map_zero h]
  · exact h.integral_eq_zero i hi

/-- A polynomial is measurable. -/
theorem poly_measurable (h : CharSystem μ χ) {K : Type*} (S : Finset K) (g : K → I) (a : K → ℂ) :
    Measurable fun x => ∑ k ∈ S, a k * χ (g k) x :=
  Finset.measurable_fun_sum _ fun k _ => (h.measurable (g k)).const_mul _

/-- A polynomial is bounded by the sum of the absolute values of its coefficients. -/
theorem poly_bound (h : CharSystem μ χ) {K : Type*} (S : Finset K) (g : K → I) (a : K → ℂ)
    (x : X) : ‖∑ k ∈ S, a k * χ (g k) x‖ ≤ ∑ k ∈ S, ‖a k‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, h.norm_eq_one, mul_one]

end Basic

section Transfer

variable {I J X Y : Type*} [AddCommGroup I] [AddCommGroup J] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {χ : I → X → ℂ} {ψ : J → Y → ℂ}

/-- Pairs of polynomials with the same coefficients in the two systems. -/
def Pairs (χ : I → X → ℂ) (ψ : J → Y → ℂ) (f : J →+ I) : Submodule ℂ ((X → ℂ) × (Y → ℂ)) :=
  Submodule.span ℂ (Set.range fun j => ((χ (f j), ψ j) : (X → ℂ) × (Y → ℂ)))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem pairs_const (hχ : CharSystem μ χ) (hψ : CharSystem ν ψ) (f : J →+ I) (r : ℂ) :
    ((fun _ => r, fun _ => r) : (X → ℂ) × (Y → ℂ)) ∈ Pairs χ ψ f := by
  have h : ((χ (f 0), ψ 0) : (X → ℂ) × (Y → ℂ)) ∈ Pairs χ ψ f :=
    Submodule.subset_span ⟨0, rfl⟩
  convert Submodule.smul_mem _ r h using 1
  ext x
  · simp [map_zero hχ]
  · simp [map_zero hψ]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem pairs_mul (hχ : CharSystem μ χ) (hψ : CharSystem ν ψ) (f : J →+ I)
    {u v : (X → ℂ) × (Y → ℂ)} (hu : u ∈ Pairs χ ψ f) (hv : v ∈ Pairs χ ψ f) :
    u * v ∈ Pairs χ ψ f := by
  unfold Pairs at hu hv
  induction hu, hv using Submodule.span_induction₂ with
  | mem_mem u v hu hv =>
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    refine Submodule.subset_span ⟨i + j, ?_⟩
    ext x
    · simp [hχ.map_add]
    · simp [hψ.map_add]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | add_right _ _ _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem pairs_star (hχ : CharSystem μ χ) (hψ : CharSystem ν ψ) (f : J →+ I)
    {u : (X → ℂ) × (Y → ℂ)} (hu : u ∈ Pairs χ ψ f) : star u ∈ Pairs χ ψ f := by
  unfold Pairs at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    refine Submodule.subset_span ⟨-i, ?_⟩
    ext x
    · simp [map_neg hχ]
    · simp [map_neg hψ]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [star_add]; exact add_mem h1 h2
  | smul r _ _ h => rw [star_smul]; exact Submodule.smul_mem _ _ h

/-- The moments of a pair: equal in the two systems, and zero outside `f(J)`. -/
theorem pairs_moment (hχ : CharSystem μ χ) (hψ : CharSystem ν ψ) (f : J →+ I)
    (hf : Function.Injective f) {u : (X → ℂ) × (Y → ℂ)} (hu : u ∈ Pairs χ ψ f) :
    (∀ i, Integrable (fun x => u.1 x * χ i x) μ) ∧ (∀ j, Integrable (fun y => u.2 y * ψ j y) ν) ∧
    (∀ j, ∫ x, u.1 x * χ (f j) x ∂μ = ∫ y, u.2 y * ψ j y ∂ν) ∧
    (∀ i, i ∉ Set.range f → ∫ x, u.1 x * χ i x ∂μ = 0) := by
  classical
  unfold Pairs at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, rfl⟩ := hu
    refine ⟨fun i => ?_, fun j => ?_, fun j => ?_, fun i hi => ?_⟩
    · refine Integrable.of_bound ((hχ.measurable _).mul (hχ.measurable _)).aestronglyMeasurable 1
        (Eventually.of_forall fun x => ?_)
      simp [hχ.norm_eq_one]
    · refine Integrable.of_bound ((hψ.measurable _).mul (hψ.measurable _)).aestronglyMeasurable 1
        (Eventually.of_forall fun x => ?_)
      simp [hψ.norm_eq_one]
    · simp only [← hχ.map_add, ← hψ.map_add, integral_char hχ, integral_char hψ, ← _root_.map_add,
        map_eq_zero_iff f hf]
    · simp only [← hχ.map_add]
      refine hχ.integral_eq_zero _ fun h0 => hi ⟨-k, ?_⟩
      rw [_root_.map_neg]
      exact neg_eq_of_add_eq_zero_right h0
  | zero => simp
  | add u v _ _ h1 h2 =>
    obtain ⟨a1, a2, a3, a4⟩ := h1
    obtain ⟨b1, b2, b3, b4⟩ := h2
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul]
    refine ⟨fun i => (a1 i).add (b1 i), fun j => (a2 j).add (b2 j), fun j => ?_, fun i hi => ?_⟩
    · rw [integral_add (a1 _) (b1 _), integral_add (a2 _) (b2 _), a3, b3]
    · rw [integral_add (a1 _) (b1 _), a4 i hi, b4 i hi, add_zero]
  | smul r u _ h =>
    obtain ⟨a1, a2, a3, a4⟩ := h
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc]
    refine ⟨fun i => (a1 i).const_mul r, fun j => (a2 j).const_mul r, fun j => ?_, fun i hi => ?_⟩
    · rw [integral_const_mul, integral_const_mul, a3]
    · rw [integral_const_mul, a4 i hi, mul_zero]

/-- The map `F ↦ ∫ F(P) w` is continuous in the supremum norm. -/
theorem continuous_moment {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
    {s : Set ℂ} [CompactSpace s] {P w : Z → ℂ} (hP : Measurable P) (hPs : ∀ z, P z ∈ s)
    (hw : Measurable w) (hw1 : ∀ z, ‖w z‖ = 1) :
    Continuous fun F : C(s, ℂ) => ∫ z, F ⟨P z, hPs z⟩ * w z ∂ρ := by
  have hm (F : C(s, ℂ)) : Integrable (fun z => F ⟨P z, hPs z⟩ * w z) ρ := by
    refine Integrable.of_bound (((map_continuous F).measurable.comp
      (hP.subtype_mk (h := hPs))).mul hw).aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, hw1, mul_one]
    exact F.norm_coe_le_norm _
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun F G => ?_)
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hm F) (hm G), NNReal.coe_one, one_mul]
  refine (norm_integral_le_of_norm_le_const (C := ‖F - G‖) (Eventually.of_forall fun z => ?_)).trans
    (by simp)
  rw [← sub_mul, norm_mul, hw1, mul_one]
  exact (F - G).norm_coe_le_norm ⟨P z, hPs z⟩

/-- The main lemma, (5.1) in the paper: the moments of a continuous function of a polynomial do not
depend on the character system. -/
theorem moment (hχ : CharSystem μ χ) (hψ : CharSystem ν ψ) (f : J →+ I)
    (hf : Function.Injective f) (T : Finset J) (b : J → ℂ) {Φ : ℂ → ℂ} (hΦ : Continuous Φ) :
    (∀ j, ∫ x, Φ (∑ k ∈ T, b k * χ (f k) x) * χ (f j) x ∂μ =
      ∫ y, Φ (∑ k ∈ T, b k * ψ k y) * ψ j y ∂ν) ∧
    (∀ i, i ∉ Set.range f → ∫ x, Φ (∑ k ∈ T, b k * χ (f k) x) * χ i x ∂μ = 0) := by
  set P : X → ℂ := fun x => ∑ k ∈ T, b k * χ (f k) x with hP
  set Q : Y → ℂ := fun y => ∑ k ∈ T, b k * ψ k y with hQ
  have hPm : Measurable P := poly_measurable hχ T f b
  have hQm : Measurable Q := poly_measurable hψ T id b
  let s : Set ℂ := Metric.closedBall 0 (∑ k ∈ T, ‖b k‖)
  have : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hPs (x : X) : P x ∈ s := mem_closedBall_zero_iff.mpr (poly_bound hχ T f b x)
  have hQs (y : Y) : Q y ∈ s := mem_closedBall_zero_iff.mpr (poly_bound hψ T id b y)
  have hPQ : ((P, Q) : (X → ℂ) × (Y → ℂ)) ∈ Pairs χ ψ f := by
    have : ((P, Q) : (X → ℂ) × (Y → ℂ)) =
        ∑ k ∈ T, b k • ((χ (f k), ψ k) : (X → ℂ) × (Y → ℂ)) := by
      ext x
      · simp [hP, Prod.fst_sum, Finset.sum_apply]
      · simp [hQ, Prod.snd_sum, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  -- polynomials in `z, z̄`
  have hpoly : ∀ F ∈ StarAlgebra.adjoin ℂ {ContinuousMap.restrict s (.id ℂ)},
      ((fun x => F ⟨P x, hPs x⟩, fun y => F ⟨Q y, hQs y⟩) : (X → ℂ) × (Y → ℂ)) ∈ Pairs χ ψ f := by
    intro F hF
    induction hF using StarAlgebra.adjoin_induction with
    | mem F hF => obtain rfl := Set.mem_singleton_iff.mp hF; exact hPQ
    | algebraMap r => exact pairs_const hχ hψ f r
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact pairs_mul hχ hψ f h1 h2
    | star _ _ h => exact pairs_star hχ hψ f h
  have hdense (F : C(s, ℂ)) :
      F ∈ closure (StarAlgebra.adjoin ℂ {ContinuousMap.restrict s (.id ℂ)} : Set C(s, ℂ)) := by
    have : F ∈ StarAlgebra.elemental ℂ (ContinuousMap.restrict s (.id ℂ)) := by
      rw [ContinuousMap.elemental_id_eq_top]; trivial
    exact this
  let F : C(s, ℂ) := ⟨fun z => Φ z, hΦ.comp continuous_subtypeVal⟩
  constructor
  · intro j
    have hcl : IsClosed {F : C(s, ℂ) | ∫ x, F ⟨P x, hPs x⟩ * χ (f j) x ∂μ =
        ∫ y, F ⟨Q y, hQs y⟩ * ψ j y ∂ν} :=
      isClosed_eq (continuous_moment hPm hPs (hχ.measurable _) (hχ.norm_eq_one _))
        (continuous_moment hQm hQs (hψ.measurable _) (hψ.norm_eq_one _))
    exact closure_minimal
      (fun F hF => (pairs_moment hχ hψ f hf (hpoly F hF)).2.2.1 j) hcl (hdense F)
  · intro i hi
    have hcl : IsClosed {F : C(s, ℂ) | ∫ x, F ⟨P x, hPs x⟩ * χ i x ∂μ = 0} :=
      isClosed_eq (continuous_moment hPm hPs (hχ.measurable _) (hχ.norm_eq_one _))
        continuous_const
    exact closure_minimal
      (fun F hF => (pairs_moment hχ hψ f hf (hpoly F hF)).2.2.2 i hi) hcl (hdense F)

/-- Step 1: the `L^p` norms in the two systems are equal. -/
theorem eLpNorm_eq (hχ : CharSystem μ χ) (hψ : CharSystem ν ψ) (f : J →+ I)
    (hf : Function.Injective f) (T : Finset J) (b : J → ℂ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm (fun x => ∑ k ∈ T, b k * χ (f k) x) p μ =
      eLpNorm (fun y => ∑ k ∈ T, b k * ψ k y) p ν := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hΦ : Continuous fun z : ℂ => ((‖z‖ ^ p.toReal : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_norm.rpow_const fun _ => Or.inr hq.le)
  have h := (moment hχ hψ f hf T b hΦ).1 0
  simp only [_root_.map_zero, map_zero hχ, map_zero hψ, mul_one, integral_complex_ofReal,
    Complex.ofReal_inj] at h
  have h1 : MemLp (fun x => ∑ k ∈ T, b k * χ (f k) x) p μ :=
    MemLp.of_bound (poly_measurable hχ T f b).aestronglyMeasurable _
      (Eventually.of_forall (poly_bound hχ T f b))
  have h2 : MemLp (fun y => ∑ k ∈ T, b k * ψ k y) p ν :=
    MemLp.of_bound (poly_measurable hψ T id b).aestronglyMeasurable _
      (Eventually.of_forall (poly_bound hψ T id b))
  rw [h1.eLpNorm_eq_integral_rpow_norm hp0 hp, h2.eLpNorm_eq_integral_rpow_norm hp0 hp, h]

end Transfer

section Contraction

/-- `z ↦ |z|^{q-2} z̄`. -/
def dualF (q : ℝ) (z : ℂ) : ℂ := ((‖z‖ ^ (q - 2) : ℝ) : ℂ) * conj z

theorem norm_dualF {q : ℝ} (hq : 1 < q) (z : ℂ) : ‖dualF q z‖ = ‖z‖ ^ (q - 1) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dualF, Real.zero_rpow (by linarith : q - 1 ≠ 0)]
  · have h : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [dualF, norm_mul, Complex.norm_real, RCLike.norm_conj, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_add_one h.ne']
    congr 1; ring

theorem mul_dualF {q : ℝ} (hq : 1 < q) (z : ℂ) : z * dualF q z = ((‖z‖ ^ q : ℝ) : ℂ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dualF, Real.zero_rpow (by linarith : q ≠ 0)]
  · have h : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [dualF, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      ← Real.rpow_natCast, ← Real.rpow_add h]
    congr 2; push_cast; ring

theorem continuous_dualF {q : ℝ} (hq : 1 < q) : Continuous (dualF q) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : dualF q 0 = 0 := by simp [dualF]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_dualF hq]
    have : Continuous fun z : ℂ => ‖z‖ ^ (q - 1) :=
      continuous_norm.rpow_const fun _ => Or.inr (by linarith)
    simpa [Real.zero_rpow (by linarith : q - 1 ≠ 0)] using this.tendsto 0
  · exact (Complex.continuous_ofReal.continuousAt.comp
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hz)))).mul
      Complex.continuous_conj.continuousAt

variable {I J X Y : Type*} [AddCommGroup I] [AddCommGroup J] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {χ : I → X → ℂ} {ψ : J → Y → ℂ}

/-- Step 2: the truncation to the frequencies in the subgroup `f(J)` is a contraction on `L^p`. -/
theorem contraction (hχ : CharSystem μ χ) (hψ : CharSystem ν ψ) (f : J →+ I)
    (hf : Function.Injective f) (S : Finset I) (a : I → ℂ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) :
    eLpNorm (fun x => ∑ k ∈ S.preimage f hf.injOn, a (f k) * χ (f k) x) p μ ≤
      eLpNorm (fun x => ∑ k ∈ S, a k * χ k x) p μ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  set q := p.toReal with hqdef
  have hq : 1 < q := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr hp1
  set T := S.preimage f hf.injOn
  set P : X → ℂ := fun x => ∑ k ∈ T, a (f k) * χ (f k) x with hP
  set g : X → ℂ := fun x => ∑ k ∈ S, a k * χ k x with hg
  have hPm : Measurable P := poly_measurable hχ T f fun k => a (f k)
  have hgm : Measurable g := poly_measurable hχ S id a
  have hPb := poly_bound hχ T f fun k => a (f k)
  have hgb := poly_bound hχ S id a
  have hdm : Measurable fun x => dualF q (P x) := (continuous_dualF hq).measurable.comp hPm
  set M := ∑ k ∈ T, ‖a (f k)‖
  have hdb (x : X) : ‖dualF q (P x)‖ ≤ M ^ (q - 1) := by
    rw [norm_dualF hq]
    exact Real.rpow_le_rpow (norm_nonneg _) (hPb x) (by linarith)
  have hPL (r : ℝ≥0∞) : MemLp P r μ :=
    MemLp.of_bound hPm.aestronglyMeasurable _ (Eventually.of_forall hPb)
  have hgL (r : ℝ≥0∞) : MemLp g r μ :=
    MemLp.of_bound hgm.aestronglyMeasurable _ (Eventually.of_forall hgb)
  have hdL (r : ℝ≥0∞) : MemLp (fun x => dualF q (P x)) r μ :=
    MemLp.of_bound hdm.aestronglyMeasurable _ (Eventually.of_forall hdb)
  have hint (i : I) : Integrable (fun x => dualF q (P x) * χ i x) μ := by
    refine Integrable.of_bound (hdm.mul (hχ.measurable i)).aestronglyMeasurable (M ^ (q - 1))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, hχ.norm_eq_one, mul_one]
    exact hdb x
  have hP' (x : X) : P x = ∑ k ∈ S, (Set.range f).indicator a k * χ k x := by
    rw [hP, ← Finset.sum_preimage f S hf.injOn
      (fun k => (Set.range f).indicator a k * χ k x) (fun k _ hk => by simp [hk])]
    exact Finset.sum_congr rfl fun k _ => by simp
  -- `∫ g h = ∫ P h`
  have key : ∫ x, g x * dualF q (P x) ∂μ = ∫ x, P x * dualF q (P x) ∂μ := by
    have e (c : I → ℂ) (x : X) : (∑ k ∈ S, c k * χ k x) * dualF q (P x) =
        ∑ k ∈ S, c k * (dualF q (P x) * χ k x) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    have h1 : ∫ x, g x * dualF q (P x) ∂μ =
        ∑ k ∈ S, a k * ∫ x, dualF q (P x) * χ k x ∂μ := by
      simp_rw [hg, e a]
      rw [integral_finsetSum _ fun k _ => (hint k).const_mul _]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    have h2 : ∫ x, P x * dualF q (P x) ∂μ =
        ∑ k ∈ S, (Set.range f).indicator a k * ∫ x, dualF q (P x) * χ k x ∂μ := by
      have : ∀ x, P x * dualF q (P x) =
          ∑ k ∈ S, (Set.range f).indicator a k * (dualF q (P x) * χ k x) := fun x => by
        rw [← e, ← hP']
      simp_rw [this]
      rw [integral_finsetSum _ fun k _ => (hint k).const_mul _]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    rw [h1, h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ Set.range f
    · rw [Set.indicator_of_mem hk]
    · rw [(moment hχ hψ f hf T (fun k => a (f k)) (continuous_dualF hq)).2 k hk, mul_zero, mul_zero]
  set A := ∫ x, ‖P x‖ ^ q ∂μ with hA
  set B := ∫ x, ‖g x‖ ^ q ∂μ with hB
  have hA0 : 0 ≤ A := integral_nonneg fun x => by positivity
  have hB0 : 0 ≤ B := integral_nonneg fun x => by positivity
  have hconj := Real.HolderConjugate.conjExponent hq
  set q' := q.conjExponent
  have hAB : A ≤ B ^ (1 / q) * A ^ (1 / q') := by
    have h1 : ((A : ℝ) : ℂ) = ∫ x, g x * dualF q (P x) ∂μ := by
      rw [key, hA, ← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall fun x => (mul_dualF hq _).symm)
    have h2 : A = ‖∫ x, g x * dualF q (P x) ∂μ‖ := by
      rw [← h1, Complex.norm_real, Real.norm_of_nonneg hA0]
    have h3 : ∫ x, ‖dualF q (P x)‖ ^ q' ∂μ = A := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [norm_dualF hq]
      rw [← Real.rpow_mul (norm_nonneg _), hconj.sub_one_mul_conj]
    calc A = ‖∫ x, g x * dualF q (P x) ∂μ‖ := h2
      _ ≤ ∫ x, ‖g x * dualF q (P x)‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ x, ‖g x‖ * ‖dualF q (P x)‖ ∂μ := by simp only [norm_mul]
      _ ≤ _ := integral_mul_norm_le_Lp_mul_Lq hconj (hgL _) (hdL _)
      _ = B ^ (1 / q) * A ^ (1 / q') := by rw [h3]
  have hfin : A ^ q⁻¹ ≤ B ^ q⁻¹ := by
    rcases hA0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by positivity)]
      positivity
    · have hpos : 0 < A ^ (1 / q') := Real.rpow_pos_of_pos h0 _
      refine le_of_mul_le_mul_right ?_ hpos
      calc A ^ q⁻¹ * A ^ (1 / q') = A := by
            rw [← Real.rpow_add h0, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
        _ ≤ _ := by simpa only [one_div] using hAB
  rw [MemLp.eLpNorm_eq_integral_rpow_norm hp0 hp (hPL p),
    MemLp.eLpNorm_eq_integral_rpow_norm hp0 hp (hgL p)]
  exact ENNReal.ofReal_le_ofReal hfin

end Contraction

end TransferAux

/-- **Lemma 5.1** (`lem:transfer`): bounds for multipliers are transferred along an injective
homomorphism of the index groups. -/
theorem transferStatement : TransferStatement.{u, v, w, z} := by
  intro I J X Y _ _ _ _ μ ν _ _ χ ψ hχ hψ f hf p C E hp1 hp hE S a
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hsum (x : X) : ∑ k ∈ S, (f '' E).indicator a k * χ k x =
      ∑ k ∈ S.preimage f hf.injOn, E.indicator (fun j => a (f j)) k * χ (f k) x := by
    classical
    rw [← Finset.sum_preimage f S hf.injOn (fun k => (f '' E).indicator a k * χ k x)
      (fun k _ hk => by
        rw [Set.indicator_of_notMem (fun h => hk (Set.image_subset_range _ _ h)), zero_mul])]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ E
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem (Set.mem_image_of_mem f hk)]
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem (by simpa [hf.eq_iff] using hk)]
  simp_rw [hsum]
  rw [TransferAux.eLpNorm_eq hχ hψ f hf _ _ hp0 hp.ne]
  refine (hE (S.preimage f hf.injOn) fun j => a (f j)).trans ?_
  rw [← TransferAux.eLpNorm_eq hχ hψ f hf _ _ hp0 hp.ne]
  gcongr
  exact TransferAux.contraction hχ hψ f hf S a hp1 hp.ne

end CharacterBasisGroups
