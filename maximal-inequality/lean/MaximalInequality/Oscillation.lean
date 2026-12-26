import MaximalInequality.WeakType

/-!
# Oscillation of the Carleson operator on an interval

For an interval `Q = [z, z + δ)` write `f = f₁ + f₂`, `f₂ = f 𝟏_{|y-z| ≥ 3δ}`. Then on `Q`
`|T f - T f₂(z)| ≤ T f₁ + C W`, where `W` bounds the averages of `|f|` over balls with centre `z` and
radius `≥ δ`. The kernel is smooth in the first variable, uniformly with respect to the modulation, and
the truncation `r` is the same at both points.

* `T_add_le`: subadditivity for locally integrable functions;
* `far_T`: `T g x ≤ T g z + C W` for `g` vanishing near `x` and `z`;
* `osc_T`: description of the oscillation of `T f` on `Q`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace MaximalInequality

/-- The integrand in `T`. -/
def ker (n : ℤ) (x : ℝ) (y : ℝ) : ℂ := K x y * Complex.exp (Complex.I * n * y)

theorem norm_ker (n : ℤ) (x y : ℝ) : ‖ker n x y‖ = ‖K x y‖ := by
  have h : Complex.I * n * y = ((n * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [ker, norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem measurable_ker (n : ℤ) (x : ℝ) : Measurable (ker n x) := by
  have h : Measurable (K x) := Hilbert_kernel_measurable.of_uncurry_left
  exact h.mul (by fun_prop)

/-- The annulus `r < |x - y| < 1`. -/
def ring' (x r : ℝ) : Set ℝ := {y | dist x y ∈ Set.Ioo r 1}

theorem measurableSet_ring' (x r : ℝ) : MeasurableSet (ring' x r) := annulus_measurableSet

theorem T_eq (f : ℝ → ℂ) (x : ℝ) : T f x = ⨆ (n : ℤ) (r : ℝ) (_ : 0 < r) (_ : r < 1),
    ‖∫ y in ring' x r, f y * ker n x y‖ₑ := by
  simp only [T, carlesonOperatorReal, ring', ker, mul_assoc]

theorem le_T (f : ℝ → ℂ) (x : ℝ) (n : ℤ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ‖∫ y in ring' x r, f y * ker n x y‖ₑ ≤ T f x := by
  rw [T_eq]
  exact le_iSup_of_le n (le_iSup_of_le r (le_iSup_of_le h0 (le_iSup_of_le h1 le_rfl)))

theorem T_le {f : ℝ → ℂ} {x : ℝ} {c : ℝ≥0∞} (h : ∀ (n : ℤ) (r : ℝ), 0 < r → r < 1 →
    ‖∫ y in ring' x r, f y * ker n x y‖ₑ ≤ c) : T f x ≤ c := by
  rw [T_eq]
  exact iSup_le fun n => iSup_le fun r => iSup_le fun h0 => iSup_le fun h1 => h n r h0 h1

theorem norm_K_le (x y : ℝ) : ‖K x y‖ ≤ 2 / |x - y| := by
  refine Hilbert_kernel_bound.trans (le_of_eq ?_)
  rw [Real.rpow_two]
  ring

theorem integrableOn_ker {f : ℝ → ℂ} (hf : LocallyIntegrable f) (n : ℤ) {x r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y => f y * ker n x y) (ring' x r) := by
  have h1 : IntegrableOn f (ring' x r) := by
    refine (hf.integrableOn_isCompact (isCompact_closedBall x 1)).mono_set fun y hy => ?_
    rw [Metric.mem_closedBall, dist_comm]
    exact hy.2.le
  refine Integrable.mul_bdd (c := 2 / r) h1 (measurable_ker n x).aestronglyMeasurable ?_
  refine (ae_restrict_iff' (measurableSet_ring' x r)).mpr (.of_forall fun y hy => ?_)
  rw [norm_ker]
  refine (norm_K_le x y).trans (div_le_div_of_nonneg_left zero_le_two hr ?_)
  have := hy.1.le
  rwa [Real.dist_eq] at this

theorem T_add_le {f g : ℝ → ℂ} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) (x : ℝ) :
    T (fun y => f y + g y) x ≤ T f x + T g x := by
  refine T_le fun n r h0 h1 => ?_
  have e : ∫ y in ring' x r, (f y + g y) * ker n x y =
      (∫ y in ring' x r, f y * ker n x y) + ∫ y in ring' x r, g y * ker n x y := by
    rw [← integral_add (integrableOn_ker hf n h0) (integrableOn_ker hg n h0)]
    simp only [add_mul]
  rw [e]
  exact (eNorm_add_le _ _).trans (add_le_add (le_T f x n h0 h1) (le_T g x n h0 h1))

theorem T_neg (f : ℝ → ℂ) (x : ℝ) : T (fun y => -f y) x = T f x := by
  simp only [T_eq, neg_mul, integral_neg, eNorm_neg]

/-- Regularity in the first variable. -/
theorem norm_K_sub_le {x z y : ℝ} (h : 2 * |x - z| ≤ |x - y|) :
    ‖K x y - K z y‖ ≤ 2 ^ 8 * (|x - z| / |x - y| ^ 2) := by
  have h1 := Hilbert_kernel_regularity (x := y) (y := x) (y' := z) (by rwa [abs_sub_comm y x])
  rw [Hilbert_kernel_conj_symm (x := y) (y := x), Hilbert_kernel_conj_symm (x := y) (y := z),
    ← map_sub, Complex.norm_conj]
  refine h1.trans (le_of_eq ?_)
  rw [abs_sub_comm y x]
  ring

theorem K_eq_zero {x y : ℝ} (h : 1 ≤ |x - y|) : K x y = 0 := k_of_one_le_abs h

/-- A majorant of the difference of kernels truncated at the same level `r`. -/
def majo (δ r : ℝ) (t : ℝ) : ℝ≥0∞ :=
  (∑' k : ℕ, ENNReal.ofReal (2 ^ 8 / (4 ^ (k + 1) * δ)) *
    (Set.Iio (2 ^ (k + 2) * δ)).indicator 1 t) +
  ENNReal.ofReal (2 / r) * (Set.Iio (2 * r)).indicator 1 t

theorem majo_ge {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ t) (r : ℝ) :
    ENNReal.ofReal (2 ^ 8 * (δ / t ^ 2)) ≤ majo δ r t := by
  have h1 : 1 ≤ t / (2 * δ) := (one_le_div (by positivity)).mpr ht
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near h1 one_lt_two
  rw [le_div_iff₀ (by positivity)] at hk1
  rw [div_lt_iff₀ (by positivity)] at hk2
  refine le_trans ?_ (le_trans (le_tsum (fun k : ℕ => ENNReal.ofReal (2 ^ 8 / (4 ^ (k + 1) * δ)) *
    (Set.Iio (2 ^ (k + 2) * δ)).indicator 1 t) k) le_self_add)
  have hm : t ∈ Set.Iio (2 ^ (k + 2) * δ) := by
    rw [Set.mem_Iio]
    refine hk2.trans_le (le_of_eq ?_)
    ring
  rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 4 ^ (k + 1) * δ * δ ≤ t ^ 2 := by
    calc (4 : ℝ) ^ (k + 1) * δ * δ = (2 ^ k * (2 * δ)) ^ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          ring
      _ ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) hk1 2
  rw [mul_div_assoc']
  rw [div_le_div_iff₀ (by have : 0 < t := by linarith
                          positivity) (by positivity)]
  have h3 : (0 : ℝ) ≤ 2 ^ 8 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- The difference of the truncated kernels at the points `x`, `z`. -/
theorem ker_diff {δ r x z y : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hxz : |x - z| ≤ δ)
    (hx : 2 * δ ≤ |x - y|) (hz : 2 * δ ≤ |z - y|) (n : ℤ) :
    ‖(ring' x r).indicator (ker n x) y - (ring' z r).indicator (ker n z) y‖ₑ ≤
      majo δ (max r δ) |x - y| := by
  have hind : ∀ w, (ring' w r).indicator (ker n w) y = if r < |w - y| then ker n w y else 0 := by
    intro w
    by_cases h1 : r < |w - y|
    · rw [ite_eq_left h1]
      by_cases h2 : |w - y| < 1
      · exact Set.indicator_of_mem (s := ring' w r) ⟨by rwa [Real.dist_eq], by rwa [Real.dist_eq]⟩ _
      · rw [Set.indicator_of_notMem, ker, K_eq_zero (not_lt.mp h2), zero_mul]
        intro h3
        exact h2 (by have := h3.2; rwa [Real.dist_eq] at this)
    · rw [ite_eq_right h1, Set.indicator_of_notMem]
      intro h3
      exact h1 (by have := h3.1; rwa [Real.dist_eq] at this)
  have htri : |x - y| ≤ |x - z| + |z - y| := abs_sub_le x z y
  have htri' : |z - y| ≤ |x - z| + |x - y| := by
    have := abs_sub_le z x y
    rwa [abs_sub_comm z x] at this
  have hone : ∀ w, δ ≤ r → r < |w - y| → |x - y| < 2 * r → ‖ker n w y‖ₑ ≤ majo δ (max r δ) |x - y| := by
    intro w h0 h1 h2
    rw [max_eq_left h0]
    refine le_trans ?_ le_add_self
    rw [Set.indicator_of_mem (show |x - y| ∈ Set.Iio (2 * r) from h2), Pi.one_apply, mul_one,
      ← ofReal_norm, norm_ker]
    exact ENNReal.ofReal_le_ofReal ((norm_K_le w y).trans
      (div_le_div_of_nonneg_left zero_le_two hr h1.le))
  rw [hind x, hind z]
  by_cases h1 : r < |x - y| <;> by_cases h2 : r < |z - y|
  · rw [ite_eq_left h1, ite_eq_left h2]
    have e : ker n x y - ker n z y = (K x y - K z y) * Complex.exp (Complex.I * n * y) := by
      rw [ker, ker]; ring
    have h3 : Complex.I * n * y = ((n * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, ← ofReal_norm, norm_mul, h3, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (majo_ge hδ hx _)
    refine (norm_K_sub_le (by linarith)).trans ?_
    gcongr
  · rw [ite_eq_left h1, ite_eq_right h2, sub_zero]
    exact hone x (by linarith [not_lt.mp h2]) h1 (by linarith [not_lt.mp h2])
  · rw [ite_eq_right h1, ite_eq_left h2, zero_sub, eNorm_neg]
    exact hone z (by linarith [not_lt.mp h1]) h2 (by linarith [not_lt.mp h1])
  · rw [ite_eq_right h1, ite_eq_right h2, sub_zero, eNorm_zero]
    exact zero_le

/-- The integral of the majorant. -/
theorem lintegral_majo {g : ℝ → ℂ} (hg : Measurable g) {δ r x : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    {W : ℝ≥0∞} (hW : ∀ ρ, δ ≤ ρ → ∫⁻ y in Metric.ball x ρ, ‖g y‖ₑ ≤ ENNReal.ofReal (2 * ρ) * W)
    (hrd : δ ≤ 2 * r) :
    ∫⁻ y, ‖g y‖ₑ * majo δ r |x - y| ≤ 2 ^ 11 * W := by
  have hb : ∀ ρ, ∫⁻ y, ‖g y‖ₑ * (Set.Iio ρ).indicator (1 : ℝ → ℝ≥0∞) |x - y| =
      ∫⁻ y in Metric.ball x ρ, ‖g y‖ₑ := by
    intro ρ
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_congr fun y => ?_
    have h1 : |x - y| ∈ Set.Iio ρ ↔ y ∈ Metric.ball x ρ := by
      rw [Set.mem_Iio, Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    by_cases h2 : y ∈ Metric.ball x ρ
    · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (h1.mpr h2), Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (fun h => h2 (h1.mp h)), mul_zero]
  have hmi : ∀ ρ, Measurable fun y => ‖g y‖ₑ * (Set.Iio ρ).indicator (1 : ℝ → ℝ≥0∞) |x - y| :=
    fun ρ => hg.eNorm.mul ((measurable_one.indicator measurableSet_Iio).comp (by fun_prop))
  have e : ∀ y, ‖g y‖ₑ * majo δ r |x - y| =
      (∑' k : ℕ, ENNReal.ofReal (2 ^ 8 / (4 ^ (k + 1) * δ)) *
        (‖g y‖ₑ * (Set.Iio (2 ^ (k + 2) * δ)).indicator 1 |x - y|)) +
      ENNReal.ofReal (2 / r) * (‖g y‖ₑ * (Set.Iio (2 * r)).indicator 1 |x - y|) := by
    intro y
    rw [majo, mul_add, ← ENNReal.tsum_mul_left]
    congr 1
    · exact tsum_congr fun k => by ring
    · ring
  simp only [e]
  rw [lintegral_add_right _ ((hmi _).const_mul _),
    lintegral_tsum fun k => ((hmi _).const_mul _).aemeasurable, lintegral_const_mul _ (hmi _), hb]
  have h1 : ∀ k : ℕ, ∫⁻ y, ENNReal.ofReal (2 ^ 8 / (4 ^ (k + 1) * δ)) *
      (‖g y‖ₑ * (Set.Iio (2 ^ (k + 2) * δ)).indicator 1 |x - y|) ≤ 2 ^ 9 * W * (2⁻¹) ^ k := by
    intro k
    rw [lintegral_const_mul _ (hmi _), hb]
    have h2 : δ ≤ 2 ^ (k + 2) * δ := le_mul_of_one_le_left hδ.le (one_le_pow₀ one_le_two)
    refine (mul_le_mul' le_rfl (hW _ h2)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have e1 : 2 ^ 8 / (4 ^ (k + 1) * δ) * (2 * (2 ^ (k + 2) * δ)) = 2 ^ 9 * (2⁻¹ : ℝ) ^ k := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, inv_pow]
      field_simp
      ring
    have e2 : ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) = 2⁻¹ ^ k := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    rw [e1, ENNReal.ofReal_mul (by positivity), e2, ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
    ring
  have h3 : ENNReal.ofReal (2 / r) * ∫⁻ y in Metric.ball x (2 * r), ‖g y‖ₑ ≤ 8 * W := by
    refine (mul_le_mul' le_rfl (hW _ hrd)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have e1 : 2 / r * (2 * (2 * r)) = 8 := by field_simp; norm_num
    rw [e1, ENNReal.ofReal_ofNat]
  refine (add_le_add (tsum_le_tsum h1) h3).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  calc 2 ^ 9 * W * 2 + 8 * W = 1032 * W := by ring
    _ ≤ 2 ^ 11 * W := mul_le_mul' (by norm_num) le_rfl

/-- **The far part**: `T g x ≤ T g z + C W`. -/
theorem far_T {g : ℝ → ℂ} (hg : Measurable g) (hgi : LocallyIntegrable g) {δ x z : ℝ} (hδ : 0 < δ)
    (hxz : |x - z| ≤ δ) (hs : ∀ y, g y ≠ 0 → 2 * δ ≤ |x - y| ∧ 2 * δ ≤ |z - y|) {W : ℝ≥0∞}
    (hW : ∀ ρ, δ ≤ ρ → ∫⁻ y in Metric.ball x ρ, ‖g y‖ₑ ≤ ENNReal.ofReal (2 * ρ) * W) :
    T g x ≤ T g z + 2 ^ 11 * W := by
  refine T_le fun n r h0 h1 => ?_
  let hx : ℝ → ℂ := (ring' x r).indicator fun y => g y * ker n x y
  let hz : ℝ → ℂ := (ring' z r).indicator fun y => g y * ker n z y
  have ix : Integrable hx :=
    (integrable_indicator_iff (measurableSet_ring' x r)).mpr (integrableOn_ker hgi n h0)
  have iz : Integrable hz :=
    (integrable_indicator_iff (measurableSet_ring' z r)).mpr (integrableOn_ker hgi n h0)
  have ex : ∫ y in ring' x r, g y * ker n x y = ∫ y, hx y :=
    (integral_indicator (measurableSet_ring' x r)).symm
  have ez : ∫ y in ring' z r, g y * ker n z y = ∫ y, hz y :=
    (integral_indicator (measurableSet_ring' z r)).symm
  have hpt : ∀ y, ‖hx y - hz y‖ₑ ≤ ‖g y‖ₑ * majo δ (max r δ) |x - y| := by
    intro y
    have e : hx y - hz y =
        g y * ((ring' x r).indicator (ker n x) y - (ring' z r).indicator (ker n z) y) := by
      have e1 : ∀ w, (ring' w r).indicator (fun y => g y * ker n w y) y =
          g y * (ring' w r).indicator (ker n w) y := fun w => by
        by_cases h : y ∈ ring' w r
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
      simp only [hx, hz, e1, mul_sub]
    rw [e, eNorm_mul]
    by_cases hy : g y = 0
    · simp [hy]
    · exact mul_le_mul' le_rfl (ker_diff hδ h0 hxz (hs y hy).1 (hs y hy).2 n)
  have hdiff : ‖(∫ y, hx y) - ∫ y, hz y‖ₑ ≤ 2 ^ 11 * W := by
    rw [← integral_sub ix iz]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hpt).trans ?_)
    exact lintegral_majo hg hδ (h0.trans_le (le_max_left r δ)) hW
      (by have := le_max_right r δ; linarith)
  rw [ex]
  calc ‖∫ y, hx y‖ₑ = ‖(∫ y, hz y) + ((∫ y, hx y) - ∫ y, hz y)‖ₑ := by rw [add_sub_cancel]
    _ ≤ ‖∫ y, hz y‖ₑ + ‖(∫ y, hx y) - ∫ y, hz y‖ₑ := eNorm_add_le _ _
    _ ≤ _ := add_le_add (ez ▸ le_T g z n h0 h1) hdiff

/-- **Oscillation of `T f`** on the set of points at distance at most `δ` from `z`. -/
theorem osc_T {f : ℝ → ℂ} (hf : Measurable f) (hfi : LocallyIntegrable f) {δ z : ℝ} (hδ : 0 < δ)
    {W : ℝ≥0∞} (hW : ∀ ρ, δ ≤ ρ → ∫⁻ y in Metric.ball z ρ, ‖f y‖ₑ ≤ ENNReal.ofReal (2 * ρ) * W) :
    ∃ κ : ℝ≥0∞, ∀ x, |x - z| ≤ δ →
      T f x ≤ κ + (T ((Metric.ball z (3 * δ)).indicator f) x + 2 ^ 12 * W) ∧
      κ ≤ T f x + (T ((Metric.ball z (3 * δ)).indicator f) x + 2 ^ 12 * W) := by
  have hBm : MeasurableSet (Metric.ball z (3 * δ)) := Metric.isOpen_ball.measurableSet
  obtain ⟨f₁, hf₁⟩ : ∃ g, g = (Metric.ball z (3 * δ)).indicator f := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ g, g = (Metric.ball z (3 * δ))ᶜ.indicator f := ⟨_, rfl⟩
  have i1 : LocallyIntegrable f₁ := hf₁ ▸ hfi.indicator hBm
  have i2 : LocallyIntegrable f₂ := hf₂ ▸ hfi.indicator hBm.compl
  have m2 : Measurable f₂ := hf₂ ▸ hf.indicator hBm.compl
  have hsum : ∀ y, f y = f₁ y + f₂ y := fun y => by
    rw [hf₁, hf₂]
    exact (Set.indicator_self_add_compl_apply (Metric.ball z (3 * δ)) f y).symm
  have a1 : ∀ x, T f x ≤ T f₁ x + T f₂ x := fun x => by
    have h := T_add_le i1 i2 x
    simp only [← hsum] at h
    exact h
  have a2 : ∀ x, T f₂ x ≤ T f x + T f₁ x := fun x => by
    have h := T_add_le hfi i1.neg x
    have e : ∀ y, f y + (-f₁) y = f₂ y := fun y => by rw [hsum y, Pi.neg_apply]; ring
    simp only [e] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    exact T_neg f₁ x
  have hsup : ∀ x, |x - z| ≤ δ → ∀ y, f₂ y ≠ 0 → 2 * δ ≤ |x - y| ∧ 2 * δ ≤ |z - y| := by
    intro x hx y hy
    have h1 : y ∉ Metric.ball z (3 * δ) := fun h => hy (by
      rw [hf₂]
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h) f)
    rw [Metric.mem_ball, not_lt, Real.dist_eq, abs_sub_comm] at h1
    have h2 : |z - y| ≤ |x - z| + |x - y| := by
      have := abs_sub_le z x y
      rwa [abs_sub_comm z x] at this
    constructor <;> linarith
  have hle : ∀ y, ‖f₂ y‖ₑ ≤ ‖f y‖ₑ := fun y => by
    rw [hf₂]
    exact eNorm_indicator_le_eNorm_self f y
  have hW2 : ∀ x, |x - z| ≤ δ → ∀ ρ, δ ≤ ρ →
      ∫⁻ y in Metric.ball x ρ, ‖f₂ y‖ₑ ≤ ENNReal.ofReal (2 * ρ) * (2 * W) := by
    intro x hx ρ hρ
    have hsub : Metric.ball x ρ ⊆ Metric.ball z (2 * ρ) :=
      Metric.ball_subset_ball' (by rw [Real.dist_eq]; linarith)
    refine ((lintegral_mono hle).trans (lintegral_mono_set hsub)).trans
      ((hW (2 * ρ) (by linarith)).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul zero_le_two (q := 2 * ρ), ENNReal.ofReal_ofNat]
    ring
  have hfar : ∀ x w, |x - z| ≤ δ → |w - z| ≤ δ → |x - w| ≤ δ → T f₂ x ≤ T f₂ w + 2 ^ 12 * W := by
    intro x w hx hw hxw
    refine (far_T m2 i2 hδ hxw (fun y hy => ⟨(hsup x hx y hy).1, (hsup w hw y hy).1⟩)
      (hW2 x hx)).trans (le_of_eq ?_)
    ring
  have hzz : |z - z| ≤ δ := by rw [sub_self, abs_zero]; exact hδ.le
  refine ⟨T f₂ z, fun x hx => ?_⟩
  rw [← hf₁]
  constructor
  · calc _ ≤ T f₁ x + (T f₂ z + 2 ^ 12 * W) :=
        (a1 x).trans (add_le_add le_rfl (hfar x z hx hzz hx))
      _ = _ := by ring
  · calc _ ≤ T f₂ x + 2 ^ 12 * W := hfar z x hzz hx (by rwa [abs_sub_comm])
      _ ≤ (T f x + T f₁ x) + 2 ^ 12 * W := add_le_add (a2 x) le_rfl
      _ = _ := by ring

end MaximalInequality

#print axioms MaximalInequality.osc_T
