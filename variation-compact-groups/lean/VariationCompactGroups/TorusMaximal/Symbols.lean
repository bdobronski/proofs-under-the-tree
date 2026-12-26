import VariationCompactGroups.TorusMaximal.Chain
import VariationCompactGroups.TorusMaximal.ScalesLp

/-!
# Symbols on `ℤ^d` and the error symbol (Sections 5 and 6 of `maximal-inequality`)

Also used by `variation-bounds`. We fix `d` and `L = off d` (the nodes of the trees with numbers
`0, …, d - 1`, of dimensions `1, …, d`).

* `V k = ℤ^k × {0}^{d-k}`, `FF k ⊂ V (k+1)`: the set `F_{k+1}` of the paper, `HH m`: the cylinder
  `H_m`;
* `mem_FF_iff_mem_HH`: formula (5.1) (`eq:local`);
* `phi l`: the symbol `Φ_l` (Section 5); `scales_phi`: it has the properties `Scales`;
* `one_sub_symU_le`: (5.2) (`eq:eta`);
* `symE k`: the symbol `e_{k+1}` of the remainder `ℰ_{k+1}`; `sum_abs_symE_le`:
  `∑_k ∑_x |e_k(x)| ≤ 1`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusMaximal

open TorusBasis

open private integral_fejer_mul_conj continuous_fejer fejer_nonneg
  integral_fourier_mul_conj one_sub_prod_le
  ind_nonneg ind_le_one ind_of_mem
  ind_of_notMem sum_half_pow sum_shift_down
  sum_shift_up
  from VariationCompactGroups.TorusBasis.CharacterBasis

variable {d : ℕ}

/-! ## Sets -/

/-- `V_k = ℤ^k × {0}^{d-k}`. -/
def V (k : ℕ) : Set (Fin d → ℤ) := {x | ∀ i : Fin d, k ≤ (i : ℕ) → x i = 0}

/-- The first `k` coordinates of a point of `ℤ^d` (missing ones are zeros; used for `k ≤ d`). -/
def res (k : ℕ) (x : Fin d → ℤ) : Fin k → ℤ := fun i => if h : (i : ℕ) < d then x ⟨i, h⟩ else 0

/-- The set `F_{k+1} ⊂ ℤ^{k+1}` of the paper, as a subset of `ℤ^d`. -/
def FF (k : ℕ) : Set (Fin d → ℤ) := {x | x ∈ V (k + 1) ∧ res (k + 1) x ∈ (D k).A}

/-- The set `H_m`, extended as a cylinder in `ℤ^d`. -/
def HH (m : ℕ) : Set (Fin d → ℤ) := {x | res (tr m + 1) x ∈ (D (tr m)).H (loc m)}

theorem V_mono {j k : ℕ} (h : j ≤ k) : (V j : Set (Fin d → ℤ)) ⊆ V k :=
  fun _ hx i hi => hx i (h.trans hi)

theorem absMax_le_iff {n : ℕ} {x : Fin n → ℤ} {K : ℕ} :
    absMax x ≤ K ↔ ∀ i, |x i| ≤ (K : ℤ) := by
  rw [absMax, Finset.sup_le_iff]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have := h i (Finset.mem_univ i)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  · have := h i
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this

theorem abs_le_absMax' {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |x i| ≤ (absMax x : ℤ) :=
  absMax_le_iff.mp le_rfl i

theorem absMax_res_le (k : ℕ) (x : Fin d → ℤ) : absMax (res k x) ≤ absMax x := by
  refine absMax_le_iff.mpr fun i => ?_
  unfold res
  split_ifs with h
  · exact abs_le_absMax' x _
  · rw [abs_zero]
    exact Int.natCast_nonneg _

theorem absMax_res {k : ℕ} {x : Fin d → ℤ} (hx : x ∈ V k) : absMax (res k x) = absMax x := by
  refine le_antisymm (absMax_res_le k x) (absMax_le_iff.mpr fun i => ?_)
  rcases Nat.lt_or_ge (i : ℕ) k with h | h
  · have h1 := abs_le_absMax' (res k x) ⟨i, h⟩
    simpa only [res, i.isLt, dite_true, Fin.eta] using h1
  · rw [hx i h, abs_zero]
    exact Int.natCast_nonneg _

/-- **Formula (5.1)** (`eq:local`): `𝟏_{F}(x) = 𝟏_{H_m}(x)` for `x ∈ V_{n_m}`, `|x| < R_m`, when `m`
is the root of its tree or `|x| > r_{m-1}`. -/
theorem mem_FF_iff_mem_HH {m : ℕ} (h1 : 1 ≤ m) {x : Fin d → ℤ} (hx : x ∈ V (tr m + 1))
    (hR : absMax x < RR m) (hlo : loc m = 1 ∨ rr (m - 1) < absMax x) :
    x ∈ FF (tr m) ↔ x ∈ HH m := by
  obtain ⟨hl1, hl2, hl3⟩ := loc_spec h1
  have h := (D (tr m)).mem_A_iff_mem_H (Nat.succ_pos _) (one_le_NN _) hl1 hl2 (res (tr m + 1) x)
    (by
      rw [absMax_res hx]
      rcases Nat.eq_or_lt_of_le hl1 with h | h
      · rw [← h]
        simp only [Construction.r, Nat.sub_self, ite_true]
        have : (0 : ℤ) ≤ (absMax x : ℤ) := Int.natCast_nonneg _
        omega
      · have h2 : rr (m - 1) < absMax x := hlo.resolve_left (by omega)
        have ht : tr (m - 1) = tr m := tr_eq (by omega) (by have := le_off_tr m; omega)
        have hl : loc (m - 1) = loc m - 1 := by rw [loc, ht]; omega
        rw [rr, ht, hl] at h2
        simp only [Construction.r, show loc m - 1 ≠ 0 by omega, ite_false]
        exact_mod_cast h2)
    (by rw [absMax_res hx]; exact hR)
  exact ⟨fun hF => h.mp hF.2, fun hH => ⟨hx, h.mpr hH⟩⟩

/-- `F_{k+1} ⊂ {|x| ≤ r_{b_{k+1}}}`. -/
theorem absMax_le_of_mem_FF {k : ℕ} {x : Fin d → ℤ} (hx : x ∈ FF k) :
    absMax x ≤ rr (off (k + 1)) := by
  rw [← absMax_res hx.1]
  exact absMax_le_of_mem hx.2

/-- `F_{k+1}` contains the cube of radius `N_k = r_{a_{k+1}}`. -/
theorem mem_FF_of_absMax_le {k : ℕ} {x : Fin d → ℤ} (hx : x ∈ V (k + 1)) (h : absMax x ≤ NN k) :
    x ∈ FF k :=
  ⟨hx, (D k).mem_A_of_abs_le (Nat.succ_pos k) (one_le_NN k) fun i =>
    absMax_le_iff.mp ((absMax_res_le (k + 1) x).trans h) i⟩

/-! ## The symbols `Φ_l` -/

/-- The factor of the symbol `Φ_l` corresponding to the coordinate `i`. -/
def fac (l : ℕ) (x : Fin d → ℤ) (i : Fin d) : ℝ :=
  if (i : ℕ) < nn l then max (1 - |(x i : ℝ)| / (RR l : ℝ)) 0 else if x i = 0 then 1 else 0

/-- The symbol `Φ_l(x) = 𝟏_{V_{n_l}}(x) ∏_{i ≤ n_l} (1 - |x_i|/R_l)_+`. -/
def phi (l : ℕ) (x : Fin d → ℤ) : ℝ := ∏ i, fac l x i

theorem fac_nonneg (l : ℕ) (x : Fin d → ℤ) (i : Fin d) : 0 ≤ fac l x i := by
  unfold fac
  split_ifs
  exacts [le_max_right _ _, zero_le_one, le_rfl]

theorem fac_le_one (l : ℕ) (x : Fin d → ℤ) (i : Fin d) : fac l x i ≤ 1 := by
  unfold fac
  split_ifs
  · refine max_le ?_ zero_le_one
    have : 0 ≤ |(x i : ℝ)| / (RR l : ℝ) := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one

theorem phi_ne_zero {l : ℕ} (hl : 1 ≤ l) {x : Fin d → ℤ} (h : phi l x ≠ 0) :
    x ∈ V (nn l) ∧ absMax x < RR l := by
  have hf : ∀ i, fac l x i ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  have hR : 0 < RR l := RR_pos hl
  have hR' : (0 : ℝ) < RR l := by exact_mod_cast hR
  have hV : x ∈ V (nn l) := by
    intro i hi
    have h1 := hf i
    rw [fac, ite_eq_right (not_lt.mpr hi)] at h1
    by_contra h2
    rw [ite_eq_right h2] at h1
    exact h1 rfl
  refine ⟨hV, (Finset.sup_lt_iff (by exact hR)).mpr fun i _ => ?_⟩
  rcases Nat.lt_or_ge (i : ℕ) (nn l) with hi | hi
  · have h1 := hf i
    rw [fac, ite_eq_left hi] at h1
    have h2 : 0 < 1 - |(x i : ℝ)| / (RR l : ℝ) := by
      by_contra h3
      exact h1 (max_eq_right (not_lt.mp h3))
    have h3 : |(x i : ℝ)| < RR l := by
      rw [sub_pos, div_lt_one hR'] at h2
      exact h2
    have h4 : |x i| < (RR l : ℤ) := by exact_mod_cast h3
    rw [Int.abs_eq_natAbs] at h4
    exact_mod_cast h4
  · rw [hV i hi]
    exact hR

/-- A distribution on `𝕋` with density `K_R` (the Fejér kernel). -/
def fejer1 (R : ℕ) : Measure UnitAddCircle :=
  AddCircle.haarAddCircle.withDensity fun s => ENNReal.ofReal (fejer R s)

private lemma integral_fejer1 {R : ℕ} (hR : 1 ≤ R) (y : ℤ) :
    ∫ s, AddCircle.fourier y s ∂fejer1 R = ((max (1 - |(y : ℝ)| / (R : ℝ)) 0 : ℝ) : ℂ) := by
  have hm : Measurable fun s => ENNReal.ofReal (fejer R s) :=
    (continuous_fejer R).measurable.ennreal_ofReal
  rw [fejer1, integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := integral_fejer_mul_conj hR (-y)
  simp only [Int.cast_neg, abs_neg] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [AddCircle.fourier_neg, Complex.conj_conj, ENNReal.toReal_ofReal (fejer_nonneg R s),
    Complex.real_smul]

private lemma isProb_fejer1 {R : ℕ} (hR : 1 ≤ R) : IsProbabilityMeasure (fejer1 R) := by
  constructor
  have hint : Integrable (fejer R) (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
    (continuous_fejer R).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := integral_fejer_mul_conj hR 0
  simp only [AddCircle.fourier_zero, map_one, mul_one, Int.cast_zero, abs_zero, zero_div, sub_zero,
    max_eq_left zero_le_one, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  have h1 : ∫ s, fejer R s ∂AddCircle.haarAddCircle = 1 := by exact_mod_cast h
  rw [fejer1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (fejer_nonneg R)), h1,
    ENNReal.ofReal_one]

/-- The symbols `Φ_l`, `1 ≤ l ≤ off d`, have all the properties needed in the dilation: `Φ_l` is the
Fourier transform of the product of Fejér kernels (first `n_l` coordinates) and Haar measure. -/
theorem scales_phi : Scales (phi (d := d)) (off d) where
  meas := by
    let μ : ℕ → Fin d → Measure UnitAddCircle := fun l i =>
      if (i : ℕ) < nn l then fejer1 (max (RR l) 1) else AddCircle.haarAddCircle
    have hμ : ∀ l i, IsProbabilityMeasure (μ l i) := fun l i => by
      simp only [μ]
      split_ifs
      · exact isProb_fejer1 (le_max_right _ _)
      · infer_instance
    refine ⟨fun l => Measure.pi (μ l), fun l => inferInstance, fun l hl _ y => ?_⟩
    have hR : max (RR l) 1 = RR l := max_eq_left (RR_pos hl)
    simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    rw [integral_fintype_prod_eq_prod (fun i (s : UnitAddCircle) => AddCircle.fourier (y i) s),
      phi, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [μ, fac]
    split_ifs with h1 h2
    · rw [hR, integral_fejer1 (RR_pos hl)]
    · rw [h2]
      simp
    · have h3 := integral_fourier_mul_conj (y i) 0
      simp only [AddCircle.fourier_zero, map_one, mul_one] at h3
      rw [h3, ite_eq_right h2, Complex.ofReal_zero]
  even l y := by simp only [phi, fac, Pi.neg_apply, Int.cast_neg, abs_neg, neg_eq_zero]
  fin := by
    refine ⟨Fintype.piFinset fun _ => Finset.Icc (-((∑ l ∈ Finset.Icc 1 (off d), RR l : ℕ) : ℤ))
      ((∑ l ∈ Finset.Icc 1 (off d), RR l : ℕ) : ℤ), fun l h1 h2 y hy => ?_⟩
    by_contra h
    refine hy (Fintype.mem_piFinset.mpr fun i => ?_)
    have h3 := (phi_ne_zero h1 h).2
    have h4 : RR l ≤ ∑ l ∈ Finset.Icc 1 (off d), RR l :=
      Finset.single_le_sum (f := RR) (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    have h5 := absMax_le_iff.mp (h3.le.trans h4) i
    exact Finset.mem_Icc.mpr (abs_le.mp h5)
  nonneg l y := Finset.prod_nonneg fun i _ => fac_nonneg l y i
  le_one l y := Finset.prod_le_one₀ (fun i _ => fac_nonneg l y i) fun i _ => fac_le_one l y i

/-! ## Estimates for the symbols `U_m`, `D_m` -/

/-- Outside `V_{n_m} ∩ {|x| < R_m}` the symbol `U_m` vanishes. -/
theorem symU_ne_zero {m : ℕ} (hL : m ≤ off d) {x : Fin d → ℤ} (h : symU phi (off d) m x ≠ 0) :
    1 ≤ m ∧ x ∈ V (nn m) ∧ absMax x < RR m := by
  have h0 : m ≠ 0 := fun h0 => h (by rw [h0, symU_zero])
  have h1 : 1 ≤ m := by omega
  refine ⟨h1, phi_ne_zero h1 fun h2 => h ?_⟩
  rw [symU_eq_mul h1 hL, h2]
  norm_num

theorem symD_ne_zero {m : ℕ} {x : Fin d → ℤ} (h : symD phi (off d) m x ≠ 0) :
    1 ≤ m ∧ m ≤ off d ∧ x ∈ V (nn m) ∧ absMax x < RR m := by
  have hm : 1 ≤ m ∧ m ≤ off d := by
    by_contra h'
    exact h (by rw [symD, ite_eq_right h'])
  refine ⟨hm.1, hm.2, (symU_ne_zero hm.2 fun h' => h ?_).2⟩
  have h1 := scales_phi.symU_mono x (Nat.sub_le m 1) (by omega : m ≤ off d + 1)
  have h2 := scales_phi.symU_nonneg (m - 1) x
  rw [symD_of_mem hm.1 hm.2]
  linarith

private lemma one_sub_phi_sq_le {m l : ℕ} (hml : m ≤ l) {x : Fin d → ℤ} (hx : x ∈ V (nn m)) :
    1 - phi l x ^ 2 ≤ 2 * (nn m : ℝ) * (absMax x : ℝ) / (RR l : ℝ) := by
  classical
  have h0 := scales_phi.nonneg l x
  have h1 := scales_phi.le_one l x
  have h2 : 1 - phi l x ≤ (nn m : ℝ) * ((absMax x : ℝ) / (RR l : ℝ)) := by
    refine (one_sub_prod_le Finset.univ _ (fun i _ => fac_nonneg l x i)
      fun i _ => fac_le_one l x i).trans ?_
    have h3 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 1 - fac l x i ≤
        if (i : ℕ) < nn m then (absMax x : ℝ) / (RR l : ℝ) else 0 := by
      intro i _
      by_cases hi : (i : ℕ) < nn m
      · rw [ite_eq_left hi, fac, ite_eq_left (hi.trans_le (nn_mono hml))]
        have h4 := le_max_left (1 - |(x i : ℝ)| / (RR l : ℝ)) 0
        have h5 : |(x i : ℝ)| ≤ (absMax x : ℝ) := by exact_mod_cast abs_le_absMax' x i
        have h6 : |(x i : ℝ)| / (RR l : ℝ) ≤ (absMax x : ℝ) / (RR l : ℝ) :=
          div_le_div_of_nonneg_right h5 (Nat.cast_nonneg _)
        linarith
      · rw [ite_eq_right hi, fac, hx i (not_lt.mp hi)]
        simp
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h7 : (Finset.univ.filter fun i : Fin d => (i : ℕ) < nn m).card ≤ nn m := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun i : Fin d => (i : ℕ) < nn m)
        (t := Finset.range (nn m)) (fun i : Fin d => (i : ℕ))
        (fun i hi => Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2))
        fun i _ j _ h => Fin.ext h
      rwa [Finset.card_range] at this
    exact_mod_cast h7
  have h6 : 2 * (nn m : ℝ) * (absMax x : ℝ) / (RR l : ℝ) =
      2 * ((nn m : ℝ) * ((absMax x : ℝ) / (RR l : ℝ))) := by ring
  rw [h6]
  nlinarith

private lemma sum_inv_RR_le {m : ℕ} (h1 : 1 ≤ m) : ∀ k, m ≤ k →
    ∑ l ∈ Finset.Icc m k, ((RR l : ℝ))⁻¹ ≤ 2 * ((RR m : ℝ))⁻¹ - ((RR k : ℝ))⁻¹ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    linarith
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hpos : (0 : ℝ) < RR k := by exact_mod_cast RR_pos (h1.trans hk)
    have h2 : 2 * (RR k : ℝ) ≤ RR (k + 1) := by exact_mod_cast two_mul_RR_le (h1.trans hk)
    have h3 : ((RR (k + 1) : ℝ))⁻¹ ≤ (2 * (RR k : ℝ))⁻¹ := inv_anti₀ (by positivity) h2
    rw [mul_inv] at h3
    linarith

/-- **Formula (5.2)** (`eq:eta`): `1 - U_m(x) ≤ 4 n_m |x| / R_m` for `x ∈ V_{n_m}`. -/
theorem one_sub_symU_le {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ off d) {x : Fin d → ℤ}
    (hx : x ∈ V (nn m)) :
    1 - symU phi (off d) m x ≤ 4 * (nn m : ℝ) * (absMax x : ℝ) / (RR m : ℝ) := by
  have h2 : 1 - symU phi (off d) m x ≤
      ∑ l ∈ Finset.Icc m (off d), 2 * (nn m : ℝ) * (absMax x : ℝ) / (RR l : ℝ) := by
    rw [symU, ite_eq_right (by omega)]
    refine (one_sub_prod_le _ _ (fun _ _ => sq_nonneg _)
      fun l _ => pow_le_one₀ (scales_phi.nonneg l x) (scales_phi.le_one l x)).trans ?_
    exact Finset.sum_le_sum fun l hl => one_sub_phi_sq_le (Finset.mem_Icc.mp hl).1 hx
  refine h2.trans ?_
  have h := sum_inv_RR_le h1 (off d) hL
  have h0 : (0 : ℝ) ≤ ((RR (off d) : ℝ))⁻¹ := by positivity
  simp only [div_eq_mul_inv]
  rw [← Finset.mul_sum]
  calc 2 * (nn m : ℝ) * (absMax x : ℝ) * ∑ l ∈ Finset.Icc m (off d), ((RR l : ℝ))⁻¹
      ≤ 2 * (nn m : ℝ) * (absMax x : ℝ) * (2 * ((RR m : ℝ))⁻¹) := by
        gcongr
        linarith
    _ = 4 * (nn m : ℝ) * (absMax x : ℝ) * ((RR m : ℝ))⁻¹ := by ring

open Classical in
/-- `η_j 𝟏{x ∈ V_{n_j}, |x| ≤ r_j}`, `η_j = 4 n_j r_j / R_j`. -/
def bnd (j : ℕ) (x : Fin d → ℤ) : ℝ :=
  if x ∈ V (nn j) ∧ absMax x ≤ rr j then 4 * (nn j : ℝ) * (rr j : ℝ) / (RR j : ℝ) else 0

theorem bnd_nonneg (j : ℕ) (x : Fin d → ℤ) : 0 ≤ bnd j x := by
  unfold bnd
  split_ifs
  · positivity
  · exact le_rfl

theorem one_sub_symU_le_bnd {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ off d) {x : Fin d → ℤ}
    (hx : x ∈ V (nn m)) (hr : absMax x ≤ rr m) : 1 - symU phi (off d) m x ≤ bnd m x := by
  refine (one_sub_symU_le h1 hL hx).trans ?_
  rw [bnd, ite_eq_left ⟨hx, hr⟩]
  have : (absMax x : ℝ) ≤ (rr m : ℝ) := by exact_mod_cast hr
  gcongr

/-- `∑_x η_j 𝟏{x ∈ V_{n_j}, |x| ≤ r_j} ≤ η_j (2 r_j + 1)^{n_j} = 2^{-j}/4`. -/
theorem sum_bnd_le {j : ℕ} (h1 : 1 ≤ j) (S : Finset (Fin d → ℤ)) :
    ∑ x ∈ S, bnd j x ≤ (1 / 2 : ℝ) ^ j / 4 := by
  classical
  have hR : (0 : ℝ) < RR j := by exact_mod_cast RR_pos h1
  have hge : (RR j : ℝ) = 2 ^ j * (16 * nn j * rr j * (2 * rr j + 1) ^ nn j) := by
    rw [RR_eq h1, nextR]
    push_cast
    ring
  have hcard : ((S.filter fun x => x ∈ V (nn j) ∧ absMax x ≤ rr j).card : ℝ) ≤
      (2 * (rr j : ℝ) + 1) ^ nn j := by
    have h2 : (S.filter fun x => x ∈ V (nn j) ∧ absMax x ≤ rr j).card ≤
        (2 * rr j + 1) ^ nn j := by
      have h3 := Finset.card_le_card_of_injOn
        (s := S.filter fun x => x ∈ V (nn j) ∧ absMax x ≤ rr j)
        (t := Fintype.piFinset fun _ : Fin (nn j) => Finset.Icc (-(rr j : ℤ)) (rr j : ℤ))
        (res (nn j)) (fun x hx => by
          have hx := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_)
          exact abs_le.mp (absMax_le_iff.mp ((absMax_res_le _ x).trans hx.2) i))
        (fun x hx y hy hxy => by
          have hx := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1
          have hy := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1
          funext i
          rcases Nat.lt_or_ge (i : ℕ) (nn j) with hi | hi
          · have h4 := congrFun hxy ⟨i, hi⟩
            simpa only [res, i.isLt, dite_true, Fin.eta] using h4
          · rw [hx i hi, hy i hi])
      refine h3.trans (le_of_eq ?_)
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      congr 1
      omega
    exact_mod_cast h2
  simp only [bnd]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ((S.filter fun x => x ∈ V (nn j) ∧ absMax x ≤ rr j).card : ℝ) *
        (4 * (nn j : ℝ) * (rr j : ℝ) / (RR j : ℝ))
      ≤ (2 * (rr j : ℝ) + 1) ^ nn j * (4 * (nn j : ℝ) * (rr j : ℝ) / (RR j : ℝ)) := by gcongr
    _ = (RR j : ℝ) / RR j * ((1 / 2 : ℝ) ^ j / 4) := by
        have h3 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
        nth_rewrite 2 [hge]
        linear_combination (-(4 * (nn j : ℝ) * (rr j : ℝ) * (2 * (rr j : ℝ) + 1) ^ nn j /
          RR j)) * h3
    _ = (1 / 2 : ℝ) ^ j / 4 := by rw [div_self hR.ne', one_mul]

/-! ## The error symbol -/

/-- The indices `I_{k+1} = [off k + 1, off (k+1)]` of the nodes of the tree `k`. -/
def Ik (k : ℕ) : Finset ℕ := Finset.Icc (off k + 1) (off (k + 1))

theorem mem_Ik {k m : ℕ} : m ∈ Ik k ↔ off k < m ∧ m ≤ off (k + 1) := by
  rw [Ik, Finset.mem_Icc]
  exact Iff.rfl

theorem tr_of_mem {k m : ℕ} (h : m ∈ Ik k) : tr m = k :=
  tr_eq (mem_Ik.mp h).1 (mem_Ik.mp h).2

/-- The intervals `I_1, …, I_d` partition `[1, off d]`. -/
theorem sum_Ik {M : Type*} [AddCommMonoid M] (g : ℕ → M) : ∀ d,
    ∑ k ∈ Finset.range d, ∑ m ∈ Ik k, g m = ∑ m ∈ Finset.Icc 1 (off d), g m
  | 0 => by simp [off_zero]
  | d + 1 => by
    rw [Finset.sum_range_succ, sum_Ik g d, Ik]
    have h := off_lt_succ d
    have e : Finset.Icc 1 (off (d + 1)) =
        Finset.Icc 1 (off d) ∪ Finset.Icc (off d + 1) (off (d + 1)) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [e, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_Icc] at h1 h2
    omega

/-- The symbol `e_{k+1}` of the remainder `ℰ_{k+1} = Δ_{k+1} - ∑_{m ∈ I_{k+1}} D̃_m T_{H_m} D_m`,
where `Δ_{k+1} = T_{F_{k+1}} - U_{a_{k+1} - 1}` and `a_{k+1} - 1 = off k`. -/
def symE (k : ℕ) (x : Fin d → ℤ) : ℝ :=
  ind (FF k) x - symU phi (off d) (off k) x -
    ∑ m ∈ Ik k, symDt phi (off d) m x * ind (HH m) x * symD phi (off d) m x

/-- `D̃_m = U_{min(m+1,L)} - U_{m-2}` for `1 ≤ m ≤ L`. -/
theorem symDt_eq {n : ℕ} {φ : ℕ → (Fin n → ℤ) → ℝ} {L m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ L)
    (x : Fin n → ℤ) : symDt φ L m x = symU φ L (min (m + 1) L) x - symU φ L (m - 2) x := by
  have h0 : symD φ L (m - 1) x = symU φ L (m - 1) x - symU φ L (m - 2) x := by
    rcases Nat.lt_or_ge m 2 with h | h
    · obtain rfl : m = 1 := by omega
      simp [symD]
    · rw [symD_of_mem (by omega) (by omega), Nat.sub_sub]
  have h2 : symD φ L (m + 1) x = symU φ L (min (m + 1) L) x - symU φ L m x := by
    rcases Nat.lt_or_ge m L with h | h
    · rw [min_eq_left (by omega), symD_of_mem (m := m + 1) (by omega) h, Nat.add_sub_cancel]
    · obtain rfl : m = L := by omega
      rw [min_eq_right (by omega), symD, ite_eq_right (by omega), sub_self]
  rw [symDt, h0, symD_of_mem h1 hL, h2]
  ring

lemma sum_symD_Ik {k : ℕ} (hk : k < d) (x : Fin d → ℤ) :
    ∑ m ∈ Ik k, symD phi (off d) m x =
      symU phi (off d) (off (k + 1)) x - symU phi (off d) (off k) x := by
  have hd : off (k + 1) ≤ off d := off_strictMono.monotone hk
  have key : ∀ b, off k ≤ b → b ≤ off d → ∑ m ∈ Finset.Icc (off k + 1) b, symD phi (off d) m x =
      symU phi (off d) b x - symU phi (off d) (off k) x := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      intro _
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    | succ b hb ih =>
      intro hbd
      rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), symD_of_mem (by omega) hbd,
        Nat.add_sub_cancel]
      ring
  exact key _ (off_lt_succ k).le hd

/-- The support of `U_{off k}` lies in `F_{k+1}`, that is, `A_k B_k = B_k`. -/
private lemma ind_mul_symU {k : ℕ} (hk : k < d) (x : Fin d → ℤ) :
    ind (FF k) x * symU phi (off d) (off k) x = symU phi (off d) (off k) x := by
  by_cases h : symU phi (off d) (off k) x = 0
  · rw [h, mul_zero]
  · obtain ⟨h1, h2, h3⟩ := symU_ne_zero (off_strictMono.monotone hk.le) h
    have hx : x ∈ FF k := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
        cases k with
        | zero => rw [off_zero] at h1; omega
        | succ j => exact ⟨j, rfl⟩
      have ht : nn (off (j + 1)) = j + 1 := by rw [nn, tr_off_succ]
      rw [ht] at h2
      refine mem_FF_of_absMax_le (V_mono (Nat.le_succ _) h2) ?_
      rw [← rr_off_succ, rr_succ h1]
      exact h3.le
    rw [ind_of_mem hx, one_mul]

/-- The formula for the remainder symbol from the proof of Proposition 6.1. -/
theorem symE_eq {k : ℕ} (hk : k < d) (x : Fin d → ℤ) :
    symE k x = ind (FF k) x * (1 - symU phi (off d) (off (k + 1)) x) +
      ∑ m ∈ Ik k, (ind (FF k) x - symDt phi (off d) m x * ind (HH m) x) *
        symD phi (off d) m x := by
  have h1 : ∑ m ∈ Ik k, (ind (FF k) x - symDt phi (off d) m x * ind (HH m) x) *
      symD phi (off d) m x = ind (FF k) x * ∑ m ∈ Ik k, symD phi (off d) m x -
        ∑ m ∈ Ik k, symDt phi (off d) m x * ind (HH m) x * symD phi (off d) m x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h1, sum_symD_Ik hk, symE]
  linear_combination ind_mul_symU hk x

/-- Estimate of the `m`-th term: either `D_m ≤ 1 - U_{m-1}`, or formula (5.1) and
`U_{m-2}(x) = 0`. -/
private lemma abs_term_le {k m : ℕ} (hm : m ∈ Ik k) (hk : k < d) (x : Fin d → ℤ) :
    |(ind (FF k) x - symDt phi (off d) m x * ind (HH m) x) * symD phi (off d) m x| ≤
      (if 2 ≤ m then bnd (m - 1) x else 0) +
        (if m < off d then bnd (m + 1) x else bnd (off d) x) := by
  have hS := scales_phi (d := d)
  have htr := tr_of_mem hm
  obtain ⟨hm1, hm2⟩ := mem_Ik.mp hm
  have h1 : 1 ≤ m := by omega
  have hL : m ≤ off d := hm2.trans (off_strictMono.monotone hk)
  obtain ⟨hD0, hD1⟩ := hS.symD_mem_Icc m x
  have hDt := symDt_eq (φ := phi (d := d)) h1 hL x
  have ht0 : 0 ≤ symDt phi (off d) m x :=
    add_nonneg (add_nonneg (hS.symD_mem_Icc _ x).1 (hS.symD_mem_Icc _ x).1) (hS.symD_mem_Icc _ x).1
  have ht1 : symDt phi (off d) m x ≤ 1 := by
    rw [hDt]
    linarith [hS.symU_le_one (min (m + 1) (off d)) x, hS.symU_nonneg (m - 2) x]
  have hb1 : 0 ≤ (if 2 ≤ m then bnd (m - 1) x else 0) := by
    split_ifs
    exacts [bnd_nonneg _ x, le_rfl]
  have hb2 : 0 ≤ (if m < off d then bnd (m + 1) x else bnd (off d) x) := by
    split_ifs
    exacts [bnd_nonneg _ x, bnd_nonneg _ x]
  by_cases hDz : symD phi (off d) m x = 0
  · rw [hDz, mul_zero, abs_zero]
    exact add_nonneg hb1 hb2
  obtain ⟨-, -, hV, hR⟩ := symD_ne_zero hDz
  by_cases hA : 2 ≤ m ∧ x ∈ V (nn (m - 1)) ∧ absMax x ≤ rr (m - 1)
  · -- `|x| ≤ r_{m-1}`, `x ∈ V_{n_{m-1}}`
    obtain ⟨hm', hV', hr'⟩ := hA
    refine le_add_of_le_of_nonneg ?_ hb2
    rw [ite_eq_left hm']
    refine le_trans ?_ (one_sub_symU_le_bnd (by omega) (by omega) hV' hr')
    have h2 : symD phi (off d) m x ≤ 1 - symU phi (off d) (m - 1) x := by
      rw [symD_of_mem h1 hL]
      linarith [hS.symU_le_one m x]
    refine le_trans ?_ h2
    rw [abs_mul, abs_of_nonneg hD0]
    refine mul_le_of_le_one_left hD0 (abs_le.mpr ?_)
    have h3 := mul_nonneg ht0 (ind_nonneg (HH m) x)
    have h4 := (mul_le_mul ht1 (ind_le_one (HH m) x) (ind_nonneg (HH m) x) zero_le_one).trans_eq
      (one_mul 1)
    constructor <;> linarith [ind_nonneg (FF k) x, ind_le_one (FF k) x]
  · refine le_add_of_nonneg_of_le hb1 ?_
    have hlo : loc m = 1 ∨ rr (m - 1) < absMax x := by
      by_cases hl : loc m = 1
      · exact .inl hl
      · right
        obtain ⟨hl1, hl2, hl3⟩ := loc_spec h1
        have ht : tr (m - 1) = tr m := tr_eq (by omega) (by have := le_off_tr m; omega)
        by_contra h'
        refine hA ⟨by omega, ?_, not_lt.mp h'⟩
        rw [nn, ht]
        exact hV
    have hiff := mem_FF_iff_mem_HH h1 hV hR hlo
    rw [htr] at hiff
    by_cases hF : x ∈ FF k
    · rw [ind_of_mem hF, ind_of_mem (hiff.mp hF), mul_one, abs_mul, abs_of_nonneg hD0,
        abs_of_nonneg (by linarith)]
      have h2 : symU phi (off d) (m - 2) x = 0 := by
        by_contra h'
        obtain ⟨h3, h4, h5⟩ := symU_ne_zero (by omega : m - 2 ≤ off d) h'
        refine hA ⟨by omega, V_mono (nn_mono (by omega)) h4, ?_⟩
        have h6 := rr_succ h3
        rw [show m - 2 + 1 = m - 1 by omega] at h6
        rw [h6]
        exact h5.le
      rw [h2, sub_zero] at hDt
      have h5 : (1 - symDt phi (off d) m x) * symD phi (off d) m x ≤
          1 - symU phi (off d) (min (m + 1) (off d)) x := by
        rw [← hDt]
        nlinarith
      refine h5.trans ?_
      split_ifs with hmL
      · rw [min_eq_left (by omega)]
        refine one_sub_symU_le_bnd (by omega) hmL (V_mono (nn_mono (Nat.le_succ m)) hV) ?_
        rw [rr_succ h1]
        exact hR.le
      · have hmd : m = off d := by omega
        have hkd : k + 1 = d := by
          have := off_strictMono.lt_iff_lt.not.mp (by omega : ¬ off (k + 1) < off d)
          omega
        rw [min_eq_right (by omega)]
        have h7 := absMax_le_of_mem_FF hF
        rw [hkd, ← hmd] at h7
        have h8 := one_sub_symU_le_bnd h1 hL hV h7
        rwa [hmd] at h8
    · rw [ind_of_notMem hF, ind_of_notMem fun h => hF (hiff.mpr h), mul_zero, sub_zero, zero_mul,
        abs_zero]
      exact hb2

/-- Each `η_j` occurs at most four times, over all trees together. -/
theorem sum_abs_symE_le_bnd (hd : 1 ≤ d) (x : Fin d → ℤ) :
    ∑ k ∈ Finset.range d, |symE k x| ≤ 4 * ∑ j ∈ Finset.Icc 1 (off d), bnd j x := by
  have hL : 1 ≤ off d := hd.trans (le_off d)
  have hfirst : ∀ k ∈ Finset.range d,
      |ind (FF k) x * (1 - symU phi (off d) (off (k + 1)) x)| ≤ bnd (off (k + 1)) x := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hF : x ∈ FF k
    · rw [ind_of_mem hF, one_mul,
        abs_of_nonneg (by linarith [scales_phi.symU_le_one (off (k + 1)) x])]
      refine one_sub_symU_le_bnd ((Nat.succ_pos k).trans_le (le_off (k + 1)))
        (off_strictMono.monotone hk) ?_ (absMax_le_of_mem_FF hF)
      rw [nn, tr_off_succ]
      exact hF.1
    · rw [ind_of_notMem hF, zero_mul, abs_zero]
      exact bnd_nonneg _ x
  have hone : ∀ k ∈ Finset.range d, |symE k x| ≤ bnd (off (k + 1)) x +
      ∑ m ∈ Ik k, ((if 2 ≤ m then bnd (m - 1) x else 0) +
        (if m < off d then bnd (m + 1) x else bnd (off d) x)) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [symE_eq hk']
    refine (abs_add_le _ _).trans (add_le_add (hfirst k hk) ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m hm => abs_term_le hm hk' x)
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_add_distrib, sum_Ik, Finset.sum_add_distrib]
  -- first terms: distinct indices `off 1 < off 2 < …`
  have hA : ∑ k ∈ Finset.range d, bnd (off (k + 1)) x ≤ ∑ j ∈ Finset.Icc 1 (off d), bnd j x := by
    have hinj : Set.InjOn (fun k => off (k + 1)) (Finset.range d : Set ℕ) := fun a _ b _ h => by
      have := off_strictMono.injective h
      omega
    rw [← Finset.sum_image (f := fun j => bnd j x) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => bnd_nonneg j x
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Icc.mpr ⟨(Nat.succ_pos k).trans_le (le_off (k + 1)),
      off_strictMono.monotone (Finset.mem_range.mp hk)⟩
  obtain ⟨q, hq⟩ : ∃ q, off d = q + 1 := ⟨off d - 1, by omega⟩
  rw [hq] at hA ⊢
  have e1 := sum_shift_down (fun j => bnd j x) q
  have e2 := sum_shift_up (fun j => bnd j x) q
  have e3 : ∑ m ∈ Finset.Icc 1 (q + 1), (if m < q + 1 then bnd (m + 1) x else bnd (q + 1) x) =
      ∑ m ∈ Finset.Icc 1 q, bnd (m + 1) x + bnd (q + 1) x := by
    rw [Finset.sum_Icc_succ_top (by omega), ite_eq_right (lt_irrefl _)]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [ite_eq_left (by omega)]
  have e4 := Finset.sum_Icc_succ_top (show 1 ≤ q + 1 by omega) fun j => bnd j x
  have h1 := bnd_nonneg 1 x
  have h3 := bnd_nonneg (q + 1) x
  have h2 : 0 ≤ ∑ j ∈ Finset.Icc 1 q, bnd j x := Finset.sum_nonneg fun j _ => bnd_nonneg j x
  rw [e1, e3]
  linarith

/-- **`∑_k ∑_x |e_k(x)| ≤ 1`**, over any finite set of frequencies. -/
theorem sum_abs_symE_le (hd : 1 ≤ d) (S : Finset (Fin d → ℤ)) :
    ∑ x ∈ S, ∑ k ∈ Finset.range d, |symE k x| ≤ 1 := by
  calc ∑ x ∈ S, ∑ k ∈ Finset.range d, |symE k x|
      ≤ ∑ x ∈ S, 4 * ∑ j ∈ Finset.Icc 1 (off d), bnd j x :=
        Finset.sum_le_sum fun x _ => sum_abs_symE_le_bnd hd x
    _ = 4 * ∑ j ∈ Finset.Icc 1 (off d), ∑ x ∈ S, bnd j x := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * ∑ j ∈ Finset.Icc 1 (off d), (1 / 2 : ℝ) ^ j / 4 := by
        gcongr with j hj
        exact sum_bnd_le (Finset.mem_Icc.mp hj).1 S
    _ ≤ 1 := by
        rw [← Finset.sum_div, sum_half_pow]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ off d := by positivity
        linarith

end TorusMaximal
