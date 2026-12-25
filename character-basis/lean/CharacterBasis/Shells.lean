import CharacterBasis.RieszLex

/-!
# Decomposition of the multiplier into scales

Lemma 4.2 of the paper: `Construction.T_A_eq` and `Construction.norm_remainder_le`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-! ## Lemma 4.2 (`lem:shells`): the decomposition of `T_A` into scales

Section 4 of the paper, for arbitrary data of the construction `D : Construction n N` (they exist
for all `n, N ≥ 1`). The lemma is UNCONDITIONAL: it uses neither `RieszBound` nor any other
hypothesis from the literature.

In the paper `Φ_l` is convolution with a product of Fejér kernels, i.e. the multiplier with symbol
`∏_i (1 - |x_i|/R_l)_+`. Here `Φ_l, U_m, D_m, D̃_m` are given directly by their symbols; the fact
that the kernel of `Φ_l` is a probability density is not used by Lemma 4.2 (only Lemma 4.1 needs
it). -/

section Scales

/-- The Fourier multiplier with (real) symbol `σ`: `f ↦ ∑_y σ(y) \hat f(y) χ_y`, where
`\hat f(y) = ∫ f \overline{χ_y}`. The result is a trigonometric polynomial. The definition makes
sense when the sum is finite, i.e. when `σ` has finite support (then `f` may be any function in
`L^p`) or `f` is a trigonometric polynomial (then `σ` is arbitrary), see Conventions. -/
def mult {n : ℕ} (σ : (Fin n → ℤ) → ℝ) (f : (Fin n → UnitAddCircle) → ℂ) :
    C(Fin n → UnitAddCircle, ℂ) :=
  ∑ᶠ y : Fin n → ℤ, ((σ y : ℂ) * ∫ x, f x * conj (charN y x) ∂haarN n) • charN y

/-- The multiplier with a finitely supported symbol `σ` as a bounded operator on `L^p(𝕋^n)`. -/
def multLp {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : (Fin n → ℤ) → ℝ) :
    Lp ℂ p (haarN n) →L[ℂ] Lp ℂ p (haarN n) :=
  ∑ᶠ y : Fin n → ℤ, (σ y : ℂ) •
    (coeff (haarN n) p (charN y)).smulRight (ContinuousMap.toLp p (haarN n) ℂ (charN y))

/-- The indicator function `𝟏_B` of a set `B ⊂ ℤ^n`; `mult (ind B)` is `T_B` of the paper. -/
def ind {n : ℕ} (B : Set (Fin n → ℤ)) : (Fin n → ℤ) → ℝ := B.indicator 1

lemma mult_eq_sum {n : ℕ} {σ : (Fin n → ℤ) → ℝ} {S : Finset (Fin n → ℤ)}
    (hσ : ∀ y ∉ S, σ y = 0) (f : (Fin n → UnitAddCircle) → ℂ) :
    mult σ f = ∑ y ∈ S, ((σ y : ℂ) * ∫ x, f x * conj (charN y x) ∂haarN n) • charN y := by
  refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
  by_contra hyS
  refine hy ?_
  have hyS : y ∉ S := hyS
  simp only [hσ y hyS, Complex.ofReal_zero, zero_mul, zero_smul]

lemma mult_sum {n : ℕ} (σ : (Fin n → ℤ) → ℝ) (S : Finset (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) :
    mult σ (∑ y ∈ S, a y • charN y : C(Fin n → UnitAddCircle, ℂ)) =
      ∑ y ∈ S, ((σ y : ℂ) * a y) • charN y := by
  have h : ∀ y, ∫ x, (∑ z ∈ S, a z • charN z : C(Fin n → UnitAddCircle, ℂ)) x *
      conj (charN y x) ∂haarN n = if y ∈ S then a y else 0 := fhat_sum S a
  rw [mult, finsum_eq_sum_of_support_subset (s := S)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [h, ite_eq_left hy]
  · intro y hy
    by_contra hyS
    refine hy ?_
    have hyS : y ∉ S := hyS
    simp only [h, hyS, ite_false, mul_zero, zero_smul]

/-- Sanity check: `mult σ χ_y = σ(y) χ_y`. -/
theorem mult_charN {n : ℕ} (σ : (Fin n → ℤ) → ℝ) (y : Fin n → ℤ) :
    mult σ (charN y) = (σ y : ℂ) • charN y := by
  have h := mult_sum σ {y} fun _ => 1
  rw [Finset.sum_singleton, Finset.sum_singleton, one_smul, mul_one] at h
  exact h

private lemma multLp_eq_sum {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {σ : (Fin n → ℤ) → ℝ}
    {S : Finset (Fin n → ℤ)} (hσ : ∀ y ∉ S, σ y = 0) :
    multLp p σ = ∑ y ∈ S, (σ y : ℂ) • (coeff (haarN n) p (charN y)).smulRight
      (ContinuousMap.toLp p (haarN n) ℂ (charN y)) := by
  refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
  by_contra hyS
  refine hy ?_
  have hyS : y ∉ S := hyS
  simp only [hσ y hyS, Complex.ofReal_zero, zero_smul]

/-- `multLp p σ` is the same multiplier as `mult σ`, for finitely supported `σ`. -/
private lemma multLp_apply {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {σ : (Fin n → ℤ) → ℝ}
    {S : Finset (Fin n → ℤ)} (hσ : ∀ y ∉ S, σ y = 0) (f : Lp ℂ p (haarN n)) :
    multLp p σ f = ContinuousMap.toLp p (haarN n) ℂ (mult σ f) := by
  rw [multLp_eq_sum p hσ, mult_eq_sum hσ]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, coeff_apply, map_sum, map_smul, smul_smul]

private lemma norm_charN {n : ℕ} (y : Fin n → ℤ) : ‖charN y‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun x => (norm_charN_apply y x).le

private lemma norm_toLp_charN_le {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (y : Fin n → ℤ) :
    ‖ContinuousMap.toLp p (haarN n) ℂ (charN y)‖ ≤ 1 := by
  have hae : ∀ᵐ x ∂haarN n, ‖ContinuousMap.toLp p (haarN n) ℂ (charN y) x‖ ≤ 1 := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n) (charN y)] with x hx
    rw [hx, norm_charN_apply]
  have h := Lp.norm_le_of_ae_bound zero_le_one hae
  have hu : measureUnivNNReal (haarN n) = 1 := by simp [measureUnivNNReal]
  rw [hu] at h
  simpa only [NNReal.coe_one, Real.one_rpow, one_mul] using h

/-- "The norm of a multiplier is at most the `ℓ¹` norm of its symbol" (end of the proof of
Lemma 4.2), for a finitely supported symbol and every `1 ≤ p ≤ ∞`. -/
theorem norm_multLp_le {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {σ : (Fin n → ℤ) → ℝ}
    (hσ : (Function.support σ).Finite) : ‖multLp p σ‖ ≤ ∑ᶠ y, |σ y| := by
  have h0 : ∀ y ∉ hσ.toFinset, σ y = 0 := fun y hy => by simpa using hy
  rw [multLp_eq_sum p h0, finsum_eq_sum_of_support_subset (s := hσ.toFinset)]
  · refine norm_sum_le_of_le _ fun y _ => ?_
    have h1 : ‖coeff (haarN n) p (charN y)‖ ≤ 1 :=
      (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans (norm_charN y)
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_mul h1 (norm_toLp_charN_le p y) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  · intro y hy
    by_contra h
    refine hy ?_
    have h : y ∉ hσ.toFinset := h
    simp only [h0 y h, abs_zero]

namespace Construction

variable {n N : ℕ} (D : Construction n N)

/-- The symbol of `Φ_l`: `∏_{i=1}^n (1 - |x_i|/R_l)_+`. -/
def phi (l : ℕ) (x : Fin n → ℤ) : ℝ := ∏ i, max (1 - |(x i : ℝ)| / (D.R l : ℝ)) 0

/-- The symbol `U_m = ∏_{l=m}^L Φ_l²` for `1 ≤ m ≤ L` and `U_m = 0` for `m ≤ 0` (the indices are
in `ℕ`, so `m ≤ 0` means `m = 0`). -/
def symU (m : ℕ) (x : Fin n → ℤ) : ℝ :=
  if m = 0 then 0 else ∏ l ∈ Finset.Icc m D.L, D.phi l x ^ 2

/-- The symbol `D_m = U_m - U_{m-1}` for `1 ≤ m ≤ L` and `D_0 = D_{L+1} = 0`. -/
def symD (m : ℕ) (x : Fin n → ℤ) : ℝ :=
  if 1 ≤ m ∧ m ≤ D.L then D.symU m x - D.symU (m - 1) x else 0

/-- The symbol `D̃_m = D_{m-1} + D_m + D_{m+1}` (used for `1 ≤ m ≤ L`). -/
def symDt (m : ℕ) (x : Fin n → ℤ) : ℝ := D.symD (m - 1) x + D.symD m x + D.symD (m + 1) x

/-- The symbol of the remainder `ℛ = T_A - ∑_{m=1}^L D̃_m T_{H_m} D_m`. It does not depend
on `p`. -/
def symE (x : Fin n → ℤ) : ℝ :=
  ind D.A x - ∑ m ∈ Finset.Icc 1 D.L, D.symDt m x * ind (D.H m) x * D.symD m x

/-- The remainder `ℛ` as an operator on `L^p(𝕋^n)`. -/
def remainder (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℂ p (haarN n) →L[ℂ] Lp ℂ p (haarN n) :=
  multLp p D.symE

private lemma phi_nonneg (l : ℕ) (x : Fin n → ℤ) : 0 ≤ D.phi l x :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

private lemma phi_le_one (l : ℕ) (x : Fin n → ℤ) : D.phi l x ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _ _ => le_max_right _ _) fun i _ => max_le ?_ zero_le_one
  have : 0 ≤ |(x i : ℝ)| / (D.R l : ℝ) := by positivity
  linarith

lemma symU_zero (x : Fin n → ℤ) : D.symU 0 x = 0 := by simp only [symU, ite_true]

private lemma symU_nonneg (m : ℕ) (x : Fin n → ℤ) : 0 ≤ D.symU m x := by
  unfold symU
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun _ _ => sq_nonneg _

private lemma symU_le_one (m : ℕ) (x : Fin n → ℤ) : D.symU m x ≤ 1 := by
  unfold symU
  split_ifs
  · exact zero_le_one
  · exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _)
      fun l _ => pow_le_one₀ (D.phi_nonneg l x) (D.phi_le_one l x)

/-- `U_m = Φ_m² U_{m+1}` for `1 ≤ m < L`. -/
private lemma symU_eq_mul {m : ℕ} (h1 : 1 ≤ m) (hL : m < D.L) (x : Fin n → ℤ) :
    D.symU m x = D.phi m x ^ 2 * D.symU (m + 1) x := by
  have hI : Finset.Icc m D.L = insert m (Finset.Icc (m + 1) D.L) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  simp only [symU, show m ≠ 0 by omega, show m + 1 ≠ 0 by omega, ite_false]
  rw [hI, Finset.prod_insert (by simp)]

private lemma symU_mono (x : Fin n → ℤ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ D.L) :
    D.symU j x ≤ D.symU k x := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine (ih (by omega)).trans ?_
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [symU_zero]
      exact D.symU_nonneg _ x
    · rw [D.symU_eq_mul h (by omega)]
      exact mul_le_of_le_one_left (D.symU_nonneg _ x)
        (pow_le_one₀ (D.phi_nonneg k x) (D.phi_le_one k x))

private lemma symD_of_mem {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L) (x : Fin n → ℤ) :
    D.symD m x = D.symU m x - D.symU (m - 1) x := by
  rw [symD, ite_eq_left ⟨h1, hL⟩]

lemma R_pos (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L) :
    0 < D.R m :=
  (Nat.zero_le _).trans_lt (D.N_le_and_lt_R hn hN m h1 hL).2

private lemma abs_coord_le (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ (absMax x : ℝ) := by
  exact_mod_cast abs_le_absMax x i

private lemma one_sub_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : 1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hp : ∏ i ∈ s, f i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma one_sub_phi_sq_le (l : ℕ) (x : Fin n → ℤ) :
    1 - D.phi l x ^ 2 ≤ 2 * (n : ℝ) * (absMax x : ℝ) / (D.R l : ℝ) := by
  have h0 := D.phi_nonneg l x
  have h1 := D.phi_le_one l x
  have h2 : 1 - D.phi l x ≤ (n : ℝ) * ((absMax x : ℝ) / (D.R l : ℝ)) := by
    refine (one_sub_prod_le Finset.univ _ (fun _ _ => le_max_right _ _) fun i _ => ?_).trans ?_
    · refine max_le ?_ zero_le_one
      have : 0 ≤ |(x i : ℝ)| / (D.R l : ℝ) := by positivity
      linarith
    · have h3 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          1 - max (1 - |(x i : ℝ)| / (D.R l : ℝ)) 0 ≤ (absMax x : ℝ) / (D.R l : ℝ) := by
        intro i _
        have h4 := le_max_left (1 - |(x i : ℝ)| / (D.R l : ℝ)) 0
        have h5 : |(x i : ℝ)| / (D.R l : ℝ) ≤ (absMax x : ℝ) / (D.R l : ℝ) :=
          div_le_div_of_nonneg_right (abs_coord_le x i) (Nat.cast_nonneg _)
        linarith
      refine (Finset.sum_le_sum h3).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
  have h6 : 2 * (n : ℝ) * (absMax x : ℝ) / (D.R l : ℝ) =
      2 * ((n : ℝ) * ((absMax x : ℝ) / (D.R l : ℝ))) := by ring
  rw [h6]
  nlinarith

/-- `R_{m+1} ≥ 2 R_m` (the sentence after (3.1)). -/
theorem two_mul_R_le (hn : 1 ≤ n) {m : ℕ} (h1 : 1 ≤ m) (hL : m < D.L) :
    2 * D.R m ≤ D.R (m + 1) := by
  have h := D.R_ge (m + 1) (by omega) hL
  rw [D.r_succ m h1 hL] at h
  refine le_trans ?_ h
  have e1 : 2 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have e2 : 1 ≤ (2 * D.R m + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have e3 : D.R m ≤ 16 * n * D.R m := Nat.le_mul_of_pos_left _ (by omega)
  exact Nat.mul_le_mul e1 (e3.trans (Nat.le_mul_of_pos_right _ e2))

/-- Property (a), `0 ≤ D_m ≤ 1`. -/
theorem symD_mem_Icc (m : ℕ) (x : Fin n → ℤ) : 0 ≤ D.symD m x ∧ D.symD m x ≤ 1 := by
  unfold symD
  split_ifs with h
  · have h1 := D.symU_mono x (Nat.sub_le m 1) h.2
    exact ⟨by linarith, by linarith [D.symU_le_one m x, D.symU_nonneg (m - 1) x]⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Property (a), the telescoping formula `D̃_m = U_{min(m+1,L)} - U_{m-2}` for `1 ≤ m ≤ L`. (For
`m = 1` subtraction in `ℕ` gives `U_0 = 0`, in agreement with `U_{-1} = 0` in the paper.) -/
theorem symDt_eq {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L) (x : Fin n → ℤ) :
    D.symDt m x = D.symU (min (m + 1) D.L) x - D.symU (m - 2) x := by
  have h0 : D.symD (m - 1) x = D.symU (m - 1) x - D.symU (m - 2) x := by
    rcases Nat.lt_or_ge m 2 with h | h
    · obtain rfl : m = 1 := by omega
      simp [symD]
    · rw [D.symD_of_mem (by omega) (by omega), Nat.sub_sub]
  have h2 : D.symD (m + 1) x = D.symU (min (m + 1) D.L) x - D.symU m x := by
    rcases Nat.lt_or_ge m D.L with h | h
    · rw [min_eq_left (by omega), D.symD_of_mem (m := m + 1) (by omega) h,
        Nat.add_sub_cancel]
    · obtain rfl : m = D.L := by omega
      rw [min_eq_right (by omega), symD, ite_eq_right (by omega), sub_self]
  rw [symDt, h0, D.symD_of_mem h1 hL, h2]
  ring

/-- Property (a), `0 ≤ D̃_m ≤ 1`. -/
theorem symDt_mem_Icc {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L) (x : Fin n → ℤ) :
    0 ≤ D.symDt m x ∧ D.symDt m x ≤ 1 := by
  constructor
  · exact add_nonneg (add_nonneg (D.symD_mem_Icc _ x).1 (D.symD_mem_Icc _ x).1)
      (D.symD_mem_Icc _ x).1
  · rw [D.symDt_eq h1 hL]
    linarith [D.symU_le_one (min (m + 1) D.L) x, D.symU_nonneg (m - 2) x]

/-- Property (b): `U_m(x) = 0` and `D_m(x) = 0` when `1 ≤ m ≤ L` and `|x| ≥ R_m`. -/
theorem symU_eq_zero_and_symD_eq_zero (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m)
    (hL : m ≤ D.L) {x : Fin n → ℤ} (hx : D.R m ≤ absMax x) :
    D.symU m x = 0 ∧ D.symD m x = 0 := by
  have hU : D.symU m x = 0 := by
    simp only [symU, show m ≠ 0 by omega, ite_false]
    refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩) ?_
    obtain ⟨i, hi⟩ := exists_abs_eq_absMax hn x
    have hphi : D.phi m x = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right ?_)
      have hR : (0 : ℝ) < D.R m := by exact_mod_cast D.R_pos hn hN h1 hL
      have h2 : (D.R m : ℝ) ≤ |(x i : ℝ)| := by
        have : (D.R m : ℤ) ≤ |x i| := by rw [hi]; exact_mod_cast hx
        exact_mod_cast this
      linarith [(one_le_div hR).mpr h2]
    rw [hphi]
    norm_num
  refine ⟨hU, ?_⟩
  have h2 := D.symU_mono x (Nat.sub_le m 1) hL
  rw [D.symD_of_mem h1 hL]
  linarith [D.symU_nonneg (m - 1) x]

private lemma sum_inv_R_le (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) : ∀ k, m ≤ k →
    k ≤ D.L → ∑ l ∈ Finset.Icc m k, ((D.R l : ℝ))⁻¹ ≤ 2 * ((D.R m : ℝ))⁻¹ - ((D.R k : ℝ))⁻¹ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    rw [Finset.Icc_self, Finset.sum_singleton]
    linarith
  | succ k hk ih =>
    intro hL
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ih := ih (by omega)
    have hpos : (0 : ℝ) < D.R k := by exact_mod_cast D.R_pos hn hN (h1.trans hk) (by omega)
    have h2 : 2 * (D.R k : ℝ) ≤ D.R (k + 1) := by
      exact_mod_cast D.two_mul_R_le hn (h1.trans hk) (by omega)
    have h3 : ((D.R (k + 1) : ℝ))⁻¹ ≤ (2 * (D.R k : ℝ))⁻¹ := inv_anti₀ (by positivity) h2
    rw [mul_inv] at h3
    linarith

/-- Property (c): `1 - U_m(x) ≤ ∑_{l ≥ m} 2n|x|/R_l ≤ 4n|x|/R_m` for `1 ≤ m ≤ L`. -/
theorem one_sub_symU_le (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L)
    (x : Fin n → ℤ) :
    1 - D.symU m x ≤ ∑ l ∈ Finset.Icc m D.L, 2 * (n : ℝ) * (absMax x : ℝ) / (D.R l : ℝ) ∧
    ∑ l ∈ Finset.Icc m D.L, 2 * (n : ℝ) * (absMax x : ℝ) / (D.R l : ℝ) ≤
      4 * (n : ℝ) * (absMax x : ℝ) / (D.R m : ℝ) := by
  constructor
  · simp only [symU, show m ≠ 0 by omega, ite_false]
    refine (one_sub_prod_le _ _ (fun _ _ => sq_nonneg _)
      fun l _ => pow_le_one₀ (D.phi_nonneg l x) (D.phi_le_one l x)).trans ?_
    exact Finset.sum_le_sum fun l _ => D.one_sub_phi_sq_le l x
  · have h := D.sum_inv_R_le hn hN h1 D.L hL le_rfl
    have h0 : (0 : ℝ) ≤ ((D.R D.L : ℝ))⁻¹ := by positivity
    simp only [div_eq_mul_inv]
    rw [← Finset.mul_sum]
    calc 2 * (n : ℝ) * (absMax x : ℝ) * ∑ l ∈ Finset.Icc m D.L, ((D.R l : ℝ))⁻¹
        ≤ 2 * (n : ℝ) * (absMax x : ℝ) * (2 * ((D.R m : ℝ))⁻¹) := by
          gcongr
          linarith
      _ = 4 * (n : ℝ) * (absMax x : ℝ) * ((D.R m : ℝ))⁻¹ := by ring

/-- `η_j 𝟏_{|x| ≤ r_j}`, where `η_j = 4 n r_j / R_j`. -/
private def bnd (j : ℕ) (x : Fin n → ℤ) : ℝ :=
  if absMax x ≤ D.M (D.c j) then 4 * (n : ℝ) * (D.M (D.c j) : ℝ) / (D.R j : ℝ) else 0

private lemma bnd_nonneg (j : ℕ) (x : Fin n → ℤ) : 0 ≤ D.bnd j x := by
  unfold bnd
  split_ifs
  · positivity
  · exact le_rfl

private lemma one_sub_symU_le_bnd (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L)
    {x : Fin n → ℤ} (hx : absMax x ≤ D.M (D.c m)) : 1 - D.symU m x ≤ D.bnd m x := by
  obtain ⟨a, b⟩ := D.one_sub_symU_le hn hN h1 hL x
  refine (a.trans b).trans ?_
  rw [bnd, ite_eq_left hx]
  have : (absMax x : ℝ) ≤ (D.M (D.c m) : ℝ) := by exact_mod_cast hx
  gcongr

private lemma ind_nonneg (B : Set (Fin n → ℤ)) (x : Fin n → ℤ) : 0 ≤ ind B x := by
  classical
  simp only [ind, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> norm_num

private lemma ind_le_one (B : Set (Fin n → ℤ)) (x : Fin n → ℤ) : ind B x ≤ 1 := by
  classical
  simp only [ind, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> norm_num

private lemma ind_of_mem {B : Set (Fin n → ℤ)} {x : Fin n → ℤ} (h : x ∈ B) : ind B x = 1 := by
  simp only [ind, Set.indicator_of_mem h, Pi.one_apply]

private lemma ind_of_notMem {B : Set (Fin n → ℤ)} {x : Fin n → ℤ} (h : x ∉ B) : ind B x = 0 := by
  simp only [ind, Set.indicator_of_notMem h]

private lemma absMax_le_M_of_mem_A (hn : 1 ≤ n) (hN : 1 ≤ N) (hL : 1 ≤ D.L) {x : Fin n → ℤ}
    (hx : x ∈ D.A) : absMax x ≤ D.M (D.c D.L) := by
  have h := D.absMax_le_of_mem_A hn hN hx
  simp only [r, show D.L ≠ 0 by omega, ite_false] at h
  exact_mod_cast h

/-- The estimate of the `m`-th term in the two ranges from the proof of Lemma 4.2. -/
private lemma abs_term_le (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L)
    (x : Fin n → ℤ) :
    |(D.symDt m x * ind (D.H m) x - ind D.A x) * D.symD m x| ≤
      (if 2 ≤ m then D.bnd (m - 1) x else 0) +
        (if m < D.L then D.bnd (m + 1) x else D.bnd D.L x) := by
  obtain ⟨hD0, hD1⟩ := D.symD_mem_Icc m x
  obtain ⟨ht0, ht1⟩ := D.symDt_mem_Icc h1 hL x
  have hb1 : 0 ≤ (if 2 ≤ m then D.bnd (m - 1) x else 0) := by
    split_ifs
    exacts [D.bnd_nonneg _ x, le_rfl]
  have hb2 : 0 ≤ (if m < D.L then D.bnd (m + 1) x else D.bnd D.L x) := by
    split_ifs
    exacts [D.bnd_nonneg _ x, D.bnd_nonneg _ x]
  rcases le_or_gt (D.R m) (absMax x) with hR | hR
  · rw [(D.symU_eq_zero_and_symD_eq_zero hn hN h1 hL hR).2, mul_zero, abs_zero]
    exact add_nonneg hb1 hb2
  by_cases hlo : D.r (m - 1) < (absMax x : ℤ)
  · -- the range `r_{m-1} < |x| < R_m`
    refine le_add_of_nonneg_of_le hb1 ?_
    have hiff := D.mem_A_iff_mem_H hn hN h1 hL x hlo hR
    by_cases hA : x ∈ D.A
    · rw [ind_of_mem hA, ind_of_mem (hiff.mp hA), mul_one, abs_mul, abs_of_nonneg hD0,
        abs_of_nonpos (by linarith)]
      have h2 : D.symU (m - 2) x = 0 := by
        rcases Nat.lt_or_ge m 3 with h | h
        · rw [show m - 2 = 0 by omega, symU_zero]
        · refine (D.symU_eq_zero_and_symD_eq_zero hn hN (by omega) (by omega) ?_).1
          have h3 := D.r_succ (m - 2) (by omega) (by omega)
          rw [show m - 2 + 1 = m - 1 by omega] at h3
          simp only [r, show m - 1 ≠ 0 by omega, ite_false, h3] at hlo
          omega
      have h4 := D.symDt_eq h1 hL x
      rw [h2, sub_zero] at h4
      have h5 : -(D.symDt m x - 1) * D.symD m x ≤ 1 - D.symU (min (m + 1) D.L) x := by
        rw [← h4]
        nlinarith
      refine h5.trans ?_
      split_ifs with hm
      · rw [min_eq_left (by omega)]
        refine D.one_sub_symU_le_bnd hn hN (by omega) hm ?_
        rw [D.r_succ m h1 hm]
        exact hR.le
      · rw [min_eq_right (by omega)]
        exact D.one_sub_symU_le_bnd hn hN (by omega) le_rfl
          (D.absMax_le_M_of_mem_A hn hN (by omega) hA)
    · rw [ind_of_notMem hA, ind_of_notMem fun h => hA (hiff.mpr h), mul_zero, sub_zero, zero_mul,
        abs_zero]
      exact hb2
  · -- the range `|x| ≤ r_{m-1}`, nonempty only for `m ≥ 2`
    refine le_add_of_le_of_nonneg ?_ hb2
    have hm : 2 ≤ m := by
      by_contra h
      simp only [r, show m - 1 = 0 by omega, ite_true] at hlo
      omega
    rw [ite_eq_left hm]
    have hx : absMax x ≤ D.M (D.c (m - 1)) := by
      simp only [r, show m - 1 ≠ 0 by omega, ite_false] at hlo
      omega
    refine le_trans ?_ (D.one_sub_symU_le_bnd hn hN (by omega) (by omega) hx)
    have h2 : D.symD m x ≤ 1 - D.symU (m - 1) x := by
      rw [D.symD_of_mem h1 hL]
      linarith [D.symU_le_one m x]
    refine le_trans ?_ h2
    rw [abs_mul, abs_of_nonneg hD0]
    refine mul_le_of_le_one_left hD0 (abs_le.mpr ?_)
    have h3 := mul_nonneg ht0 (ind_nonneg (D.H m) x)
    have h4 := (mul_le_mul ht1 (ind_le_one (D.H m) x) (ind_nonneg (D.H m) x) zero_le_one).trans_eq
      (one_mul 1)
    constructor <;> linarith [ind_nonneg D.A x, ind_le_one D.A x]

private lemma sum_symD (x : Fin n → ℤ) : ∀ k ≤ D.L,
    ∑ m ∈ Finset.Icc 1 k, D.symD m x = D.symU k x := by
  intro k
  induction k with
  | zero => intro _; simp [symU_zero]
  | succ k ih =>
    intro hk
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), D.symD_of_mem (by omega) hk,
      Nat.add_sub_cancel]
    ring

/-- The formula for the symbol of the remainder from the proof of Lemma 4.2:
`e = 𝟏_A (1 - U_L) - ∑_{m=1}^L (D̃_m 𝟏_{H_m} - 𝟏_A) D_m`. -/
theorem symE_eq (x : Fin n → ℤ) :
    D.symE x = ind D.A x * (1 - D.symU D.L x) -
      ∑ m ∈ Finset.Icc 1 D.L, (D.symDt m x * ind (D.H m) x - ind D.A x) * D.symD m x := by
  have h : ∑ m ∈ Finset.Icc 1 D.L, (D.symDt m x * ind (D.H m) x - ind D.A x) * D.symD m x =
      ∑ m ∈ Finset.Icc 1 D.L, D.symDt m x * ind (D.H m) x * D.symD m x -
        ind D.A x * D.symU D.L x := by
    rw [← D.sum_symD x D.L le_rfl, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h, symE]
  ring

private lemma sum_shift_down (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 (k + 1), (if 2 ≤ m then f (m - 1) else 0) = ∑ j ∈ Finset.Icc 1 k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel]

private lemma sum_shift_up (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, f (m + 1) + f 1 = ∑ j ∈ Finset.Icc 1 (k + 1), f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (b := k + 1) (by omega), ← ih]
    ring

/-- Each `η_j 𝟏_{|x| ≤ r_j}` occurs in the bound for `|e(x)|` at most three times. -/
private lemma abs_symE_le (hn : 1 ≤ n) (hN : 1 ≤ N) (x : Fin n → ℤ) :
    |D.symE x| ≤ 3 * ∑ j ∈ Finset.Icc 1 D.L, D.bnd j x := by
  have hL : 1 ≤ D.L := by
    obtain ⟨m, h1, h2, -⟩ := D.exists_index IsNode.root
    omega
  have hfirst : |ind D.A x * (1 - D.symU D.L x)| ≤ D.bnd D.L x := by
    by_cases hA : x ∈ D.A
    · rw [ind_of_mem hA, one_mul, abs_of_nonneg (by linarith [D.symU_le_one D.L x])]
      exact D.one_sub_symU_le_bnd hn hN hL le_rfl (D.absMax_le_M_of_mem_A hn hN hL hA)
    · rw [ind_of_notMem hA, zero_mul, abs_zero]
      exact D.bnd_nonneg _ x
  have hsum : |∑ m ∈ Finset.Icc 1 D.L,
      (D.symDt m x * ind (D.H m) x - ind D.A x) * D.symD m x| ≤
      ∑ m ∈ Finset.Icc 1 D.L, (if 2 ≤ m then D.bnd (m - 1) x else 0) +
        ∑ m ∈ Finset.Icc 1 D.L, (if m < D.L then D.bnd (m + 1) x else D.bnd D.L x) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [Finset.mem_Icc] at hm
    exact D.abs_term_le hn hN hm.1 hm.2 x
  have htri := abs_sub (ind D.A x * (1 - D.symU D.L x))
    (∑ m ∈ Finset.Icc 1 D.L, (D.symDt m x * ind (D.H m) x - ind D.A x) * D.symD m x)
  rw [← D.symE_eq x] at htri
  obtain ⟨k, hk⟩ : ∃ k, D.L = k + 1 := ⟨D.L - 1, by omega⟩
  rw [hk] at htri hfirst hsum ⊢
  have e1 := sum_shift_down (fun j => D.bnd j x) k
  have e2 := sum_shift_up (fun j => D.bnd j x) k
  have e3 : ∑ m ∈ Finset.Icc 1 (k + 1),
      (if m < k + 1 then D.bnd (m + 1) x else D.bnd (k + 1) x) =
      ∑ m ∈ Finset.Icc 1 k, D.bnd (m + 1) x + D.bnd (k + 1) x := by
    rw [Finset.sum_Icc_succ_top (by omega), ite_eq_right (lt_irrefl _)]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [ite_eq_left (by omega)]
  have e4 := Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega) fun j => D.bnd j x
  have h1 := D.bnd_nonneg 1 x
  have h2 : 0 ≤ ∑ j ∈ Finset.Icc 1 k, D.bnd j x := Finset.sum_nonneg fun j _ => D.bnd_nonneg j x
  rw [e1, e3] at hsum
  linarith

/-- The cube `{|x| ≤ K}` as a finite set. -/
def ball (n K : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) (K : ℤ)

lemma mem_ball_of_le {K : ℕ} {x : Fin n → ℤ} (h : absMax x ≤ K) : x ∈ ball n K := by
  rw [ball, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have h2 := abs_le.mp (abs_le_absMax x i)
  constructor <;> omega

/-- `∑_x η_j 𝟏_{|x| ≤ r_j} ≤ η_j (2 r_j + 1)^n ≤ 2^{-j}/4`. -/
private lemma sum_bnd_le (hn : 1 ≤ n) (hN : 1 ≤ N) {j : ℕ} (h1 : 1 ≤ j) (hL : j ≤ D.L)
    (S : Finset (Fin n → ℤ)) : ∑ x ∈ S, D.bnd j x ≤ (1 / 2 : ℝ) ^ j / 4 := by
  classical
  have hR : (0 : ℝ) < D.R j := by exact_mod_cast D.R_pos hn hN h1 hL
  have hge : (2 : ℝ) ^ j * (16 * n * D.M (D.c j) * (2 * D.M (D.c j) + 1) ^ n) ≤ D.R j := by
    exact_mod_cast D.R_ge j h1 hL
  have hcard : ((S.filter fun x => absMax x ≤ D.M (D.c j)).card : ℝ) ≤
      (2 * (D.M (D.c j) : ℝ) + 1) ^ n := by
    have h2 : (S.filter fun x => absMax x ≤ D.M (D.c j)).card ≤ (2 * D.M (D.c j) + 1) ^ n := by
      refine (Finset.card_le_card fun x hx =>
        mem_ball_of_le (Finset.mem_filter.mp hx).2).trans ?_
      rw [ball, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      refine Nat.pow_le_pow_left ?_ n
      omega
    exact_mod_cast h2
  simp only [bnd]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ((S.filter fun x => absMax x ≤ D.M (D.c j)).card : ℝ) *
        (4 * (n : ℝ) * (D.M (D.c j) : ℝ) / (D.R j : ℝ))
      ≤ (2 * (D.M (D.c j) : ℝ) + 1) ^ n * (4 * (n : ℝ) * (D.M (D.c j) : ℝ) / (D.R j : ℝ)) := by
        gcongr
    _ = (2 : ℝ) ^ j * (16 * n * D.M (D.c j) * (2 * D.M (D.c j) + 1) ^ n) / D.R j *
        ((1 / 2 : ℝ) ^ j / 4) := by
        have h3 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-(4 * (n : ℝ) * (D.M (D.c j) : ℝ) *
          (2 * (D.M (D.c j) : ℝ) + 1) ^ n / D.R j)) * h3
    _ ≤ 1 * ((1 / 2 : ℝ) ^ j / 4) := by
        gcongr
        exact (div_le_one hR).mpr hge
    _ = (1 / 2 : ℝ) ^ j / 4 := one_mul _

private lemma sum_half_pow (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ j = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
    ring

/-- A common finite set containing `A` and the supports of all `D_m`. -/
lemma exists_finset (hn : 1 ≤ n) (hN : 1 ≤ N) : ∃ S : Finset (Fin n → ℤ),
    (∀ x ∉ S, ind D.A x = 0) ∧ (∀ m, ∀ x ∉ S, D.symD m x = 0) ∧ ∀ x ∉ S, D.symE x = 0 := by
  classical
  let S := (D.finite_A hn hN).toFinset ∪ (Finset.Icc 1 D.L).biUnion fun m => ball n (D.R m)
  have hA : ∀ x ∉ S, ind D.A x = 0 := fun x hx => ind_of_notMem fun h =>
    hx (Finset.mem_union_left _ ((D.finite_A hn hN).mem_toFinset.mpr h))
  have hD : ∀ m, ∀ x ∉ S, D.symD m x = 0 := by
    intro m x hx
    by_cases hm : 1 ≤ m ∧ m ≤ D.L
    · refine (D.symU_eq_zero_and_symD_eq_zero hn hN hm.1 hm.2 ?_).2
      by_contra h
      exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨m, Finset.mem_Icc.mpr hm, mem_ball_of_le (not_le.mp h).le⟩))
    · rw [symD, ite_eq_right hm]
  refine ⟨S, hA, hD, fun x hx => ?_⟩
  rw [symE, hA x hx, Finset.sum_eq_zero fun m _ => by rw [hD m x hx, mul_zero], sub_zero]

/-- The symbol of the remainder has finite support and `∑_x |e(x)| ≤ 1`. -/
theorem symE_finite_and_sum_le_one (hn : 1 ≤ n) (hN : 1 ≤ N) :
    (Function.support D.symE).Finite ∧ ∑ᶠ x, |D.symE x| ≤ 1 := by
  obtain ⟨S, -, -, hE⟩ := D.exists_finset hn hN
  have hsub : Function.support D.symE ⊆ S := fun x hx => by
    by_contra h
    exact hx (hE x h)
  refine ⟨S.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun x hx => hsub fun h => hx (by
    simp only [h, abs_zero])]
  calc ∑ x ∈ S, |D.symE x| ≤ ∑ x ∈ S, 3 * ∑ j ∈ Finset.Icc 1 D.L, D.bnd j x :=
        Finset.sum_le_sum fun x _ => D.abs_symE_le hn hN x
    _ = 3 * ∑ j ∈ Finset.Icc 1 D.L, ∑ x ∈ S, D.bnd j x := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 3 * ∑ j ∈ Finset.Icc 1 D.L, (1 / 2 : ℝ) ^ j / 4 := by
        gcongr with j hj
        rw [Finset.mem_Icc] at hj
        exact D.sum_bnd_le hn hN hj.1 hj.2 S
    _ ≤ 1 := by
        rw [← Finset.sum_div, sum_half_pow]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ D.L := by positivity
        linarith

/-- The decomposition of Lemma 4.2 at the level of multipliers: for every function `f` (in
particular for a trigonometric polynomial)
`T_A f = ∑_{m=1}^L D̃_m (T_{H_m} (D_m f)) + ℛ f`. -/
theorem mult_ind_A_eq (hn : 1 ≤ n) (hN : 1 ≤ N) (f : (Fin n → UnitAddCircle) → ℂ) :
    mult (ind D.A) f =
      ∑ m ∈ Finset.Icc 1 D.L, mult (D.symDt m) (mult (ind (D.H m)) (mult (D.symD m) f)) +
        mult D.symE f := by
  obtain ⟨S, hA, hD, hE⟩ := D.exists_finset hn hN
  rw [mult_eq_sum hA, mult_eq_sum hE]
  simp only [mult_eq_sum (hD _), mult_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul, ← add_smul]
  congr 1
  have h : (ind D.A y : ℂ) =
      ∑ m ∈ Finset.Icc 1 D.L, (D.symDt m y : ℂ) * (ind (D.H m) y : ℂ) * (D.symD m y : ℂ) +
        (D.symE y : ℂ) := by
    rw [symE]
    push_cast
    ring
  rw [h, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring

/-- **Lemma 4.2** (`lem:shells`), the decomposition: `T_A = ∑_{m=1}^L D̃_m T_{H_m} D_m + ℛ` on
`L^p(𝕋^n)`. `T p` is the same operator as in `Theorem_1_2`. For `f ∈ L^p` the function `D_m f` is
a trigonometric polynomial (the symbol `D_m` has finite support), so `T_{H_m}` acts on a
polynomial, even though `H_m` is in general infinite. -/
theorem T_A_eq (hn : 1 ≤ n) (hN : 1 ≤ N) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℂ p (haarN n)) :
    T p (D.finite_A hn hN).toFinset f =
      ∑ m ∈ Finset.Icc 1 D.L, ContinuousMap.toLp p (haarN n) ℂ
        (mult (D.symDt m) (mult (ind (D.H m)) (mult (D.symD m) f))) + D.remainder p f := by
  classical
  obtain ⟨S, hA, hD, hE⟩ := D.exists_finset hn hN
  have hT : T p (D.finite_A hn hN).toFinset f =
      ContinuousMap.toLp p (haarN n) ℂ (mult (ind D.A) f) := by
    have hA' : ∀ y ∉ (D.finite_A hn hN).toFinset, ind D.A y = 0 := fun y hy =>
      ind_of_notMem fun h => hy ((D.finite_A hn hN).mem_toFinset.mpr h)
    rw [T, multiplier_apply, mult_eq_sum hA', map_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [ind_of_mem ((D.finite_A hn hN).mem_toFinset.mp hy), Complex.ofReal_one, one_mul, map_smul,
      coeff_apply]
  rw [hT, D.mult_ind_A_eq hn hN, map_add, map_sum, remainder, multLp_apply p hE]

/-- **Lemma 4.2** (`lem:shells`), the remainder: `‖ℛ‖_{L^p → L^p} ≤ 1` for all `1 ≤ p ≤ ∞`. -/
theorem norm_remainder_le (hn : 1 ≤ n) (hN : 1 ≤ N) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖D.remainder p‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := D.symE_finite_and_sum_le_one hn hN
  exact (norm_multLp_le p h1).trans h2

end Construction

end Scales

end CharacterBasis
