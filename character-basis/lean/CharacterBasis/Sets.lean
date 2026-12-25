import CharacterBasis.Scales
import CharacterBasis.ClassicalTheorems

/-!
# Theorem 1.2, from the classical theorems

Section 6 of the paper, first proof. The unconditional theorem is `theorem_1_2` in
`CharacterBasis.Main`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

section ProofOfTheoremSets

/-- The constant from the proof of Theorem 1.2: `C_p = 1 + 12 ρ_p b_{p'} b_p³`. -/
def cSets (p p' : ℝ≥0∞) (ρ c A c' A' : ℝ) : ℝ :=
  1 + 12 * ρ * bBG p' c' A' * bBG p c A ^ 3

private lemma sum_shift_down_eq {M : Type*} [AddCommMonoid M] (a : ℕ → M) (L : ℕ) (h0 : a 0 = 0) :
    ∑ m ∈ Finset.Icc 1 L, a (m - 1) = ∑ m ∈ Finset.Icc 1 L, if m + 1 ≤ L then a m else 0 := by
  have h1 : Finset.Icc 1 L = Finset.Ico (0 + 1) (L + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [← Finset.sum_filter]
  conv_lhs => rw [h1, ← Finset.sum_Ico_add' (fun m => a (m - 1)) 0 L 1]
  simp only [Nat.add_sub_cancel]
  symm
  refine Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hm hm'
    rw [show m = 0 by omega, h0]

private lemma sum_shift_up_eq {M : Type*} [AddCommMonoid M] (a : ℕ → M) (L : ℕ)
    (h0 : a (L + 1) = 0) :
    ∑ m ∈ Finset.Icc 1 L, a (m + 1) = ∑ m ∈ Finset.Icc 1 L, if 2 ≤ m then a m else 0 := by
  have h1 : Finset.Icc 1 L = Finset.Ico 1 (L + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [← Finset.sum_filter]
  conv_lhs => rw [h1, Finset.sum_Ico_add' a 1 (L + 1) 1]
  symm
  refine Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hm hm'
    rw [show m = L + 1 by omega, h0]

private lemma sum_down_le (c : ℕ → ℝ) (hc : ∀ m, 0 ≤ c m) (L : ℕ) :
    ∑ m ∈ Finset.Icc 1 L, (if m + 1 ≤ L then c (m + 1) else 0) ≤ ∑ m ∈ Finset.Icc 1 L, c m := by
  rw [← Finset.sum_filter]
  have h : (Finset.Icc 1 L).filter (fun m => m + 1 ≤ L) = Finset.Ico 1 L := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, Finset.sum_Ico_add' c 1 L 1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => hc m
  simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
  omega

private lemma sum_up_le (c : ℕ → ℝ) (hc : ∀ m, 0 ≤ c m) (L : ℕ) :
    ∑ m ∈ Finset.Icc 1 L, (if 2 ≤ m then c (m - 1) else 0) ≤ ∑ m ∈ Finset.Icc 1 L, c m := by
  rw [← Finset.sum_filter]
  have h : (Finset.Icc 1 L).filter (fun m => 2 ≤ m) = Finset.Ico (1 + 1) (L + 1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, ← Finset.sum_Ico_add' (fun m => c (m - 1)) 1 L 1]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => hc m
  simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
  omega

private lemma mult_zero_fun {n : ℕ} (σ : (Fin n → ℤ) → ℝ) {p : ℝ≥0∞} :
    mult σ (0 : Lp ℂ p (haarN n)) = 0 := by
  rw [mult_congr_ae σ (Lp.coeFn_zero ℂ p (haarN n)), mult]
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero]
  exact zero_smul ℂ (charN y)

private lemma mult_zero_symbol {n : ℕ} (f : (Fin n → UnitAddCircle) → ℂ) :
    mult (fun _ => 0) f = 0 := by
  rw [mult_eq_sum (S := ∅) fun _ _ => rfl, Finset.sum_empty]

namespace Construction

variable {n N : ℕ} (D : Construction n N)

private lemma symD_zero : D.symD 0 = fun _ => 0 := by
  funext x
  rw [symD, ite_eq_right (by omega)]

private lemma symD_succ_L : D.symD (D.L + 1) = fun _ => 0 := by
  funext x
  rw [symD, ite_eq_right (by omega)]

/-- **A step of the proof of Thm. 1.2**: `‖∑_m D̃_m g_m‖_p ≤ 3 b_{p'} ‖(∑_m |g_m|²)^{1/2}‖_p`, from
the second inequality of Lemma 4.1 applied to the three parts
`D̃_m = D_{m-1} + D_m + D_{m+1}`. -/
theorem norm_sum_Dt_le {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p p'] (hp1 : 1 < p)
    (hp : p < ∞) {c' A' : ℝ} (hB : BurkholderBound.{0} p' c') (hK : KhintchineBound.{0} p' A')
    (hn : 1 ≤ n) (hN : 1 ≤ N) (g : ℕ → Lp ℂ p (haarN n)) :
    eLpNorm (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symDt m) (g m) θ) p (haarN n) ≤
      ENNReal.ofReal (3 * bBG p' c' A') *
        eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) p (haarN n) := by
  obtain ⟨B, -, hBD, -⟩ := Construction.exists_finset D hn hN
  -- shifted families, padded with zeros
  let g₁ : ℕ → Lp ℂ p (haarN n) := fun m => if m + 1 ≤ D.L then g (m + 1) else 0
  let g₃ : ℕ → Lp ℂ p (haarN n) := fun m => if 2 ≤ m then g (m - 1) else 0
  have hsplit : ∀ m, mult (D.symDt m) (g m) = mult (D.symD (m - 1)) (g m) +
      mult (D.symD m) (g m) + mult (D.symD (m + 1)) (g m) := by
    intro m
    have hDt : ∀ y ∉ B, D.symDt m y = 0 := fun y hy => by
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
  have h1 : ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD (m - 1)) (g m) =
      ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g₁ m) := by
    have h := sum_shift_down_eq (fun m => mult (D.symD m) (g (m + 1))) D.L
      (by simp only [symD_zero]; exact mult_zero_symbol _)
    refine Eq.trans (Finset.sum_congr rfl fun m hm => ?_) (h.trans
      (Finset.sum_congr rfl fun m _ => ?_))
    · rw [Finset.mem_Icc] at hm
      rw [Nat.sub_add_cancel hm.1]
    · by_cases hm : m + 1 ≤ D.L
      · simp only [g₁, hm, ite_true]
      · simp only [g₁, hm, ite_false]
        exact (mult_zero_fun _).symm
  have h3 : ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD (m + 1)) (g m) =
      ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g₃ m) := by
    have h := sum_shift_up_eq (fun m => mult (D.symD m) (g (m - 1))) D.L
      (by simp only [symD_succ_L]; exact mult_zero_symbol _)
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (h.trans
      (Finset.sum_congr rfl fun m _ => ?_))
    · rw [Nat.add_sub_cancel]
    · by_cases hm : 2 ≤ m
      · simp only [g₃, hm, ite_true]
      · simp only [g₃, hm, ite_false]
        exact (mult_zero_fun _).symm
  have hsum : (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symDt m) (g m) θ) =
      ((fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g₁ m) θ) +
        fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) θ) +
        fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g₃ m) θ := by
    have e : ∑ m ∈ Finset.Icc 1 D.L, mult (D.symDt m) (g m) =
        ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g₁ m) +
          ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g m) +
          ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g₃ m) := by
      rw [← h1, ← h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => hsplit m
    funext θ
    have e2 := congrArg (fun F : C(Fin n → UnitAddCircle, ℂ) => F θ) e
    simpa only [FunLike.coe_add, FunLike.coe_sum, Pi.add_apply, Finset.sum_apply] using e2
  -- the square function of the shifted family is not larger
  have hle : ∀ g' : ℕ → Lp ℂ p (haarN n),
      (∀ᵐ θ ∂haarN n, ∑ m ∈ Finset.Icc 1 D.L, ‖g' m θ‖ ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2) →
      eLpNorm (fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symD m) (g' m) θ) p (haarN n) ≤
        ENNReal.ofReal (bBG p' c' A') *
          eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) p (haarN n) := by
    intro g' hg'
    refine (D.norm_sum_D_le hp1 hp hB hK hn hN g').trans (mul_le_mul' le_rfl ?_)
    refine eLpNorm_mono_ae_real (memLp_sqrt_sum_sq _ g').aestronglyMeasurable ?_
    filter_upwards [hg'] with θ hθ
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hθ
  have hz : ∀ᵐ θ ∂haarN n, (0 : Lp ℂ p (haarN n)) θ = 0 := Lp.coeFn_zero ℂ p (haarN n)
  have b1 := hle g₁ (by
    filter_upwards [hz] with θ hθ
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
      (sum_down_le (fun m => ‖g m θ‖ ^ 2) (fun _ => sq_nonneg _) D.L)
    by_cases hm : m + 1 ≤ D.L
    · simp only [g₁, hm, ite_true]
    · simp only [g₁, hm, ite_false, hθ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow])
  have b2 := hle g (.of_forall fun θ => le_rfl)
  have b3 := hle g₃ (by
    filter_upwards [hz] with θ hθ
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
      (sum_up_le (fun m => ‖g m θ‖ ^ 2) (fun _ => sq_nonneg _) D.L)
    by_cases hm : 2 ≤ m
    · simp only [g₃, hm, ite_true]
    · simp only [g₃, hm, ite_false, hθ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow])
  rw [hsum]
  refine (eLpNorm_add_le hp1.le).trans ((add_le_add (eLpNorm_add_le hp1.le) le_rfl).trans ?_)
  refine (add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

/-- **Theorem 1.2, quantitative version for a fixed `p`**. For EVERY construction
`D` from Section 3 and `1 < p < ∞`, `1/p + 1/p' = 1`:
`‖A‖_p ≤ 1 + 12 ρ b_{p'} b_p³`, under the hypotheses `RieszBound p ρ` and `BurkholderBound`
and `KhintchineBound` for `p` and for `p'`. The constant does not depend on `n, N, D`. -/
theorem norm_T_A_le {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p p'] (hp1 : 1 < p)
    (hp : p < ∞) {ρ c A c' A' : ℝ} (hR : RieszBound p ρ) (hB : BurkholderBound.{0} p c)
    (hK : KhintchineBound.{0} p A) (hB' : BurkholderBound.{0} p' c')
    (hK' : KhintchineBound.{0} p' A') (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ‖T p (D.finite_A hn hN).toFinset‖ ≤ cSets p p' ρ c A c' A' := by
  have hρ : 0 ≤ ρ := RieszBound.nonneg hp.ne hR
  have hb : 1 ≤ bBG p c A := le_max_left _ _
  have hb' : 1 ≤ bBG p' c' A' := le_max_left _ _
  have hC : 0 ≤ cSets p p' ρ c A c' A' := by
    unfold cSets
    positivity
  obtain ⟨B, -, hBD, -⟩ := Construction.exists_finset D hn hN
  refine (norm_T_le_iff p hp.ne _ hC).mpr fun f _ => ?_
  -- `D_m f` and `T_{H_m} D_m f`
  let u : ℕ → C(Fin n → UnitAddCircle, ℂ) := fun m => mult (D.symD m) f
  let G : ℕ → C(Fin n → UnitAddCircle, ℂ) := fun m => mult (ind (D.H m)) (u m)
  let g : ℕ → Lp ℂ p (haarN n) := fun m => ContinuousMap.toLp p (haarN n) ℂ (G m)
  have hgG : ∀ m, g m =ᵐ[haarN n] G m := fun m => ContinuousMap.coeFn_toLp (haarN n) (G m)
  have hu : ∀ m, IsTrigPoly (u m) := fun m => ⟨B, _, mult_eq_sum (hBD m) f⟩
  let S : C(Fin n → UnitAddCircle, ℂ) := ∑ m ∈ Finset.Icc 1 D.L, mult (D.symDt m) (G m)
  have hT : T p (D.finite_A hn hN).toFinset f =
      ContinuousMap.toLp p (haarN n) ℂ S + D.remainder p f := by
    rw [D.T_A_eq hn hN p f, map_sum]
  have hS : ‖ContinuousMap.toLp p (haarN n) ℂ S‖ ≤
      12 * ρ * bBG p' c' A' * bBG p c A ^ 3 * ‖f‖ := by
    have e1 : (S : (Fin n → UnitAddCircle) → ℂ) =
        fun θ => ∑ m ∈ Finset.Icc 1 D.L, mult (D.symDt m) (g m) θ := by
      funext θ
      simp only [S, FunLike.coe_sum, Finset.sum_apply, mult_congr_ae _ (hgG _)]
    have e2 : eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) p (haarN n) =
        eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (ind (D.H m)) (u m) θ‖ ^ 2)) p
          (haarN n) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [(Finset.eventually_all (Finset.Icc 1 D.L)).mpr fun m _ => hgG m] with θ hθ
      exact congrArg _ (Finset.sum_congr rfl fun m hm => by rw [hθ m hm])
    have s1 := D.norm_sum_Dt_le hp1 hp hB' hK' hn hN g
    have s2 := proposition_5_1 p hp1 hp ρ c A hR hB hK n N hn hN D u fun m _ => hu m
    have s3 := D.square_function_D_le hp1 hp hB hK hn hN f
    rw [e2] at s1
    have s4 := s1.trans (mul_le_mul' le_rfl (s2.trans (mul_le_mul' le_rfl s3)))
    rw [← e1, ← eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n) S),
      ← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm f] at s4
    have hv : 0 ≤ vMain p ρ c A := by
      unfold vMain
      positivity
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hb), ← ENNReal.ofReal_mul hv,
      ← ENNReal.ofReal_mul (by positivity)] at s4
    have hr : 0 ≤ 3 * bBG p' c' A' * (vMain p ρ c A * (bBG p c A * ‖f‖)) := by positivity
    refine ((ENNReal.ofReal_le_ofReal_iff hr).mp s4).trans (le_of_eq ?_)
    rw [vMain]
    ring
  rw [hT]
  calc ‖ContinuousMap.toLp p (haarN n) ℂ S + D.remainder p f‖
      ≤ ‖ContinuousMap.toLp p (haarN n) ℂ S‖ + ‖D.remainder p f‖ := norm_add_le _ _
    _ ≤ 12 * ρ * bBG p' c' A' * bBG p c A ^ 3 * ‖f‖ + 1 * ‖f‖ :=
        add_le_add hS ((D.remainder p).le_of_opNorm_le (D.norm_remainder_le hn hN p) f)
    _ = cSets p p' ρ c A c' A' * ‖f‖ := by
        rw [cSets]
        ring

/-- Sanity check: for `p = 2` the quantitative version without any hypotheses, with the constant
`cSets 2 2 1 1 1 1 1 = 13`. (The optimal constant for `p = 2` is `1`.) -/
theorem norm_T_A_two (hn : 1 ≤ n) (hN : 1 ≤ N) : ‖T 2 (D.finite_A hn hN).toFinset‖ ≤ 13 := by
  have h := D.norm_T_A_le (p := 2) (p' := 2) ENNReal.one_lt_two ENNReal.ofNat_lt_top rieszBound_two
    burkholderBound_two khintchineBound_two burkholderBound_two khintchineBound_two hn hN
  have hc : cSets 2 2 1 1 1 1 1 = 13 := by
    simp only [cSets, bBG, max_self, mul_one, Real.one_rpow, one_pow, zero_le_one, max_eq_left]
    norm_num
  rwa [hc] at h

end Construction

/-- The exponent conjugate to `p ∈ (1, ∞)` also lies in `(1, ∞)`. -/
private lemma exists_conj {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) :
    ∃ p' : ℝ≥0∞, ENNReal.HolderConjugate p p' ∧ 1 < p' ∧ p' < ∞ := by
  have hPt : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.ne).mpr hp1
  have hinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp1.le
  have hc : ENNReal.HolderConjugate p (1 - p⁻¹)⁻¹ := by
    rw [ENNReal.holderConjugate_iff, inv_inv]
    exact add_tsub_cancel_of_le hinv
  have hr := ENNReal.HolderConjugate.toReal (p := p) (q := (1 - p⁻¹)⁻¹) hPt
  have hPt' := hr.symm.lt
  have htop : (1 - p⁻¹)⁻¹ ≠ ∞ := fun h => by
    rw [h, ENNReal.toReal_top] at hPt'
    linarith
  refine ⟨_, hc, ?_, htop.lt_top⟩
  rw [← ENNReal.toReal_one] at hPt'
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mp hPt'

/-- **Theorem 1.2** (`thm:sets`), deduced from `RieszTheorem`, `BurkholderTheorem`
and `KhintchineTheorem`. `C_p = 1 + 12 ρ_p b_{p'} b_p³` is chosen before `n, N`; the set `A` comes
from the construction of Section 3, which does not depend on `p`. -/
theorem theorem_1_2_of_classical_of_khintchine (hR : RieszTheorem) (hB : BurkholderTheorem)
    (hK : KhintchineTheorem) : Theorem_1_2 := by
  -- the constant `C_p` for each `p` separately
  have hC : ∀ p : ℝ≥0∞, ∃ C : ℝ, ∀ [Fact (1 ≤ p)], 1 < p → p < ∞ → ∀ (n N : ℕ) (hn : 1 ≤ n)
      (hN : 1 ≤ N) (D : Construction n N), ‖T p (D.finite_A hn hN).toFinset‖ ≤ C := by
    intro p
    by_cases h : 1 < p ∧ p < ∞
    · obtain ⟨hp1, hp⟩ := h
      have hfact : Fact (1 ≤ p) := ⟨hp1.le⟩
      obtain ⟨p', hpp, hp1', hp'⟩ := exists_conj hp1 hp
      obtain ⟨ρ, hρ⟩ := hR p hp1 hp
      obtain ⟨c, hc⟩ := hB p hp1 hp
      obtain ⟨A, hA⟩ := hK p hp1 hp
      obtain ⟨c', hc'⟩ := hB p' hp1' hp'
      obtain ⟨A', hA'⟩ := hK p' hp1' hp'
      exact ⟨cSets p p' ρ c A c' A', fun _ _ n N hn hN D =>
        D.norm_T_A_le hp1 hp hρ hc hA hc' hA' hn hN⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose C hC using hC
  refine ⟨C, fun n N hn hN => ?_⟩
  obtain ⟨D⟩ := Construction.exists_construction hn N
  refine ⟨(D.finite_A hn hN).toFinset, fun y hy => ?_, fun p _ hp1 hp => hC p hp1 hp n N hn hN D⟩
  exact (D.finite_A hn hN).mem_toFinset.mpr (D.mem_A_of_abs_le hn hN hy)

/-- **Theorem 1.2** (`thm:sets`), deduced from `RieszTheorem` and `BurkholderTheorem`. The version
without hypotheses is `theorem_1_2`. -/
theorem theorem_1_2_of_classical (hR : RieszTheorem) (hB : BurkholderTheorem) : Theorem_1_2 :=
  theorem_1_2_of_classical_of_khintchine hR hB khintchineTheorem

end ProofOfTheoremSets

end CharacterBasis
