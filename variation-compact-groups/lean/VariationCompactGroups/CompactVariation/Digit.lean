import VariationCompactGroups.CompactVariation.Interface
import VariationCompactGroups.GroupBasis.Cyclic
import VariationCompactGroups.TorusMaximal.Main
import VariationCompactGroups.TorusVariation.Scales

/-!
# Variation of a single digit (Part I, Lemma 1.1)

Reference: `variation-compact-groups.tex`, Part I, §1, Lemma 1.1: for `2 < r`, `r' < q` we have
`‖V^r_{M}(D_M a)‖_q ≤ C ‖a‖_q` on `ℤ/m`, with a constant depending only on `q, r`. Here `‖·‖_q` is
taken with counting measure (the inequality is homogeneous), written as a sum of `q`-th powers in
`[0, ∞]`.

CONDITIONAL on `TorusVariation.VariationalCarleson` (the fact (Z1) of the paper).

ROUTE. `Q = V_m ∗ a` on the circle (`V_m = 2F_{2m} - F_m` from `GroupBasis.Cyclic`),
`‖Q‖_q ≤ 5 ‖a‖_q`. The initial sums of `Q` have variation bounded by `‖Q‖_q`
(`TorusMaximal.SeqFun.CircBound.sum`). The frequencies `[-m, -1]` have coefficient `1` in `V_m`,
so `D_M a(u)` is a piece of an initial sum of `Q` at the point `u/m` (after modulation by `m`,
invisible on the grid), and the latter is a convolution with `V_m`.
-/

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CompactVariation

local notation "μ₁" => (AddCircle.haarAddCircle : Measure UnitAddCircle)
local notation "𝐞" => (AddCircle.fourier (T := (1 : ℝ)))

/-! ## Auxiliary facts -/

/-- Multiplication of a sequence by a constant. -/
private theorem rVar_const_mul_le {I : Type*} [Preorder I] {r : ℝ} (hr : 0 < r) (c : ℂ) (z : I → ℂ) :
    TorusVariation.rVar r (fun i => c * z i) ≤ ‖c‖ₑ * TorusVariation.rVar r z := by
  refine iSup_le fun J => iSup_le fun t => iSup_le fun ht => ?_
  have e : (∑ j : Fin J, ‖c * z (t j.succ) - c * z (t j.castSucc)‖ₑ ^ r) ^ (1 / r) =
      ‖c‖ₑ * (∑ j : Fin J, ‖z (t j.succ) - z (t j.castSucc)‖ₑ ^ r) ^ (1 / r) := by
    simp only [← mul_sub, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr.ne', ENNReal.rpow_one]
  rw [e]
  exact mul_le_mul' le_rfl (le_iSup_of_le J (le_iSup_of_le t (le_iSup_of_le ht le_rfl)))

/-- Subtracting a constant does not change the variation. -/
private theorem rVar_sub_const {I : Type*} [Preorder I] (r : ℝ) (c : ℂ) (z : I → ℂ) :
    TorusVariation.rVar r (fun i => z i - c) = TorusVariation.rVar r z := by
  simp only [TorusVariation.rVar, sub_sub_sub_cancel_right]

/-- Jensen with a weight `w` of mass `≤ C`. -/
private theorem jensen_waga {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ} (hq : 1 ≤ q)
    {w H : α → ℝ≥0∞} (hw : Measurable w) (hH : Measurable H) {C : ℝ≥0∞}
    (h : ∫⁻ x, w x ∂μ ≤ C) :
    (∫⁻ x, w x * H x ∂μ) ^ q ≤ C ^ (q - 1) * ∫⁻ x, w x * H x ^ q ∂μ := by
  have hq0 : 0 < q := by linarith
  have hi : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have a2 : ∫⁻ x, w x * H x ∂μ ≤
      (∫⁻ x, w x ∂μ) ^ (1 - q⁻¹) * (∫⁻ x, w x * H x ^ q ∂μ) ^ q⁻¹ := by
    refine le_trans (le_of_eq ?_) (ENNReal.lintegral_mul_norm_pow_le hw.aemeasurable
      (hw.mul (hH.pow_const q)).aemeasurable (sub_nonneg.2 hi) (inv_nonneg.2 hq0.le) (by ring))
    refine lintegral_congr fun y => ?_
    change w y * H y = w y ^ (1 - q⁻¹) * (w y * H y ^ q) ^ q⁻¹
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq0.le), ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hi) (inv_nonneg.2 hq0.le),
      ENNReal.rpow_rpow_inv hq0.ne']
    simp
  calc (∫⁻ x, w x * H x ∂μ) ^ q
      ≤ (C ^ (1 - q⁻¹) * (∫⁻ x, w x * H x ^ q ∂μ) ^ q⁻¹) ^ q := by
        refine ENNReal.rpow_le_rpow (a2.trans ?_) hq0.le
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.rpow_inv_rpow hq0.ne',
          ← ENNReal.rpow_mul]
        congr 2
        field_simp

section Cyfra

variable {m : ℕ} [NeZero m]

/-- The Fourier coefficient `â(s)` on `ℤ/m` with respect to the normalized measure. -/
def wspZ (a : ZMod m → ℂ) (s : ZMod m) : ℂ := ∫ x, a x * GroupBasis.charZ m (-s) x ∂GroupBasis.unif m

/-- `D_M a(u) = ∑_{0 ≤ s < M} â(s) e(su/m)`. -/
theorem opD_eq_sum (M : ℕ) (a : ZMod m → ℂ) (u : ZMod m) :
    opD M a u = ∑ s : ZMod m with s.val < M, wspZ a s * GroupBasis.charZ m s u := by
  unfold opD kerD wspZ
  simp_rw [GroupBasis.Cykl.integral_unif]
  have e : ∑ t, ((m : ℂ)⁻¹ * ∑ s : ZMod m with s.val < M, GroupBasis.charZ m s t) * a (u - t) =
      ∑ x, ((m : ℂ)⁻¹ * ∑ s : ZMod m with s.val < M, GroupBasis.charZ m s (u - x)) * a x :=
    Fintype.sum_equiv (Equiv.subLeft u) _ _ fun t => by simp
  rw [e]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
  have h : GroupBasis.charZ m s (u - x) = GroupBasis.charZ m (-s) x * GroupBasis.charZ m s u := by
    unfold GroupBasis.charZ
    rw [show s * (u - x) = (-s) * x + s * u by ring, AddChar.map_add_eq_mul]
    push_cast
    rfl
  rw [h]
  ring

end Cyfra

/-! ## Lemma 1.1 -/

/-- **Lemma 1.1** (Part I, §1): variation of the partial sums of a single digit. CONDITIONAL on
`TorusVariation.VariationalCarleson`. -/
theorem cyfra (hVC : TorusVariation.VariationalCarleson) {q r : ℝ} (hr : 2 < r) (hq : r / (r - 1) < q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (m : ℕ) [NeZero m] (a : ZMod m → ℂ),
      ∑ u, (TorusVariation.rVar r fun M : ℕ => opD M a u) ^ q ≤ C * ∑ u, ‖a u‖ₑ ^ q := by
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hr' : 1 < r / (r - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hq1 : 1 < q := hr'.trans hq
  have hq0 : 0 < q := by linarith
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ≥0∞, p = ENNReal.ofReal q := ⟨_, rfl⟩
  have hp1 : 1 < p := hpdef ▸ ENNReal.one_lt_ofReal.2 hq1
  have hp : p < ∞ := hpdef ▸ ENNReal.ofReal_lt_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpq : p.toReal = q := by rw [hpdef, ENNReal.toReal_ofReal hq0.le]
  obtain ⟨C₀, hC₀⟩ := hVC p r hr (hpdef ▸ (ENNReal.ofReal_lt_ofReal_iff hq0).2 hq) hp
  have hF := TorusMaximal.circBound_of_eLpNorm (TorusVariation.varNorm r hr1).toSeqFun hp1 hp (C := C₀) hC₀
  rw [hpq] at hF
  refine ⟨5 ^ q * ENNReal.ofReal C₀ ^ q * 5 ^ q, by finiteness, fun m _ a => ?_⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hι : Measurable (GroupBasis.Cykl.ι m) := GroupBasis.Cykl.measurable_ι
  obtain ⟨v, hv, hv1⟩ := GroupBasis.Cykl.V_coeff hm
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = Finset.Ioo (-(2 * m : ℤ)) (2 * m) := ⟨_, rfl⟩
  rw [← hT] at hv
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, c = fun k => v k * wspZ a (k : ZMod m) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℤ → UnitAddCircle → ℂ,
      I = fun j t => ∑ k ∈ T with k ≤ j, c k * 𝐞 k t := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : UnitAddCircle → ℝ≥0∞,
      H = fun t => TorusVariation.rVar r fun j : ℤ => I j t := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : UnitAddCircle → ℂ, Q = fun t => ∑ k ∈ T, c k * 𝐞 k t := ⟨_, rfl⟩
  have hsum : ∫⁻ t, H t ^ q ∂μ₁ ≤ ENNReal.ofReal C₀ ^ q * ∫⁻ t, ‖Q t‖ₑ ^ q ∂μ₁ := by
    subst hH hI hQ
    exact TorusMaximal.SeqFun.CircBound.sum hF hq0.le T id c
  have hIc : ∀ j, Continuous (I j) := fun j => by
    subst hI
    fun_prop
  have hHm : Measurable H := by
    subst hH
    exact TorusVariation.measurable_rVar r fun j => (hIc j).measurable
  -- zero averages of the frequencies not divisible by `m`
  have mR : ∀ (s : UnitAddCircle) (k : ℤ), ¬ (m : ℤ) ∣ k → ∫ t, 𝐞 k (t - s) ∂μ₁ = 0 := by
    intro s k hk
    have hk0 : k ≠ 0 := fun h => hk (h ▸ dvd_zero _)
    simp_rw [GroupBasis.Cykl.fourier_sub_arg]
    rw [integral_mul_const, GroupBasis.Cykl.integral_fourier, ite_eq_right hk0, zero_mul]
  have mL : ∀ (s : UnitAddCircle) (k : ℤ), ¬ (m : ℤ) ∣ k → ∫ t, 𝐞 k (s - t) ∂μ₁ = 0 := by
    intro s k hk
    have hk0 : k ≠ 0 := fun h => hk (h ▸ dvd_zero _)
    simp_rw [GroupBasis.Cykl.fourier_sub_arg]
    rw [integral_const_mul, GroupBasis.Cykl.integral_fourier, ite_eq_right (by omega), mul_zero]
  have gL : ∀ (s : UnitAddCircle) (k : ℤ), ¬ (m : ℤ) ∣ k →
      ∫ x, 𝐞 k (s - GroupBasis.Cykl.ι m x) ∂GroupBasis.unif m = 0 := by
    intro s k hk
    simp_rw [GroupBasis.Cykl.fourier_sub_arg, GroupBasis.Cykl.fourier_ι]
    rw [integral_const_mul, GroupBasis.Cykl.integral_charZ, ite_eq_right, mul_zero]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hk
  have gR : ∀ (s : UnitAddCircle) (k : ℤ), ¬ (m : ℤ) ∣ k →
      ∫ x, 𝐞 k (GroupBasis.Cykl.ι m x - s) ∂GroupBasis.unif m = 0 := by
    intro s k hk
    simp_rw [GroupBasis.Cykl.fourier_sub_arg, GroupBasis.Cykl.fourier_ι]
    rw [integral_mul_const, GroupBasis.Cykl.integral_charZ, ite_eq_right, zero_mul]
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd]
  -- step 1: `‖Q‖_q ≤ 5 ‖a‖_q`
  have eQ : ∀ t, ∫ x, GroupBasis.Cykl.V m (t - GroupBasis.Cykl.ι m x) * a x ∂GroupBasis.unif m = Q t := by
    intro t
    have e2 : ∀ x, GroupBasis.Cykl.V m (t - GroupBasis.Cykl.ι m x) * a x =
        ∑ k ∈ T, (v k * 𝐞 k t) * (a x * GroupBasis.charZ m (-(k : ZMod m)) x) := by
      intro x
      rw [hv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [GroupBasis.Cykl.fourier_sub_arg, GroupBasis.Cykl.fourier_ι, Int.cast_neg]
      ring
    simp_rw [e2]
    rw [integral_finsetSum _ fun _ _ => .of_finite, hQ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, hc]
    simp only [wspZ]
    ring
  have hA : ∫⁻ t, ‖Q t‖ₑ ^ q ∂μ₁ ≤ 5 ^ q * ∫⁻ x, ‖a x‖ₑ ^ q ∂GroupBasis.unif m := by
    have s1 := GroupBasis.Cykl.schur (μ := μ₁) (ν := GroupBasis.unif m)
      (K := fun t x => GroupBasis.Cykl.V m (t - GroupBasis.Cykl.ι m x)) (f := a) (C := 5) (p := p)
      ((GroupBasis.Cykl.V_cont m).measurable.comp (measurable_fst.sub (hι.comp measurable_snd)))
      Measurable.of_discrete
      (fun t => GroupBasis.Cykl.lint_V (measurable_const.sub hι) hm (gL t))
      (fun x => GroupBasis.Cykl.lint_V (measurable_id.sub_const _) hm (mR (GroupBasis.Cykl.ι m x))) hp1.le hp.ne
    rw [funext eQ] at s1
    have hQc : Continuous Q := by
      subst hQ
      fun_prop
    rw [TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne hQc.aestronglyMeasurable,
      TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne Measurable.of_discrete.aestronglyMeasurable, hpq] at s1
    have h := ENNReal.rpow_le_rpow s1 hq0.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, TorusMaximal.nrm_rpow hq0, TorusMaximal.nrm_rpow hq0] at h
  -- step 2: `D_M a` as a piece of an initial sum
  obtain ⟨G, hG⟩ : ∃ G : ℕ → UnitAddCircle → ℂ, G = fun M t =>
      ∑ k ∈ T with -(m : ℤ) ≤ k ∧ k < -(m : ℤ) + (min M m : ℕ), c k * 𝐞 k t := ⟨_, rfl⟩
  have hGc : ∀ M, Continuous (G M) := fun M => by
    subst hG
    fun_prop
  have hG1 : ∀ M t, G M t = I (-(m : ℤ) + (min M m : ℕ) - 1) t - I (-(m : ℤ) - 1) t := by
    intro M t
    simp only [hG, hI, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> first | omega | simp
  have hv1' : ∀ k : ℤ, -(m : ℤ) ≤ k → k < 0 → v k = 1 := by
    intro k h1 h2
    have := hv1 k.natAbs (by omega)
    rwa [show -(k.natAbs : ℤ) = k by omega] at this
  have hval : ∀ k : ℤ, -(m : ℤ) ≤ k → k < 0 → ((k : ZMod m).val : ℤ) = k + m := by
    intro k h1 h2
    rw [ZMod.val_intCast, ← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have hG2 : ∀ (M : ℕ) (u : ZMod m), opD M a u = G M (GroupBasis.Cykl.ι m u) := by
    intro M u
    rw [opD_eq_sum, hG]
    symm
    refine Finset.sum_bij' (fun k _ => (k : ZMod m)) (fun s _ => (s.val : ℤ) - m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      have := hval k hk.2.1 (by omega)
      exact ⟨Finset.mem_univ _, by omega⟩
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      have := s.val_lt
      rw [hT, Finset.mem_Ioo]
      omega
    · intro k hk
      rw [Finset.mem_filter] at hk
      have := hval k hk.2.1 (by omega)
      change (((k : ZMod m).val : ℤ)) - m = k
      omega
    · intro s _
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero,
        ZMod.natCast_zmod_val]
    · intro k hk
      rw [Finset.mem_filter] at hk
      rw [hc]
      simp only [hv1' k hk.2.1 (by omega), one_mul, GroupBasis.Cykl.fourier_ι]
  have hint : ∀ k : ℤ, Integrable (fun t => 𝐞 k t) μ₁ := fun k =>
    Continuous.integrable_of_hasCompactSupport (map_continuous (𝐞 k)) (.of_compactSpace _)
  have hVc : ∀ s : UnitAddCircle, Continuous fun t => GroupBasis.Cykl.V m (s - t) := fun s =>
    (GroupBasis.Cykl.V_cont m).comp (continuous_const.sub continuous_id)
  have hG3 : ∀ (M : ℕ) (s : UnitAddCircle), G M s = ∫ t, GroupBasis.Cykl.V m (s - t) * G M t ∂μ₁ := by
    intro M s
    have one : ∀ k ∈ T, ∫ t, GroupBasis.Cykl.V m (s - t) * 𝐞 k t ∂μ₁ = v k * 𝐞 k s := by
      intro k hk
      have e : ∀ t, GroupBasis.Cykl.V m (s - t) * 𝐞 k t = ∑ l ∈ T, (v l * 𝐞 l s) * 𝐞 (k - l) t := by
        intro t
        rw [hv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [GroupBasis.Cykl.fourier_sub_arg, sub_eq_add_neg k l, AddCircle.fourier_add]
        ring
      simp_rw [e]
      rw [integral_finsetSum _ fun l _ => (hint _).const_mul _]
      simp_rw [integral_const_mul, GroupBasis.Cykl.integral_fourier, sub_eq_zero]
      simp [hk]
    have e : ∀ t, GroupBasis.Cykl.V m (s - t) * G M t =
        ∑ k ∈ T with -(m : ℤ) ≤ k ∧ k < -(m : ℤ) + (min M m : ℕ),
          c k * (GroupBasis.Cykl.V m (s - t) * 𝐞 k t) := by
      intro t
      rw [hG]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun k _ => (show Integrable
      (fun t => GroupBasis.Cykl.V m (s - t) * 𝐞 k t) μ₁ from
        Continuous.integrable_of_hasCompactSupport ((hVc s).mul (map_continuous (𝐞 k)))
          (.of_compactSpace _)).const_mul _, hG]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_filter] at hk
    rw [integral_const_mul, one k hk.1, hv1' k hk.2.1 (by omega), one_mul]
  -- step 3: the variation of `D_M a(u)` through the convolution
  have hR : ∀ u : ZMod m, (TorusVariation.rVar r fun M : ℕ => opD M a u) ≤
      ∫⁻ t, ‖GroupBasis.Cykl.V m (GroupBasis.Cykl.ι m u - t)‖ₑ * H t ∂μ₁ := by
    intro u
    have e : (fun M : ℕ => opD M a u) =
        fun M : ℕ => ∫ t, GroupBasis.Cykl.V m (GroupBasis.Cykl.ι m u - t) * G M t ∂μ₁ :=
      funext fun M => (hG2 M u).trans (hG3 M _)
    rw [e]
    refine (TorusVariation.rVar_integral_le hr1 (fun M =>
      Continuous.integrable_of_hasCompactSupport ((hVc _).mul (hGc M))
        (.of_compactSpace _))).trans (lintegral_mono fun t => ?_)
    refine (rVar_const_mul_le hr0 _ _).trans (mul_le_mul' le_rfl ?_)
    have e2 : (fun M : ℕ => G M t) =
        fun M : ℕ => I (-(m : ℤ) + (min M m : ℕ) - 1) t - I (-(m : ℤ) - 1) t :=
      funext fun M => hG1 M t
    rw [e2, rVar_sub_const, hH]
    exact TorusVariation.rVar_comp_le hr0 (φ := fun M : ℕ => -(m : ℤ) + (min M m : ℕ) - 1)
      (fun x y h => by dsimp only; omega) (fun j => I j t)
  -- step 4: Jensen and Fubini
  have hVm : Measurable fun z : ZMod m × UnitAddCircle =>
      ‖GroupBasis.Cykl.V m (GroupBasis.Cykl.ι m z.1 - z.2)‖ₑ :=
    ((GroupBasis.Cykl.V_cont m).measurable.comp ((hι.comp measurable_fst).sub measurable_snd)).eNorm
  have hpt : ∀ u : ZMod m, (TorusVariation.rVar r fun M : ℕ => opD M a u) ^ q ≤
      5 ^ (q - 1) * ∫⁻ t, ‖GroupBasis.Cykl.V m (GroupBasis.Cykl.ι m u - t)‖ₑ * H t ^ q ∂μ₁ := by
    intro u
    refine (ENNReal.rpow_le_rpow (hR u) hq0.le).trans
      (jensen_waga (μ := μ₁) (w := fun t => ‖GroupBasis.Cykl.V m (GroupBasis.Cykl.ι m u - t)‖ₑ) (H := H)
        (C := 5) hq1.le (hVc _).measurable.eNorm hHm ?_)
    exact GroupBasis.Cykl.lint_V (measurable_const.sub measurable_id) hm (mL (GroupBasis.Cykl.ι m u))
  have hmain : ∫⁻ u, (TorusVariation.rVar r fun M : ℕ => opD M a u) ^ q ∂GroupBasis.unif m ≤
      5 ^ q * ENNReal.ofReal C₀ ^ q * 5 ^ q * ∫⁻ x, ‖a x‖ₑ ^ q ∂GroupBasis.unif m := by
    have h2 : Measurable fun z : ZMod m × UnitAddCircle =>
        ‖GroupBasis.Cykl.V m (GroupBasis.Cykl.ι m z.1 - z.2)‖ₑ * H z.2 ^ q :=
      hVm.mul ((hHm.pow_const q).comp measurable_snd)
    have h5 : (5 : ℝ≥0∞) ^ (q - 1) * 5 = 5 ^ q := by
      nth_rewrite 2 [← ENNReal.rpow_one 5]
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
    calc ∫⁻ u, (TorusVariation.rVar r fun M : ℕ => opD M a u) ^ q ∂GroupBasis.unif m
        ≤ ∫⁻ u, 5 ^ (q - 1) *
            ∫⁻ t, ‖GroupBasis.Cykl.V m (GroupBasis.Cykl.ι m u - t)‖ₑ * H t ^ q ∂μ₁ ∂GroupBasis.unif m :=
          lintegral_mono hpt
      _ = 5 ^ (q - 1) * ∫⁻ t, ∫⁻ u,
            ‖GroupBasis.Cykl.V m (GroupBasis.Cykl.ι m u - t)‖ₑ * H t ^ q ∂GroupBasis.unif m ∂μ₁ := by
          rw [lintegral_const_mul _ h2.lintegral_prod_right',
            lintegral_lintegral_swap h2.aemeasurable]
      _ ≤ 5 ^ (q - 1) * ∫⁻ t, 5 * H t ^ q ∂μ₁ := by
          gcongr with t
          rw [lintegral_mul_const _ Measurable.of_discrete]
          gcongr
          exact GroupBasis.Cykl.lint_V (hι.sub_const t) hm (gR t)
      _ = 5 ^ q * ∫⁻ t, H t ^ q ∂μ₁ := by
          rw [lintegral_const_mul _ (hHm.pow_const q), ← mul_assoc, h5]
      _ ≤ 5 ^ q * (ENNReal.ofReal C₀ ^ q * (5 ^ q * ∫⁻ x, ‖a x‖ₑ ^ q ∂GroupBasis.unif m)) := by
          gcongr
          exact hsum.trans (by gcongr)
      _ = _ := by ring
  -- from the normalized measure to counting measure
  have hcount : ∀ g : ZMod m → ℝ≥0∞, ∑ u, g u = (m : ℝ≥0∞) * ∫⁻ u, g u ∂GroupBasis.unif m := by
    intro g
    have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
    rw [GroupBasis.unif, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top m), one_mul]
  rw [hcount (fun u => (TorusVariation.rVar r fun M : ℕ => opD M a u) ^ q), hcount (fun u => ‖a u‖ₑ ^ q),
    mul_left_comm]
  exact mul_le_mul' le_rfl hmain

end CompactVariation

#print axioms CompactVariation.cyfra
