import CharacterBasisGroups.Basic
import CharacterBasis.Riesz
import Mathlib.Data.Int.CardIntervalMod

/-!
# Lemma 3.1 (`lem:cyclic`): intervals in a finite cyclic group

On the group dual to `ℤ/m`, the projection onto the frequencies `{-b, …, -1}` modulo `m`,
`0 ≤ b < m`, has `L^p` norm at most `50 ρ_p`, where `ρ_p` is a constant for the Riesz projection on
the circle. The statement is `CyclicBound`; the proof `cyclicBound` has no hypotheses, since the
theorem of M. Riesz is `CharacterBasis.rieszTheorem`.

The argument is the one in the paper. Let `V = 2F_{2m} - F_m`, where `F_s` are the Fejér kernels.
The coefficients of `V` on `[-m, -1]` are equal to `1`, and the averages of `|V|` over the circle
and over every translate of the grid `{x/m}` are at most `5` (`lint_V`).
1. `Af(t)` is the average of `V(t - x/m) f(x)` over `x`; `‖Af‖_{L^p(𝕋)} ≤ 5 ‖f‖` by Schur's test
   (`schur`).
2. The truncation of `Af` to `[-b, -1]` is a difference of two Riesz projections and costs `2ρ`
   (`riesz_trunc`).
3. The truncation `G` satisfies `G = G * V`, so its restriction to the grid costs `5` again
   (`schur`). Together this gives `50ρ` (`full`).
-/

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasisGroups
namespace Cyclic

local notation "μ₁" => (AddCircle.haarAddCircle : Measure UnitAddCircle)
local notation "𝐞" => (AddCircle.fourier (T := (1 : ℝ)))

/-! ## Schur's test -/

/-- Schur's test: if `∫ |K(x, y)| dν(y) ≤ C` for all `x` and `∫ |K(x, y)| dμ(x) ≤ C` for all `y`,
then the integral operator with kernel `K` has norm at most `C` from `L^p(ν)` to `L^p(μ)`. -/
theorem schur {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite μ] [SFinite ν] {K : X → Y → ℂ}
    (hK : Measurable (Function.uncurry K)) {f : Y → ℂ} (hf : Measurable f) {C : ℝ≥0∞}
    (h1 : ∀ x, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ C) (h2 : ∀ y, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ C)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    eLpNorm (fun x => ∫ y, K x y * f y ∂ν) p μ ≤ C * eLpNorm f p ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hP1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).2 hp1
  have hP : 0 < p.toReal := by linarith
  generalize hPP : p.toReal = P at *
  have hKf : Measurable (Function.uncurry fun x y => K x y * f y) :=
    hK.mul (hf.comp measurable_snd)
  have hm : AEStronglyMeasurable (fun x => ∫ y, K x y * f y ∂ν) μ :=
    (hKf.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
  have hKx : ∀ x, Measurable fun y => ‖K x y‖ₑ := fun x =>
    (hK.comp measurable_prodMk_left).eNorm
  have hfe : Measurable fun y => ‖f y‖ₑ := hf.eNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable, hPP]
  have pt : ∀ x, ‖∫ y, K x y * f y ∂ν‖ₑ ^ P ≤
      C ^ (P - 1) * ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ P ∂ν := by
    intro x
    have a1 : ‖∫ y, K x y * f y ∂ν‖ₑ ≤ ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂ν := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      exact lintegral_congr fun y => eNorm_mul _ _
    have a2 : ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂ν ≤
        (∫⁻ y, ‖K x y‖ₑ ∂ν) ^ (1 - P⁻¹) * (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ P ∂ν) ^ P⁻¹ := by
      have hi : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP1
      refine le_trans (le_of_eq ?_) (ENNReal.lintegral_mul_norm_pow_le (hKx x).aemeasurable
        ((hKx x).mul (hfe.pow_const P)).aemeasurable (sub_nonneg.2 hi) (inv_nonneg.2 hP.le)
        (by ring))
      refine lintegral_congr fun y => ?_
      change ‖K x y‖ₑ * ‖f y‖ₑ = ‖K x y‖ₑ ^ (1 - P⁻¹) * (‖K x y‖ₑ * ‖f y‖ₑ ^ P) ^ P⁻¹
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hP.le), ← mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hi) (inv_nonneg.2 hP.le),
        ENNReal.rpow_rpow_inv hP.ne']
      simp
    calc ‖∫ y, K x y * f y ∂ν‖ₑ ^ P
        ≤ (C ^ (1 - P⁻¹) * (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ P ∂ν) ^ P⁻¹) ^ P := by
          refine ENNReal.rpow_le_rpow (a1.trans (a2.trans ?_)) hP.le
          gcongr
          · exact sub_nonneg.2 (inv_le_one_of_one_le₀ hP1)
          · exact h1 x
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le, ENNReal.rpow_inv_rpow hP.ne',
            ← ENNReal.rpow_mul]
          congr 2
          field_simp
  have hKf2 : Measurable (Function.uncurry fun x y => ‖K x y‖ₑ * ‖f y‖ₑ ^ P) :=
    hK.eNorm.mul ((hfe.pow_const P).comp measurable_snd)
  have main : ∫⁻ x, ‖∫ y, K x y * f y ∂ν‖ₑ ^ P ∂μ ≤ C ^ P * ∫⁻ y, ‖f y‖ₑ ^ P ∂ν := by
    calc ∫⁻ x, ‖∫ y, K x y * f y ∂ν‖ₑ ^ P ∂μ
        ≤ ∫⁻ x, C ^ (P - 1) * ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ P ∂ν ∂μ := lintegral_mono pt
      _ = C ^ (P - 1) * ∫⁻ y, ∫⁻ x, ‖K x y‖ₑ * ‖f y‖ₑ ^ P ∂μ ∂ν := by
          have h3 : Measurable fun x => ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ P ∂ν :=
            hKf2.lintegral_prod_right'
          rw [lintegral_const_mul _ h3,
            lintegral_lintegral_swap hKf2.aemeasurable]
      _ ≤ C ^ (P - 1) * ∫⁻ y, C * ‖f y‖ₑ ^ P ∂ν := by
          gcongr with y
          have h4 : Measurable fun x => ‖K x y‖ₑ := (hK.comp measurable_prodMk_right).eNorm
          rw [lintegral_mul_const _ h4]
          gcongr
          exact h2 y
      _ = C ^ P * ∫⁻ y, ‖f y‖ₑ ^ P ∂ν := by
          rw [lintegral_const_mul _ (hfe.pow_const P), ← mul_assoc]
          congr 1
          nth_rewrite 2 [← ENNReal.rpow_one C]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
          simp
  calc (∫⁻ x, ‖∫ y, K x y * f y ∂ν‖ₑ ^ P ∂μ) ^ (1 / P)
      ≤ (C ^ P * ∫⁻ y, ‖f y‖ₑ ^ P ∂ν) ^ (1 / P) := ENNReal.rpow_le_rpow main (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hP.ne']

/-! ## The characters of `ℤ/m` and the grid on the circle -/

section Grid
variable (m : ℕ) [NeZero m]

/-- The grid `x ↦ x/m` on the circle. -/
def ι (x : ZMod m) : UnitAddCircle := ZMod.toAddCircle x

theorem fourier_ι (k : ℤ) (x : ZMod m) : 𝐞 k (ι m x) = charZ m (k : ZMod m) x := by
  rw [AddCircle.fourier_apply, ι, ← map_zsmul, zsmul_eq_mul]
  rfl

theorem charZ_add (φ ψ x : ZMod m) : charZ m (φ + ψ) x = charZ m φ x * charZ m ψ x := by
  simp [charZ, add_mul, AddChar.map_add_eq_mul]

theorem integral_unif (g : ZMod m → ℂ) : ∫ x, g x ∂unif m = (m : ℂ)⁻¹ * ∑ x, g x := by
  rw [unif, integral_smul_measure, integral_count]
  simp

theorem integral_charZ (φ : ZMod m) : ∫ x, charZ m φ x ∂unif m = if φ = 0 then 1 else 0 := by
  have h := AddChar.sum_mulShift φ (ZMod.isPrimitive_stdAddChar m)
  have h' : ∑ x, charZ m φ x = if φ = 0 then (m : ℂ) else 0 := by
    rw [ZMod.card] at h
    rw [show (if φ = 0 then (m : ℂ) else 0) = ((if φ = 0 then m else 0 : ℕ) : ℂ) by
      split_ifs <;> simp, ← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [charZ, mul_comm]
    rfl
  rw [integral_unif, h']
  have : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  split_ifs <;> simp [this]

end Grid

theorem integral_fourier (n : ℤ) : ∫ t : UnitAddCircle, 𝐞 n t ∂μ₁ = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (AddCircle.fourier_add_half_inv_index h one_pos)

/-! ## The Fejér kernel and the kernel `V = 2F_{2m} - F_m` -/

/-- The Fejér kernel `F_s(t) = |∑_{j<s} e(jt)|² / s ≥ 0`. -/
def Fe (s : ℕ) (t : UnitAddCircle) : ℝ := (s : ℝ)⁻¹ * ‖∑ j ∈ range s, 𝐞 (j : ℤ) t‖ ^ 2

theorem Fe_nonneg (s : ℕ) (t : UnitAddCircle) : 0 ≤ Fe s t := by unfold Fe; positivity

theorem Fe_cont (s : ℕ) : Continuous (Fe s) := by unfold Fe; fun_prop

theorem Fe_eq (s : ℕ) (t : UnitAddCircle) :
    ((Fe s t : ℝ) : ℂ) = (s : ℂ)⁻¹ * ∑ q ∈ range s ×ˢ range s, 𝐞 ((q.1 : ℤ) - q.2) t := by
  unfold Fe
  push_cast
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_product]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← AddCircle.fourier_neg, ← AddCircle.fourier_add, sub_eq_add_neg]

/-- The coefficient of the Fejér kernel, written as a number of pairs divided by `s`. -/
def cf (s : ℕ) (k : ℤ) : ℂ :=
  (s : ℂ)⁻¹ * (((range s ×ˢ range s).filter fun q => (q.1 : ℤ) - q.2 = k).card : ℂ)

theorem Fe_eq_sum (s : ℕ) (T : Finset ℤ)
    (hT : ∀ q ∈ range s ×ˢ range s, (q.1 : ℤ) - q.2 ∈ T) (t : UnitAddCircle) :
    ((Fe s t : ℝ) : ℂ) = ∑ k ∈ T, cf s k * 𝐞 k t := by
  rw [Fe_eq, ← Finset.sum_fiberwise_of_maps_to hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cf, mul_assoc]
  congr 1
  rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2], Finset.sum_const,
    nsmul_eq_mul]

theorem cf_neg {s k : ℕ} (hs : 0 < s) (hk : k ≤ s) : cf s (-(k : ℤ)) = 1 - (k : ℂ) / s := by
  have h : ((range s ×ˢ range s).filter fun q => (q.1 : ℤ) - q.2 = -(k : ℤ)) =
      (range (s - k)).image fun i => (i, i + k) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨i, by omega, rfl, by omega⟩
    · rintro ⟨a, h1, h2, h3⟩
      omega
  rw [cf, h, Finset.card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).1,
    Finset.card_range, Nat.cast_sub hk]
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

theorem integrable_comp {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {τ : X → UnitAddCircle} (hτ : Measurable τ) {g : UnitAddCircle → E} (hg : Continuous g) :
    Integrable (fun x => g (τ x)) μ := by
  refine Integrable.of_bound (hg.measurable.comp hτ).aestronglyMeasurable
    ‖(⟨g, hg⟩ : C(UnitAddCircle, E))‖ (ae_of_all _ fun x => ?_)
  exact (⟨g, hg⟩ : C(UnitAddCircle, E)).norm_coe_le_norm (τ x)

theorem card_mod (m c i : ℕ) (hm : 0 < m) :
    ((range (c * m)).filter fun j : ℕ => (m : ℤ) ∣ (i : ℤ) - j).card = c := by
  have h := Nat.count_modEq_card (b := c * m) hm i
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ hm, ite_eq_right (Nat.not_lt_zero _), add_zero,
    Nat.count_eq_card_filter_range] at h
  refine Eq.trans (congrArg Finset.card ?_) h
  ext j
  simp only [Finset.mem_filter, Nat.modEq_iff_dvd]

/-- The average of `F_{cm}` along `τ` is at most `c` if the frequencies not divisible by `m` have
average zero along `τ`. -/
theorem int_Fe {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {τ : X → UnitAddCircle} (hτ : Measurable τ) {m : ℕ} (hm : 0 < m)
    (h : ∀ k : ℤ, ¬ (m : ℤ) ∣ k → ∫ x, 𝐞 k (τ x) ∂μ = 0) {c : ℕ} (hc : 0 < c) :
    ∫ x, Fe (c * m) (τ x) ∂μ ≤ c := by
  have hb : ∀ k : ℤ, ‖∫ x, 𝐞 k (τ x) ∂μ‖ ≤ if (m : ℤ) ∣ k then (1 : ℝ) else 0 := by
    intro k
    split_ifs with hk
    · have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => 𝐞 k (τ x)) (C := 1)
        (ae_of_all _ fun x => by rw [AddCircle.fourier_apply]; simp)
      simpa using this
    · rw [h k hk, norm_zero]
  have e : ((∫ x, Fe (c * m) (τ x) ∂μ : ℝ) : ℂ) = ((c * m : ℕ) : ℂ)⁻¹ *
      ∑ q ∈ range (c * m) ×ˢ range (c * m), ∫ x, 𝐞 ((q.1 : ℤ) - q.2) (τ x) ∂μ := by
    rw [← integral_complex_ofReal]
    simp_rw [Fe_eq]
    rw [integral_const_mul, integral_finsetSum _ fun q _ =>
      integrable_comp hτ (map_continuous (𝐞 ((q.1 : ℤ) - q.2)))]
  have hs : (0 : ℝ) < ((c * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hc hm
  calc ∫ x, Fe (c * m) (τ x) ∂μ ≤ ‖((∫ x, Fe (c * m) (τ x) ∂μ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact le_abs_self _
    _ ≤ ((c * m : ℕ) : ℝ)⁻¹ * ∑ q ∈ range (c * m) ×ˢ range (c * m),
          if (m : ℤ) ∣ (q.1 : ℤ) - q.2 then (1 : ℝ) else 0 := by
        rw [e, norm_mul, norm_inv, Complex.norm_natCast]
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => hb _)
    _ = c := by
        rw [Finset.sum_product]
        simp_rw [Finset.sum_boole, card_mod m c _ hm]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- `V = 2F_{2m} - F_m`. -/
def V (m : ℕ) (t : UnitAddCircle) : ℂ := ((2 * Fe (2 * m) t - Fe (1 * m) t : ℝ) : ℂ)

theorem V_cont (m : ℕ) : Continuous (V m) :=
  Complex.continuous_ofReal.comp ((continuous_const.mul (Fe_cont _)).sub (Fe_cont _))

/-- The average of `|V|` along `τ` is at most `5` if the frequencies not divisible by `m` have
average zero along `τ`. -/
theorem lint_V {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {τ : X → UnitAddCircle} (hτ : Measurable τ) {m : ℕ} (hm : 0 < m)
    (h : ∀ k : ℤ, ¬ (m : ℤ) ∣ k → ∫ x, 𝐞 k (τ x) ∂μ = 0) :
    ∫⁻ x, ‖V m (τ x)‖ₑ ∂μ ≤ 5 := by
  have i1 := integrable_comp (μ := μ) hτ (Fe_cont (2 * m))
  have i2 := integrable_comp (μ := μ) hτ (Fe_cont (1 * m))
  have b1 := int_Fe hτ hm h (c := 2) (by norm_num)
  have b2 := int_Fe hτ hm h (c := 1) (by norm_num)
  calc ∫⁻ x, ‖V m (τ x)‖ₑ ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (2 * Fe (2 * m) (τ x) + Fe (1 * m) (τ x)) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [V, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have := Fe_nonneg (2 * m) (τ x)
        have := Fe_nonneg (1 * m) (τ x)
        constructor <;> linarith
    _ = ENNReal.ofReal (∫ x, (2 * Fe (2 * m) (τ x) + Fe (1 * m) (τ x)) ∂μ) := by
        refine (ofReal_integral_eq_lintegral_ofReal ((i1.const_mul 2).add i2) ?_).symm
        exact ae_of_all _ fun x => add_nonneg (mul_nonneg zero_le_two (Fe_nonneg _ _))
          (Fe_nonneg _ _)
    _ ≤ ENNReal.ofReal 5 := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (i1.const_mul 2) i2, integral_const_mul]
        push_cast at b1 b2
        linarith
    _ = 5 := by norm_num

/-- `V` has frequencies in `(-2m, 2m)`, and its coefficients on `[-m, 0]` are equal to `1`. -/
theorem V_coeff {m : ℕ} (hm : 0 < m) : ∃ v : ℤ → ℂ,
    (∀ t, V m t = ∑ k ∈ Ioo (-(2 * m : ℤ)) (2 * m), v k * 𝐞 k t) ∧
    ∀ k : ℕ, k ≤ m → v (-(k : ℤ)) = 1 := by
  refine ⟨fun k => 2 * cf (2 * m) k - cf (1 * m) k, fun t => ?_, fun k hk => ?_⟩
  · have h1 := Fe_eq_sum (2 * m) (Ioo (-(2 * m : ℤ)) (2 * m)) (by
      intro q hq
      simp only [Finset.mem_product, Finset.mem_range] at hq
      rw [Finset.mem_Ioo]
      omega) t
    have h2 := Fe_eq_sum (1 * m) (Ioo (-(2 * m : ℤ)) (2 * m)) (by
      intro q hq
      simp only [Finset.mem_product, Finset.mem_range] at hq
      rw [Finset.mem_Ioo]
      omega) t
    unfold V
    push_cast
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · change 2 * cf (2 * m) (-(k : ℤ)) - cf (1 * m) (-(k : ℤ)) = 1
    rw [cf_neg (by omega) (by omega), cf_neg (by omega) (by omega)]
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
    ring

/-! ## Truncation on the circle: two Riesz projections -/

section Trunc
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ρ : ℝ}

/-- The Riesz projection onto the frequencies `k ≥ 0`, on polynomials. -/
theorem riesz_zero (hR : CharacterBasis.RieszBound p ρ) (S : Finset ℤ) (c : ℤ → ℂ) :
    eLpNorm (fun t => ∑ k ∈ S with 0 ≤ k, c k * 𝐞 k t) p μ₁ ≤
      ENNReal.ofReal ρ * eLpNorm (fun t => ∑ k ∈ S, c k * 𝐞 k t) p μ₁ := by
  have eN : ∀ S : Finset ℤ, eLpNorm (fun t => ∑ k ∈ S, c k * 𝐞 k t) p μ₁ =
      ENNReal.ofReal ‖ContinuousMap.toLp p μ₁ ℂ (∑ k ∈ S, c k • 𝐞 k)‖ := by
    intro S
    rw [ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp μ₁ _)]
    congr 1
    ext t
    simp
  rw [eN, eN, ← ENNReal.ofReal_mul' (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hR S c)

/-- The projection onto the frequencies `k ≥ -b`, by modulation. -/
theorem riesz_shift (hR : CharacterBasis.RieszBound p ρ) (S : Finset ℤ) (c : ℤ → ℂ) (b : ℤ) :
    eLpNorm (fun t => ∑ k ∈ S with -b ≤ k, c k * 𝐞 k t) p μ₁ ≤
      ENNReal.ofReal ρ * eLpNorm (fun t => ∑ k ∈ S, c k * 𝐞 k t) p μ₁ := by
  have h := riesz_zero hR (S.map (addRightEmbedding b)) fun k => c (k - b)
  have hn : ∀ t, ‖𝐞 b t‖ = 1 := fun t => by rw [AddCircle.fourier_apply]; simp
  have hN : ∀ (t : UnitAddCircle) (z : ℂ), ‖z‖ = ‖𝐞 b t * z‖ := fun t z => by
    rw [norm_mul, hn, one_mul]
  have e1 : eLpNorm (fun t => ∑ k ∈ S.map (addRightEmbedding b) with 0 ≤ k,
      c (k - b) * 𝐞 k t) p μ₁ = eLpNorm (fun t => ∑ k ∈ S with -b ≤ k, c k * 𝐞 k t) p μ₁ := by
    refine eLpNorm_congr_norm_ae (Continuous.aestronglyMeasurable (by fun_prop))
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t => ?_)
    rw [hN t (∑ k ∈ S with -b ≤ k, c k * 𝐞 k t)]
    congr 1
    rw [Finset.sum_filter, Finset.sum_map, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [addRightEmbedding_apply, add_sub_cancel_right]
    by_cases hk : -b ≤ k
    · rw [ite_eq_left hk, ite_eq_left (by omega), AddCircle.fourier_add]
      ring
    · rw [ite_eq_right hk, ite_eq_right (by omega), mul_zero]
  have e2 : eLpNorm (fun t => ∑ k ∈ S.map (addRightEmbedding b),
      c (k - b) * 𝐞 k t) p μ₁ = eLpNorm (fun t => ∑ k ∈ S, c k * 𝐞 k t) p μ₁ := by
    refine eLpNorm_congr_norm_ae (Continuous.aestronglyMeasurable (by fun_prop))
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t => ?_)
    rw [hN t (∑ k ∈ S, c k * 𝐞 k t)]
    congr 1
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [addRightEmbedding_apply, add_sub_cancel_right]
    rw [AddCircle.fourier_add]
    ring
  rwa [e1, e2] at h

/-- The projection onto the frequencies `-b ≤ k < 0`. -/
theorem riesz_trunc (hR : CharacterBasis.RieszBound p ρ) (S : Finset ℤ) (c : ℤ → ℂ) (b : ℤ) (hb : 0 ≤ b) :
    eLpNorm (fun t => ∑ k ∈ S with -b ≤ k ∧ k < 0, c k * 𝐞 k t) p μ₁ ≤
      2 * ENNReal.ofReal ρ * eLpNorm (fun t => ∑ k ∈ S, c k * 𝐞 k t) p μ₁ := by
  have e : (fun t => ∑ k ∈ S with -b ≤ k ∧ k < 0, c k * 𝐞 k t) =
      (fun t => ∑ k ∈ S with -b ≤ k, c k * 𝐞 k t) -
        fun t => ∑ k ∈ S with 0 ≤ k, c k * 𝐞 k t := by
    ext t
    simp only [Pi.sub_apply, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> first | omega | simp
  rw [e, two_mul, add_mul]
  exact (eLpNorm_sub_le Fact.out).trans (add_le_add (riesz_shift hR S c b) (riesz_zero hR S c))

end Trunc

/-! ## Conclusion -/

section Main
variable {m : ℕ} [NeZero m]

theorem measurable_ι : Measurable (ι m) := Measurable.of_discrete

theorem fourier_sub_arg (k : ℤ) (s t : UnitAddCircle) : 𝐞 k (s - t) = 𝐞 k s * 𝐞 (-k) t := by
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply, zsmul_sub,
    neg_smul, sub_eq_add_neg, AddCircle.toCircle_add, Circle.coe_mul]

/-- Lemma 3.1 for a polynomial with all frequencies in `ℤ/m`, with the constant `50 ρ`. -/
theorem full (hm : 0 < m) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ}
    (hR : CharacterBasis.RieszBound p ρ) (a : ZMod m → ℂ) (b : ℕ) (hb : b < m) :
    eLpNorm (fun x => ∑ k ∈ Icc (-(b : ℤ)) (-1), a (k : ZMod m) * charZ m (k : ZMod m) x) p
        (unif m) ≤
      5 * (2 * ENNReal.ofReal ρ * 5) *
        eLpNorm (fun x => ∑ φ, a φ * charZ m φ x) p (unif m) := by
  obtain ⟨v, hv, hv1⟩ := V_coeff hm
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  set T := Ioo (-(2 * m : ℤ)) (2 * m) with hT
  -- averages over the circle and over the grid
  have mL : ∀ (c : UnitAddCircle) (k : ℤ), ¬ (m : ℤ) ∣ k → ∫ t, 𝐞 k (c - t) ∂μ₁ = 0 := by
    intro c k hk
    have hk0 : k ≠ 0 := fun h => hk (h ▸ dvd_zero _)
    simp_rw [fourier_sub_arg]
    rw [integral_const_mul, integral_fourier, ite_eq_right (by omega), mul_zero]
  have mR : ∀ (c : UnitAddCircle) (k : ℤ), ¬ (m : ℤ) ∣ k → ∫ t, 𝐞 k (t - c) ∂μ₁ = 0 := by
    intro c k hk
    have hk0 : k ≠ 0 := fun h => hk (h ▸ dvd_zero _)
    simp_rw [fourier_sub_arg]
    rw [integral_mul_const, integral_fourier, ite_eq_right hk0, zero_mul]
  have gL : ∀ (c : UnitAddCircle) (k : ℤ), ¬ (m : ℤ) ∣ k →
      ∫ x, 𝐞 k (c - ι m x) ∂unif m = 0 := by
    intro c k hk
    simp_rw [fourier_sub_arg, fourier_ι]
    rw [integral_const_mul, integral_charZ, ite_eq_right, mul_zero]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hk
  have gR : ∀ (c : UnitAddCircle) (k : ℤ), ¬ (m : ℤ) ∣ k →
      ∫ x, 𝐞 k (ι m x - c) ∂unif m = 0 := by
    intro c k hk
    simp_rw [fourier_sub_arg, fourier_ι]
    rw [integral_mul_const, integral_charZ, ite_eq_right, zero_mul]
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hι : Measurable (ι m) := measurable_ι
  -- step 1: passage to the circle
  have s1 := schur (μ := μ₁) (ν := unif m) (K := fun t x => V m (t - ι m x))
    (f := fun x => ∑ φ, a φ * charZ m φ x) (C := 5) (p := p)
    ((V_cont m).measurable.comp (measurable_fst.sub (hι.comp measurable_snd)))
    Measurable.of_discrete
    (fun t => lint_V (measurable_const.sub hι) hm (gL t))
    (fun x => lint_V (measurable_id.sub_const _) hm (mR (ι m x))) Fact.out hp
  have e1 : (fun t => ∫ x, V m (t - ι m x) * ∑ φ, a φ * charZ m φ x ∂unif m) =
      fun t => ∑ k ∈ T, (v k * a (k : ZMod m)) * 𝐞 k t := by
    ext t
    have e2 : ∀ x, V m (t - ι m x) * ∑ φ, a φ * charZ m φ x =
        ∑ k ∈ T, (v k * 𝐞 k t) * ∑ φ, a φ * charZ m (φ - (k : ZMod m)) x := by
      intro x
      rw [hv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fourier_sub_arg, fourier_ι, ← mul_assoc, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [sub_eq_add_neg, charZ_add]
      push_cast
      ring
    simp_rw [e2]
    rw [integral_finsetSum _ fun _ _ => .of_finite]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun _ _ => .of_finite]
    simp_rw [integral_const_mul, integral_charZ, sub_eq_zero]
    simp
    ring
  rw [e1] at s1
  -- step 2: truncation
  have s2 := riesz_trunc hR T (fun k => v k * a (k : ZMod m)) b (by positivity)
  have hTb : T.filter (fun k => -(b : ℤ) ≤ k ∧ k < 0) = Icc (-(b : ℤ)) (-1) := by
    ext k
    simp only [hT, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc]
    omega
  have hvk : ∀ k ∈ Icc (-(b : ℤ)) (-1), v k = 1 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have := hv1 k.natAbs (by omega)
    rwa [show -(k.natAbs : ℤ) = k by omega] at this
  have e3 : (fun t => ∑ k ∈ T with -(b : ℤ) ≤ k ∧ k < 0, v k * a (k : ZMod m) * 𝐞 k t) =
      fun t => ∑ k ∈ Icc (-(b : ℤ)) (-1), a (k : ZMod m) * 𝐞 k t := by
    ext t
    rw [hTb]
    exact Finset.sum_congr rfl fun k hk => by rw [hvk k hk, one_mul]
  rw [e3] at s2
  -- step 3: return to the grid
  have s3 := schur (μ := unif m) (ν := μ₁) (K := fun x t => V m (ι m x - t))
    (f := fun t => ∑ k ∈ Icc (-(b : ℤ)) (-1), a (k : ZMod m) * 𝐞 k t) (C := 5) (p := p)
    ((V_cont m).measurable.comp ((hι.comp measurable_fst).sub measurable_snd))
    (Continuous.measurable (by fun_prop))
    (fun x => lint_V (measurable_const.sub measurable_id) hm (mL (ι m x)))
    (fun t => lint_V (hι.sub_const _) hm (gR t)) Fact.out hp
  have e4 : (fun x => ∫ t, V m (ι m x - t) *
        ∑ k ∈ Icc (-(b : ℤ)) (-1), a (k : ZMod m) * 𝐞 k t ∂μ₁) =
      fun x => ∑ k ∈ Icc (-(b : ℤ)) (-1), a (k : ZMod m) * charZ m (k : ZMod m) x := by
    ext x
    have e5 : ∀ t, V m (ι m x - t) * ∑ k ∈ Icc (-(b : ℤ)) (-1), a (k : ZMod m) * 𝐞 k t =
        ∑ k ∈ Icc (-(b : ℤ)) (-1), a (k : ZMod m) *
          ∑ l ∈ T, (v l * 𝐞 l (ι m x)) * 𝐞 (k - l) t := by
      intro t
      rw [hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_left_comm, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [fourier_sub_arg, sub_eq_add_neg k l, AddCircle.fourier_add]
      ring
    have hint : ∀ k : ℤ, Integrable (fun t => 𝐞 k t) μ₁ := fun k =>
      integrable_comp measurable_id (map_continuous (𝐞 k))
    simp_rw [e5]
    rw [integral_finsetSum _ fun k _ =>
      (integrable_finsetSum _ fun l _ => (hint (k - l)).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_const_mul, integral_finsetSum _ fun l _ => (hint (k - l)).const_mul _]
    simp_rw [integral_const_mul, integral_fourier, sub_eq_zero]
    have hkT : k ∈ T := by
      rw [← hTb] at hk
      exact (Finset.mem_filter.1 hk).1
    have hx := fourier_ι m k x
    rw [AddCircle.fourier_apply] at hx
    simp [hkT, hvk k hk, hx]
  rw [e4] at s3
  calc _ ≤ _ := s3
    _ ≤ 5 * (2 * ENNReal.ofReal ρ * (5 *
        eLpNorm (fun x => ∑ φ, a φ * charZ m φ x) p (unif m))) := by
        gcongr
        exact s2.trans (by gcongr)
    _ = _ := by ring

end Main

end Cyclic

/-- **Lemma 3.1** (`lem:cyclic`): `‖{-b, …, -1}‖_p ≤ 50 ρ_p` on `ℤ/m`, for all `0 ≤ b < m`. -/
theorem cyclicBound : CyclicBound := by
  intro p hp1 hp
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  obtain ⟨ρ, hR⟩ := CharacterBasis.rieszTheorem p hp1 hp
  refine ⟨5 * (2 * ENNReal.ofReal ρ * 5), by finiteness, ?_⟩
  intro m _ b hb S a
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  classical
  set E : Set (ZMod m) := {φ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ b ∧ φ = -(k : ZMod m)} with hE
  have h := Cyclic.full hm hp.ne hR (fun φ => if φ ∈ S then a φ else 0) b hb
  have eR : (fun x => ∑ φ, (if φ ∈ S then a φ else 0) * charZ m φ x) =
      fun x => ∑ k ∈ S, a k * charZ m k x := by
    ext x
    simp [ite_mul, Finset.sum_ite_mem]
  have hinj : Set.InjOn (fun k : ℤ => (k : ZMod m)) (Icc (-(b : ℤ)) (-1) : Finset ℤ) := by
    intro k hk l hl hkl
    rw [Finset.mem_coe, Finset.mem_Icc] at hk hl
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub k l m).1 hkl
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
    omega
  have hEi : (univ.filter fun φ => φ ∈ E) =
      (Icc (-(b : ℤ)) (-1)).image fun k : ℤ => (k : ZMod m) := by
    ext φ
    simp only [hE, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨k, h1, h2, rfl⟩
      exact ⟨-(k : ℤ), by omega, by push_cast; rfl⟩
    · rintro ⟨k, h1, rfl⟩
      refine ⟨k.natAbs, by omega, by omega, ?_⟩
      rw [← Int.cast_natCast, ← Int.cast_neg]
      congr 1
      omega
  have eL : (fun x => ∑ k ∈ Icc (-(b : ℤ)) (-1),
        (if (k : ZMod m) ∈ S then a (k : ZMod m) else 0) * charZ m (k : ZMod m) x) =
      fun x => ∑ k ∈ S, E.indicator a k * charZ m k x := by
    ext x
    rw [← Finset.sum_image (f := fun φ => (if φ ∈ S then a φ else 0) * charZ m φ x) hinj, ← hEi,
      Finset.sum_filter]
    have h0 : ∀ φ, (if φ ∈ E then (if φ ∈ S then a φ else 0) * charZ m φ x else 0) =
        if φ ∈ S then E.indicator a φ * charZ m φ x else 0 := by
      intro φ
      by_cases h1 : φ ∈ E <;> by_cases h2 : φ ∈ S <;> simp [h1, h2]
    simp_rw [h0]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [eR, eL] at h
  exact h

end CharacterBasisGroups
