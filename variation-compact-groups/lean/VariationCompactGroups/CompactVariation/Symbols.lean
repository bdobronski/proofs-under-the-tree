import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Haar.Unique
import VariationCompactGroups.GroupBasis.Model
import VariationCompactGroups.GroupBasis.Finite
import VariationCompactGroups.TorusMaximal.Cylinders
import VariationCompactGroups.CompactVariation.Sets
import VariationCompactGroups.CompactVariation.Dilation

/-!
# Positive part: symbols on the model `ℤ^d × (ℤ/d!)^d` and the error symbol

Paper: `variation-compact-groups.tex`, Part II, §E4 and §E5.
Modelled on `TorusMaximal.Symbols`.

Fix `d` and `L = off d`. A node `m` belongs to the tree `tr m` and has dimension
`n_m = nn m = tr m + 1`. A frequency `y : Md d` has free coordinates `x_i = y.1 i / d!` (as real
numbers) and norm `|x| = nx y`.

* `Gam d k`: the subgroup `Γ_k` in the model;
* `phi d l`: the symbol `Φ_l`; `skale_phi`: this is a system of scales (`CompactVariation.Skale`);
* `uklad_model`: the characters of the model form a `CompactVariation.Uklad`;
* `one_sub_symU_le`: inequality (E4.3);
* `HH d m`: the cylinder `H_m` (with dilation `d!/n_m!`), `cen`, `JJ`, `isWall_JJ`: its form
  (E3.1);
* `mem_F_iff_mem_HH`: the equality (E4.2);
* `symE d k`: the symbol of the remainder `e_{k+1}` from (E5.1); `sum_abs_symE_le`:
  `∑_k ∑_y |e_k(y)| ≤ 1`.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate Nat

noncomputable section

namespace CompactVariation

open TorusBasis

open private integral_fejer_mul_conj continuous_fejer fejer_nonneg
  integral_fourier_mul_conj one_sub_prod_le sum_half_pow sum_shift_down sum_shift_up
  from VariationCompactGroups.TorusBasis.CharacterBasis

/-! ## Instances on the model -/

instance measurableAdd₂_zmod (m : ℕ) [NeZero m] : MeasurableAdd₂ (ZMod m) :=
  ⟨measurable_of_countable _⟩

instance measurableNeg_zmod (m : ℕ) : MeasurableNeg (ZMod m) := ⟨Measurable.of_discrete⟩

instance measurableAdd₂_Xd (d : ℕ) : MeasurableAdd₂ (Xd d) := by
  have hT : Measurable fun p : UnitAddCircle × UnitAddCircle => p.1 + p.2 :=
    continuous_add.measurable
  have hZ : Measurable fun p : ZMod (d !) × ZMod (d !) => p.1 + p.2 := measurable_of_countable _
  refine ⟨Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun i => ?_)⟩
  · have h : Measurable fun p : Xd d × Xd d => (p.1.1 i, p.2.1 i) :=
      ((measurable_pi_apply i).comp measurable_fst.fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd.fst)
    exact Measurable.comp (f := fun p : Xd d × Xd d => (p.1.1 i, p.2.1 i)) hT h
  · have h : Measurable fun p : Xd d × Xd d => (p.1.2 i, p.2.2 i) :=
      ((measurable_pi_apply i).comp measurable_fst.snd).prodMk
        ((measurable_pi_apply i).comp measurable_snd.snd)
    exact Measurable.comp (f := fun p : Xd d × Xd d => (p.1.2 i, p.2.2 i)) hZ h

instance measurableNeg_Xd (d : ℕ) : MeasurableNeg (Xd d) := by
  have hT : Measurable fun t : UnitAddCircle => -t := continuous_neg.measurable
  have hZ : Measurable fun t : ZMod (d !) => -t := Measurable.of_discrete
  refine ⟨Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun i => ?_)⟩
  · exact hT.comp ((measurable_pi_apply i).comp measurable_fst)
  · exact hZ.comp ((measurable_pi_apply i).comp measurable_snd)

instance isAddRightInvariant_unif (m : ℕ) [NeZero m] : (GroupBasis.unif m).IsAddRightInvariant := by
  unfold GroupBasis.unif; infer_instance

instance isAddRightInvariant_μd (d : ℕ) : (μd d).IsAddRightInvariant := by
  refine ⟨fun g => ?_⟩
  have h1 : MeasurePreserving (fun (t : Fin d → UnitAddCircle) i => t i + g.1 i)
      (TorusBasis.haarN d) (TorusBasis.haarN d) :=
    measurePreserving_pi _ _ fun i => measurePreserving_add_right _ (g.1 i)
  have h2 : MeasurePreserving (fun (z : Fin d → ZMod (d !)) i => z i + g.2 i)
      (GroupBasis.unifPi fun _ : Fin d => d !) (GroupBasis.unifPi fun _ : Fin d => d !) :=
    measurePreserving_pi _ _ fun i => measurePreserving_add_right _ (g.2 i)
  exact (h1.prod h2).map_eq

/-! ## Characters -/

theorem charN_add_arg {n : ℕ} (y : Fin n → ℤ) (θ θ' : Fin n → UnitAddCircle) :
    TorusBasis.charN y (θ + θ') = TorusBasis.charN y θ * TorusBasis.charN y θ' := by
  simp only [TorusBasis.charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [AddCircle.fourier_apply, Pi.add_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul]

/-- The characters of the model form a system of characters, additive also in the argument. -/
theorem uklad_model (d : ℕ) : Uklad (μd d) (χd d) where
  toCharSystem := GroupBasis.modelSystem d d (fun _ => (d !))
  map_add_arg i x x' := by
    simp only [χd, GroupBasis.charM, Prod.fst_add, Prod.snd_add, GroupBasis.charF_add_right, charN_add_arg]
    ring

/-! ## The subgroups `Γ_k` and the norm -/

/-- `Γ_k`: the further coordinates are zero, and all are divisible by `d! / k!`. -/
def Gam (d k : ℕ) : Set (Md d) :=
  {y | (∀ i : Fin d, k ≤ (i : ℕ) → y.1 i = 0 ∧ y.2 i = 0) ∧
    ∀ i, ((d ! / k ! : ℕ) : ℤ) ∣ y.1 i ∧ (d ! / k !) ∣ (y.2 i).val}

theorem Gam_mono {d j k : ℕ} (hjk : j ≤ k) (hkd : k ≤ d) : Gam d j ⊆ Gam d k := by
  intro y hy
  have h : d ! / k ! ∣ d ! / j ! := by
    obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial hjk
    obtain ⟨b, hb⟩ := Nat.factorial_dvd_factorial hkd
    have h1 : d ! / k ! = b := by rw [hb, Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]
    have h2 : d ! / j ! = a * b := by
      rw [hb, ha, mul_assoc, Nat.mul_div_cancel_left _ (Nat.factorial_pos j)]
    rw [h1, h2]
    exact dvd_mul_left _ _
  exact ⟨fun i hi => hy.1 i (hjk.trans hi), fun i =>
    ⟨(Int.natCast_dvd_natCast.2 h).trans (hy.2 i).1, h.trans (hy.2 i).2⟩⟩

private lemma dvd_val_neg {d k : ℕ} {w : ZMod (d !)} (h : d ! / k ! ∣ w.val) :
    d ! / k ! ∣ (-w).val := by
  by_cases hk : k ! ∣ (d !)
  · rw [ZMod.neg_val]
    split_ifs
    · exact dvd_zero _
    · exact Nat.dvd_sub (Nat.div_dvd_of_dvd hk) h
  · have h0 : d ! / k ! = 0 := by
      refine Nat.div_eq_of_lt (lt_of_not_ge fun hle => hk ?_)
      rcases le_total k d with h1 | h1
      · exact Nat.factorial_dvd_factorial h1
      · rw [le_antisymm hle (Nat.factorial_le h1)]
    rw [h0, zero_dvd_iff, ZMod.val_eq_zero] at h
    rw [h, neg_zero, ZMod.val_zero]
    exact dvd_zero _

theorem neg_mem_Gam {d k : ℕ} {y : Md d} (h : y ∈ Gam d k) : -y ∈ Gam d k := by
  refine ⟨fun i hi => ?_, fun i => ⟨?_, ?_⟩⟩
  · simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, neg_eq_zero]
    exact h.1 i hi
  · exact dvd_neg.2 (h.2 i).1
  · exact dvd_val_neg (h.2 i).2

theorem neg_mem_Gam_iff {d k : ℕ} {y : Md d} : -y ∈ Gam d k ↔ y ∈ Gam d k :=
  ⟨fun h => by simpa only [neg_neg] using neg_mem_Gam h, neg_mem_Gam⟩

/-- `|x| = max_i |y_i| / d!`. -/
def nx {d : ℕ} (y : Md d) : ℝ := (absMax y.1 : ℝ) / (d ! : ℕ)

theorem nx_nonneg {d : ℕ} (y : Md d) : 0 ≤ nx y := by unfold nx; positivity

theorem abs_coord_le_nx {d : ℕ} (y : Md d) (i : Fin d) : |(y.1 i : ℝ) / (d ! : ℕ)| ≤ nx y := by
  rw [abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast abs_le_absMaxZ y.1 i

theorem nx_lt {d : ℕ} {y : Md d} {a : ℝ} (ha : 0 < a) (h : ∀ i, |(y.1 i : ℝ) / (d ! : ℕ)| < a) :
    nx y < a := by
  rcases isEmpty_or_nonempty (Fin d) with he | he
  · have h0 : absMax y.1 = 0 := by
      rw [absMax, Finset.univ_eq_empty, Finset.sup_empty]
      rfl
    rwa [nx, h0, Nat.cast_zero, zero_div]
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => (y.1 i).natAbs
    have h1 := h i
    rw [abs_div, Nat.abs_cast] at h1
    rwa [nx, absMax, hi, Nat.cast_natAbs, Int.cast_abs]

/-- The quotient `y_i / (d!/k!)`, `i < k`: integer coordinates in a tree of dimension `k`. -/
def quotG (d k : ℕ) (hk : k ≤ d) (y : Md d) : Fin k → ℤ :=
  fun i => y.1 ⟨i, i.isLt.trans_le hk⟩ / ((d ! / k ! : ℕ) : ℤ)

theorem dil_pos {d k : ℕ} (hk : k ≤ d) : 0 < d ! / k ! :=
  Nat.div_pos (Nat.factorial_le hk) (Nat.factorial_pos _)

theorem dil_mul_fact {d k : ℕ} (hk : k ≤ d) : d ! / k ! * k ! = d ! :=
  Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk)

theorem dil_mul_quotG {d k : ℕ} (hk : k ≤ d) {y : Md d} (hy : y ∈ Gam d k) (i : Fin k) :
    ((d ! / k ! : ℕ) : ℤ) * quotG d k hk y i = y.1 ⟨i, i.isLt.trans_le hk⟩ :=
  Int.mul_ediv_cancel' (hy.2 _).1

theorem absMax_eq_dil_mul {d k : ℕ} (hk : k ≤ d) {y : Md d} (hy : y ∈ Gam d k) :
    absMax y.1 = d ! / k ! * absMax (quotG d k hk y) := by
  have hc : ∀ i : Fin k, (y.1 ⟨i, i.isLt.trans_le hk⟩).natAbs =
      d ! / k ! * (quotG d k hk y i).natAbs := fun i => by
    rw [← dil_mul_quotG hk hy i, Int.natAbs_mul, Int.natAbs_natCast]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
  · by_cases hi : (i : ℕ) < k
    · have h1 := hc ⟨i, hi⟩
      simp only [Fin.eta] at h1
      rw [h1]
      exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun j => (quotG d k hk y j).natAbs)
        (Finset.mem_univ (⟨i, hi⟩ : Fin k)))
    · rw [(hy.1 i (not_lt.1 hi)).1, Int.natAbs_zero]
      exact Nat.zero_le _
  · rcases isEmpty_or_nonempty (Fin k) with he | he
    · have h0 : absMax (quotG d k hk y) = 0 := by
        rw [absMax, Finset.univ_eq_empty, Finset.sup_empty]
        rfl
      rw [h0, mul_zero]
      exact Nat.zero_le _
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun i => (quotG d k hk y i).natAbs
      rw [absMax, absMax, hi, ← hc i]
      exact Finset.le_sup (f := fun j => (y.1 j).natAbs) (Finset.mem_univ _)

/-- The physical norm in terms of the quotient: `|x| = |z| / k!`. -/
theorem nx_eq_quotG {d k : ℕ} (hk : k ≤ d) {y : Md d} (hy : y ∈ Gam d k) :
    nx y = (absMax (quotG d k hk y) : ℝ) / (k ! : ℕ) := by
  have h1 : ((d ! / k ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (dil_pos hk).ne'
  have h2 : ((d ! : ℕ) : ℝ) = ((d ! / k ! : ℕ) : ℝ) * ((k ! : ℕ) : ℝ) := by
    exact_mod_cast (dil_mul_fact hk).symm
  rw [nx, absMax_eq_dil_mul hk hy, Nat.cast_mul, h2, mul_div_mul_left _ _ h1]

/-! ## The symbols `Φ_l` -/

open Classical in
/-- The symbol `Φ_l(γ) = 𝟏_{Γ_{n_l}}(γ) ∏_i (1 - |x_i|/R_l)_+`. -/
def phi (d l : ℕ) (y : Md d) : ℝ :=
  if y ∈ Gam d (nn l) then ∏ i, max (1 - |(y.1 i : ℝ) / (d ! : ℕ)| / RR l) 0 else 0

theorem phi_of_mem {d l : ℕ} {y : Md d} (h : y ∈ Gam d (nn l)) :
    phi d l y = ∏ i, max (1 - |(y.1 i : ℝ) / (d ! : ℕ)| / RR l) 0 := by
  unfold phi
  exact ite_eq_left h

theorem phi_of_notMem {d l : ℕ} {y : Md d} (h : y ∉ Gam d (nn l)) : phi d l y = 0 := by
  unfold phi
  exact ite_eq_right h

theorem RR_nonneg (l : ℕ) : 0 ≤ RR l := div_nonneg (Nat.cast_nonneg _) (factR_pos _).le

private lemma fac_le_one {d : ℕ} (l : ℕ) (y : Md d) (i : Fin d) :
    max (1 - |(y.1 i : ℝ) / (d ! : ℕ)| / RR l) 0 ≤ 1 := by
  refine max_le ?_ zero_le_one
  have h : 0 ≤ |(y.1 i : ℝ) / (d ! : ℕ)| / RR l := div_nonneg (abs_nonneg _) (RR_nonneg l)
  linarith

theorem phi_nonneg (d l : ℕ) (y : Md d) : 0 ≤ phi d l y := by
  by_cases h : y ∈ Gam d (nn l)
  · rw [phi_of_mem h]
    exact Finset.prod_nonneg fun i _ => le_max_right _ _
  · rw [phi_of_notMem h]

theorem phi_le_one (d l : ℕ) (y : Md d) : phi d l y ≤ 1 := by
  by_cases h : y ∈ Gam d (nn l)
  · rw [phi_of_mem h]
    exact Finset.prod_le_one₀ (fun i _ => le_max_right _ _) fun i _ => fac_le_one l y i
  · rw [phi_of_notMem h]
    exact zero_le_one

theorem phi_even (d l : ℕ) (y : Md d) : phi d l (-y) = phi d l y := by
  by_cases h : y ∈ Gam d (nn l)
  · rw [phi_of_mem h, phi_of_mem (neg_mem_Gam h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Prod.fst_neg, Pi.neg_apply, Int.cast_neg, neg_div, abs_neg]
  · rw [phi_of_notMem h, phi_of_notMem fun h' => h (neg_mem_Gam_iff.1 h')]

theorem phi_ne_zero {d l : ℕ} (hl : 1 ≤ l) {y : Md d} (h : phi d l y ≠ 0) :
    y ∈ Gam d (nn l) ∧ nx y < RR l := by
  have hG : y ∈ Gam d (nn l) := by
    by_contra h'
    exact h (phi_of_notMem h')
  refine ⟨hG, nx_lt (RR_pos hl) fun i => ?_⟩
  rw [phi_of_mem hG] at h
  have h1 := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  have h2 : 0 < 1 - |(y.1 i : ℝ) / (d ! : ℕ)| / RR l := by
    by_contra h3
    exact h1 (max_eq_right (not_lt.mp h3))
  rwa [sub_pos, div_lt_one (RR_pos hl)] at h2

/-! ## Measures with transforms `Φ_l` -/

/-- The distribution on `𝕋` with density `K_R(s t)` (the Fejér kernel after multiplication by
`s`). -/
def fejerS (R s : ℕ) : Measure UnitAddCircle :=
  AddCircle.haarAddCircle.withDensity fun t => ENNReal.ofReal (fejer R (s • t))

private lemma integral_fejerS_eq (R s : ℕ) (g : UnitAddCircle → ℂ) :
    ∫ t, g t ∂fejerS R s = ∫ t, (fejer R (s • t) : ℂ) * g t ∂AddCircle.haarAddCircle := by
  have hm : Measurable fun t : UnitAddCircle => ENNReal.ofReal (fejer R (s • t)) :=
    ((continuous_fejer R).comp (continuous_nsmul s)).measurable.ennreal_ofReal
  rw [fejerS, integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [ENNReal.toReal_ofReal (fejer_nonneg R _), Complex.real_smul]

private lemma integral_fejerS {R s : ℕ} (hR : 1 ≤ R) (hs : 0 < s) (u : ℤ) :
    ∫ t, AddCircle.fourier u t ∂fejerS R s =
      if (s : ℤ) ∣ u then ((max (1 - |(u : ℝ)| / ((s : ℝ) * R)) 0 : ℝ) : ℂ) else 0 := by
  rw [integral_fejerS_eq]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    have hmp : MeasurePreserving (fun t : UnitAddCircle => (s : ℤ) • t) AddCircle.haarAddCircle
        AddCircle.haarAddCircle :=
      Measure.measurePreserving_zsmul _ (by exact_mod_cast hs.ne')
    have e : ∀ t : UnitAddCircle, (fejer R (s • t) : ℂ) * AddCircle.fourier ((s : ℤ) * m) t =
        (fun w => (fejer R w : ℂ) * AddCircle.fourier m w) ((s : ℤ) • t) := fun t => by
      simp only [natCast_zsmul, AddCircle.fourier_apply]
      rw [mul_comm (s : ℤ) m, mul_zsmul, natCast_zsmul]
    have hc : Continuous fun w : UnitAddCircle => (fejer R w : ℂ) * AddCircle.fourier m w :=
      (Complex.continuous_ofReal.comp (continuous_fejer R)).mul (map_continuous _)
    simp only [e]
    rw [← integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable, hmp.map_eq]
    have h := integral_fejer_mul_conj hR (-m)
    simp only [AddCircle.fourier_neg, Complex.conj_conj, Int.cast_neg, abs_neg] at h
    rw [h]
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hs', mul_div_mul_left _ _ hs'.ne']
  · set a : UnitAddCircle := (((1 : ℝ) / s : ℝ) : UnitAddCircle) with ha
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    have hsa : s • a = 0 := by
      rw [ha, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div_cancel hs']
      exact AddCircle.coe_period 1
    have hne : AddCircle.fourier u a ≠ 1 := by
      intro h1
      rw [AddCircle.fourier_apply, Circle.coe_eq_one] at h1
      have h2 : u • a = 0 :=
        AddCircle.injective_toCircle one_ne_zero (h1.trans AddCircle.toCircle_zero.symm)
      rw [ha, ← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at h2
      obtain ⟨k, hk⟩ := h2
      simp only [zsmul_eq_mul, mul_one] at hk
      apply hdvd
      refine ⟨k, ?_⟩
      have h3 : (u : ℝ) = (s : ℝ) * k := by
        rw [hk]
        field_simp
      exact_mod_cast h3
    have hshift : ∀ t : UnitAddCircle,
        (fejer R (s • (t + a)) : ℂ) * AddCircle.fourier u (t + a) =
          (fejer R (s • t) : ℂ) * AddCircle.fourier u t * AddCircle.fourier u a := fun t => by
      rw [smul_add, hsa, add_zero, mul_assoc]
      simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
    have h := integral_add_right_eq_self (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (fun t => (fejer R (s • t) : ℂ) * AddCircle.fourier u t) a
    simp only [hshift] at h
    rw [integral_mul_const] at h
    have h0 : (∫ t, (fejer R (s • t) : ℂ) * AddCircle.fourier u t ∂AddCircle.haarAddCircle) *
        (AddCircle.fourier u a - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne)

private lemma isProb_fejerS {R s : ℕ} (hR : 1 ≤ R) (hs : 0 < s) :
    IsProbabilityMeasure (fejerS R s) := by
  constructor
  have h := integral_fejerS hR hs 0
  simp only [AddCircle.fourier_zero, dvd_zero, ite_true, Int.cast_zero, abs_zero, zero_div,
    sub_zero, max_eq_left zero_le_one, Complex.ofReal_one, integral_const, Complex.real_smul,
    mul_one] at h
  have h1 : (fejerS R s).real Set.univ = 1 := by exact_mod_cast h
  exact (ENNReal.toReal_eq_one_iff _).1 h1

private lemma integral_haar_fourier (u : ℤ) :
    ∫ t : UnitAddCircle, AddCircle.fourier u t ∂AddCircle.haarAddCircle =
      if u = 0 then 1 else 0 := by
  have h := integral_fourier_mul_conj u 0
  simpa only [AddCircle.fourier_zero, map_one, mul_one] using h

private lemma integral_unif_charZ (m : ℕ) [NeZero m] (w : ZMod m) :
    ∫ x, GroupBasis.charZ m w x ∂GroupBasis.unif m = if w = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [GroupBasis.charZ_zero_left, integral_const, probReal_univ, one_smul]
  · exact (GroupBasis.unifSystem m).integral_eq_zero w h

/-- The measure on `ℤ/d!` uniform on the annihilator of `Γ_k`: the image of `j ↦ k! j`, `j ∈ ℤ/s`,
where `s = d!/k!`. -/
private def anihM (d k s : ℕ) : Measure (ZMod (d !)) :=
  Measure.map (fun j : ZMod s => ((k ! * j.val : ℕ) : ZMod (d !))) (GroupBasis.unif s)

private lemma integral_anihM {d k s : ℕ} [NeZero s] (hd : d ! = k ! * s) (w : ZMod (d !)) :
    ∫ x, GroupBasis.charZ (d !) w x ∂anihM d k s = if s ∣ w.val then 1 else 0 := by
  have hm : Measurable fun j : ZMod s => ((k ! * j.val : ℕ) : ZMod (d !)) := Measurable.of_discrete
  rw [anihM, integral_map hm.aemeasurable
    ((GroupBasis.unifSystem (d !)).measurable w).aestronglyMeasurable]
  have e : ∀ j : ZMod s, GroupBasis.charZ (d !) w ((k ! * j.val : ℕ) : ZMod (d !)) =
      GroupBasis.charZ s ((w.val : ℕ) : ZMod s) j := by
    intro j
    have h1 : w * ((k ! * j.val : ℕ) : ZMod (d !)) =
        ((w.val * (k ! * j.val) : ℕ) : ZMod (d !)) := by
      rw [Nat.cast_mul w.val, ZMod.natCast_zmod_val]
    have h2 : ((w.val : ℕ) : ZMod s) * j = ((w.val * j.val : ℕ) : ZMod s) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    unfold GroupBasis.charZ
    rw [h1, h2, ZMod.toCircle_natCast, ZMod.toCircle_natCast]
    refine congrArg Complex.exp ?_
    have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hs : ((s : ℕ) : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
    have hd' : ((d ! : ℕ) : ℂ) = ((k ! : ℕ) : ℂ) * (s : ℂ) := by exact_mod_cast hd
    rw [hd', Nat.cast_mul w.val, Nat.cast_mul (k !), Nat.cast_mul w.val]
    field_simp
  simp only [e]
  rw [integral_unif_charZ]
  simp only [ZMod.natCast_eq_zero_iff]

private lemma isProb_anihM (d k s : ℕ) [NeZero s] : IsProbabilityMeasure (anihM d k s) := by
  have hm : Measurable fun j : ZMod s => ((k ! * j.val : ℕ) : ZMod (d !)) := Measurable.of_discrete
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-- `Φ_l` as a product over the free and the torsion coordinates. -/
private lemma phi_eq_prod {d l s : ℕ} (hl : 1 ≤ l) (hk : nn l ≤ d) (hs : s = d ! / (nn l)!)
    (y : Md d) : phi d l y =
      (∏ i : Fin d, if (i : ℕ) < nn l then
          (if (s : ℤ) ∣ y.1 i then max (1 - |(y.1 i : ℝ)| / ((s : ℝ) * RI l)) 0 else 0)
        else if y.1 i = 0 then 1 else 0) *
      ∏ i : Fin d, if (i : ℕ) < nn l then (if s ∣ (y.2 i).val then (1 : ℝ) else 0)
        else if y.2 i = 0 then 1 else 0 := by
  by_cases hG : y ∈ Gam d (nn l)
  · have h2 : (∏ i : Fin d, if (i : ℕ) < nn l then (if s ∣ (y.2 i).val then (1 : ℝ) else 0)
        else if y.2 i = 0 then 1 else 0) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      split_ifs with h h1 h1
      · rfl
      · exact absurd (hs ▸ (hG.2 i).2) h1
      · rfl
      · exact absurd (hG.1 i (not_lt.1 h)).2 h1
    rw [h2, mul_one, phi_of_mem hG]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h h1 h1
    · have hRI : (0 : ℝ) < RI l := by
        rw [← fact_mul_RR]
        exact mul_pos (factR_pos _) (RR_pos hl)
      have hf : ((d ! : ℕ) : ℝ) = (((nn l)! : ℕ) : ℝ) * (s : ℝ) := by
        rw [hs]
        exact_mod_cast (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hk)).symm
      have hs0 : (s : ℝ) ≠ 0 := by
        rw [hs]
        exact_mod_cast (dil_pos hk).ne'
      have e : |(y.1 i : ℝ) / (d ! : ℕ)| / RR l = |(y.1 i : ℝ)| / ((s : ℝ) * RI l) := by
        have hf0 := (factR_pos (nn l)).ne'
        rw [abs_div, Nat.abs_cast, hf, RR]
        change |(y.1 i : ℝ)| / ((((nn l)! : ℕ) : ℝ) * s) / ((RI l : ℝ) / (((nn l)! : ℕ) : ℝ)) = _
        field_simp
      rw [e]
    · exact absurd (hs ▸ (hG.2 i).1) h1
    · rw [h1, Int.cast_zero, zero_div, abs_zero, zero_div, sub_zero, max_eq_left zero_le_one]
    · exact absurd (hG.1 i (not_lt.1 h)).1 h1
  · rw [phi_of_notMem hG]
    symm
    rw [mul_eq_zero]
    by_contra hc
    rw [not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    rw [Finset.prod_eq_zero_iff, not_exists] at h1 h2
    have h1' := fun i => (not_and.1 (h1 i)) (Finset.mem_univ i)
    have h2' := fun i => (not_and.1 (h2 i)) (Finset.mem_univ i)
    refine hG ⟨fun i hi => ?_, fun i => ?_⟩
    · have a := h1' i
      have b := h2' i
      rw [ite_eq_right (not_lt.2 hi)] at a b
      constructor
      · by_contra h
        exact a (ite_eq_right h)
      · by_contra h
        exact b (ite_eq_right h)
    · rw [← hs]
      have a := h1' i
      have b := h2' i
      by_cases hi : (i : ℕ) < nn l
      · rw [ite_eq_left hi] at a b
        constructor
        · by_contra h
          exact a (ite_eq_right h)
        · by_contra h
          exact b (ite_eq_right h)
      · rw [ite_eq_right hi] at a b
        have a0 : y.1 i = 0 := by
          by_contra h
          exact a (ite_eq_right h)
        have b0 : y.2 i = 0 := by
          by_contra h
          exact b (ite_eq_right h)
        rw [a0, b0, ZMod.val_zero]
        exact ⟨dvd_zero _, dvd_zero _⟩

private lemma meas_phi {d l : ℕ} (hl : 1 ≤ l) (hL : l ≤ off d) :
    ∃ ν : Measure (Xd d), IsProbabilityMeasure ν ∧ ∀ y, ∫ x, χd d y x ∂ν = (phi d l y : ℂ) := by
  have hk : nn l ≤ d := tr_lt hl hL
  obtain ⟨s, hs⟩ : ∃ s, s = d ! / (nn l)! := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ dil_pos hk
  have : NeZero s := ⟨hs0.ne'⟩
  have hfs : d ! = (nn l)! * s := by
    rw [hs]
    exact (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hk)).symm
  have hRI : 1 ≤ RI l := by
    have h : (0 : ℝ) < (RI l : ℝ) := by
      rw [← fact_mul_RR]
      exact mul_pos (factR_pos _) (RR_pos hl)
    exact_mod_cast h
  let νT : Fin d → Measure UnitAddCircle := fun i =>
    if (i : ℕ) < nn l then fejerS (RI l) s else AddCircle.haarAddCircle
  let νF : Fin d → Measure (ZMod (d !)) := fun i =>
    if (i : ℕ) < nn l then anihM d (nn l) s else GroupBasis.unif (d !)
  have hνT : ∀ i, IsProbabilityMeasure (νT i) := fun i => by
    simp only [νT]
    split_ifs
    · exact isProb_fejerS hRI hs0
    · infer_instance
  have hνF : ∀ i, IsProbabilityMeasure (νF i) := fun i => by
    simp only [νF]
    split_ifs
    · exact isProb_anihM _ _ _
    · infer_instance
  refine ⟨(Measure.pi νT).prod (Measure.pi νF), inferInstance, fun y => ?_⟩
  have e : ∫ x, χd d y x ∂((Measure.pi νT).prod (Measure.pi νF)) =
      (∫ θ, TorusBasis.charN y.1 θ ∂Measure.pi νT) *
        ∫ z, GroupBasis.charF (fun _ : Fin d => d !) y.2 z ∂Measure.pi νF :=
    integral_prod_mul (μ := Measure.pi νT) (ν := Measure.pi νF) (fun θ => TorusBasis.charN y.1 θ)
      (fun z => GroupBasis.charF (fun _ : Fin d => d !) y.2 z)
  have e1 : ∫ θ, TorusBasis.charN y.1 θ ∂Measure.pi νT =
      ∏ i, ∫ t, AddCircle.fourier (y.1 i) t ∂νT i := by
    simp only [TorusBasis.charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    exact integral_fintype_prod_eq_prod fun i (t : UnitAddCircle) => AddCircle.fourier (y.1 i) t
  have e2 : ∫ z, GroupBasis.charF (fun _ : Fin d => d !) y.2 z ∂Measure.pi νF =
      ∏ i, ∫ x, GroupBasis.charZ (d !) (y.2 i) x ∂νF i := by
    simp only [GroupBasis.charF]
    exact integral_fintype_prod_eq_prod fun i x => GroupBasis.charZ (d !) (y.2 i) x
  rw [e, e1, e2, phi_eq_prod hl hk hs, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [νT]
    split_ifs with h h1 h1
    · rw [integral_fejerS hRI hs0, ite_eq_left h1]
    · rw [integral_fejerS hRI hs0, ite_eq_right h1, Complex.ofReal_zero]
    · rw [integral_haar_fourier, ite_eq_left h1, Complex.ofReal_one]
    · rw [integral_haar_fourier, ite_eq_right h1, Complex.ofReal_zero]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [νF]
    split_ifs with h h1 h1
    · rw [integral_anihM hfs, ite_eq_left h1, Complex.ofReal_one]
    · rw [integral_anihM hfs, ite_eq_right h1, Complex.ofReal_zero]
    · rw [integral_unif_charZ, ite_eq_left h1, Complex.ofReal_one]
    · rw [integral_unif_charZ, ite_eq_right h1, Complex.ofReal_zero]

/-- **Scales of the model**: `Φ_l`, `1 ≤ l ≤ off d`, are transforms of probability measures. -/
theorem skale_phi (d : ℕ) : Skale (μd d) (χd d) (phi d) (off d) where
  meas _ hl hL := meas_phi hl hL
  even := phi_even d
  nonneg := phi_nonneg d
  le_one := phi_le_one d

/-! ## Estimates for the symbols `U_m`, `D_m` -/

/-- `U_m` vanishes outside `Γ_{n_m} ∩ {|x| < R_m}`. -/
theorem symU_ne_zero {d m : ℕ} (hL : m ≤ off d) {y : Md d} (h : symU (phi d) (off d) m y ≠ 0) :
    1 ≤ m ∧ y ∈ Gam d (nn m) ∧ nx y < RR m := by
  have h0 : m ≠ 0 := fun h0 => h (by rw [h0, symU_zero])
  have h1 : 1 ≤ m := by omega
  refine ⟨h1, phi_ne_zero h1 fun h2 => h ?_⟩
  rw [symU_eq_mul h1 hL, h2]
  norm_num

/-- `D_m` vanishes outside `Γ_{n_m} ∩ {|x| < R_m}`. -/
theorem symD_ne_zero {d m : ℕ} {y : Md d} (h : symD (phi d) (off d) m y ≠ 0) :
    1 ≤ m ∧ m ≤ off d ∧ y ∈ Gam d (nn m) ∧ nx y < RR m := by
  have hm : 1 ≤ m ∧ m ≤ off d := by
    by_contra h'
    exact h (by rw [symD, ite_eq_right h'])
  refine ⟨hm.1, hm.2, (symU_ne_zero hm.2 fun h' => h ?_).2⟩
  have h1 := (skale_phi d).symU_mono y (Nat.sub_le m 1) (by omega : m ≤ off d + 1)
  have h2 : 0 ≤ symU (phi d) (off d) (m - 1) y := symU_nonneg _ _
  rw [symD_of_mem hm.1 hm.2]
  linarith

private lemma one_sub_phi_sq_le {d m l : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) (hL : l ≤ off d) {y : Md d}
    (hy : y ∈ Gam d (nn m)) : 1 - phi d l y ^ 2 ≤ 2 * (nn m : ℝ) * nx y / RR l := by
  classical
  have h0 := phi_nonneg d l y
  have h1 := phi_le_one d l y
  have hG : y ∈ Gam d (nn l) := Gam_mono (nn_mono hml) (tr_lt (hm.trans hml) hL) hy
  have h2 : 1 - phi d l y ≤ (nn m : ℝ) * (nx y / RR l) := by
    rw [phi_of_mem hG]
    refine (one_sub_prod_le Finset.univ _ (fun i _ => le_max_right _ _)
      fun i _ => fac_le_one l y i).trans ?_
    have h3 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        1 - max (1 - |(y.1 i : ℝ) / (d ! : ℕ)| / RR l) 0 ≤
        if (i : ℕ) < nn m then nx y / RR l else 0 := by
      intro i _
      by_cases hi : (i : ℕ) < nn m
      · rw [ite_eq_left hi]
        have h4 := le_max_left (1 - |(y.1 i : ℝ) / (d ! : ℕ)| / RR l) 0
        have h6 := div_le_div_of_nonneg_right (abs_coord_le_nx y i) (RR_nonneg l)
        linarith
      · rw [ite_eq_right hi, (hy.1 i (not_lt.mp hi)).1]
        simp
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (nx_nonneg y) (RR_nonneg l))
    have h7 : (Finset.univ.filter fun i : Fin d => (i : ℕ) < nn m).card ≤ nn m := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun i : Fin d => (i : ℕ) < nn m)
        (t := Finset.range (nn m)) (fun i : Fin d => (i : ℕ))
        (fun i hi => Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2))
        fun i _ j _ h => Fin.ext h
      rwa [Finset.card_range] at this
    exact_mod_cast h7
  have h6 : 2 * (nn m : ℝ) * nx y / RR l = 2 * ((nn m : ℝ) * (nx y / RR l)) := by ring
  rw [h6]
  nlinarith

private lemma sum_inv_RR_le {m : ℕ} (h1 : 1 ≤ m) : ∀ k, m ≤ k →
    ∑ l ∈ Finset.Icc m k, (RR l)⁻¹ ≤ 2 * (RR m)⁻¹ - (RR k)⁻¹ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    linarith
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hpos : (0 : ℝ) < RR k := RR_pos (h1.trans hk)
    have h2 : 2 * RR k ≤ RR (k + 1) := two_mul_RR_le (h1.trans hk)
    have h3 : (RR (k + 1))⁻¹ ≤ (2 * RR k)⁻¹ := inv_anti₀ (by positivity) h2
    rw [mul_inv] at h3
    linarith

/-- **Formula (E4.3)**: `1 - U_m(γ) ≤ 4 n_m |x| / R_m` for `γ ∈ Γ_{n_m}`. -/
theorem one_sub_symU_le {d m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ off d) {y : Md d}
    (hy : y ∈ Gam d (nn m)) :
    1 - symU (phi d) (off d) m y ≤ 4 * (nn m : ℝ) * nx y / RR m := by
  have h2 : 1 - symU (phi d) (off d) m y ≤
      ∑ l ∈ Finset.Icc m (off d), 2 * (nn m : ℝ) * nx y / RR l := by
    rw [symU, ite_eq_right (by omega)]
    refine (one_sub_prod_le _ _ (fun _ _ => sq_nonneg _)
      fun l _ => pow_le_one₀ (phi_nonneg d l y) (phi_le_one d l y)).trans ?_
    exact Finset.sum_le_sum fun l hl =>
      one_sub_phi_sq_le h1 (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2 hy
  refine h2.trans ?_
  have h := sum_inv_RR_le h1 (off d) hL
  have h0 : (0 : ℝ) ≤ (RR (off d))⁻¹ := inv_nonneg.2 (RR_nonneg _)
  have hx := nx_nonneg y
  simp only [div_eq_mul_inv]
  rw [← Finset.mul_sum]
  calc 2 * (nn m : ℝ) * nx y * ∑ l ∈ Finset.Icc m (off d), (RR l)⁻¹
      ≤ 2 * (nn m : ℝ) * nx y * (2 * (RR m)⁻¹) := by
        refine mul_le_mul_of_nonneg_left (by linarith) ?_
        positivity
    _ = 4 * (nn m : ℝ) * nx y * (RR m)⁻¹ := by ring

open Classical in
/-- `η_j 𝟏{γ ∈ Γ_{n_j}, |x| ≤ r_j}`, `η_j = 4 n_j r_j / R_j`. -/
def bnd (d j : ℕ) (y : Md d) : ℝ :=
  if y ∈ Gam d (nn j) ∧ nx y ≤ rr j then 4 * (nn j : ℝ) * rr j / RR j else 0

theorem bnd_nonneg {d j : ℕ} (hj : 1 ≤ j) (y : Md d) : 0 ≤ bnd d j y := by
  unfold bnd
  split_ifs
  · have := rr_pos hj
    exact div_nonneg (by positivity) (RR_nonneg _)
  · exact le_rfl

theorem one_sub_symU_le_bnd {d m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ off d) {y : Md d}
    (hy : y ∈ Gam d (nn m)) (hr : nx y ≤ rr m) : 1 - symU (phi d) (off d) m y ≤ bnd d m y := by
  refine (one_sub_symU_le h1 hL hy).trans ?_
  rw [bnd, ite_eq_left ⟨hy, hr⟩]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (RR_nonneg _)

/-- `∑_γ η_j 𝟏{γ ∈ Γ_{n_j}, |x| ≤ r_j} ≤ η_j t_{n_j} (2 q_{n_j} r_j + 1)^{n_j} = 2^{-j}/4`. -/
theorem sum_bnd_le {d j : ℕ} (h1 : 1 ≤ j) (hL : j ≤ off d) (S : Finset (Md d)) :
    ∑ y ∈ S, bnd d j y ≤ (1 / 2 : ℝ) ^ j / 4 := by
  classical
  have hk : nn j ≤ d := tr_lt h1 hL
  have hR : (0 : ℝ) < RR j := RR_pos h1
  have hr : (0 : ℝ) < rr j := rr_pos h1
  have hs := dil_pos hk
  have hfq : (((nn j)! : ℕ) : ℝ) * rr j = (rI j : ℝ) := fact_mul_rr j
  have hfs : ((d ! / (nn j)! : ℕ) : ℝ) * (((nn j)! : ℕ) : ℝ) = ((d ! : ℕ) : ℝ) := by
    exact_mod_cast dil_mul_fact hk
  have hcard : (S.filter fun y => y ∈ Gam d (nn j) ∧ nx y ≤ rr j).card ≤
      (2 * rI j + 1) ^ nn j * ((nn j)!) ^ nn j := by
    have h3 := Finset.card_le_card_of_injOn
      (s := S.filter fun y => y ∈ Gam d (nn j) ∧ nx y ≤ rr j)
      (t := (Fintype.piFinset fun _ : Fin (nn j) => Finset.Icc (-(rI j : ℤ)) (rI j : ℤ)) ×ˢ
        (Fintype.piFinset fun _ : Fin (nn j) => Finset.range ((nn j)!)))
      (fun y => (quotG d (nn j) hk y,
        fun i => (y.2 ⟨i, i.isLt.trans_le hk⟩).val / (d ! / (nn j)!)))
      (fun y hy => by
        have hy := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)
        · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp ?_)
          have h4 := hy.2
          rw [nx_eq_quotG hk hy.1, div_le_iff₀ (factR_pos _), mul_comm, hfq] at h4
          have h5 : absMax (quotG d (nn j) hk y) ≤ rI j := by exact_mod_cast h4
          exact (abs_le_absMaxZ _ i).trans (by exact_mod_cast h5)
        · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
          refine Nat.div_lt_of_lt_mul ?_
          rw [dil_mul_fact hk]
          exact ZMod.val_lt _)
      (fun y hy z hz hyz => by
        have hy := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1
        have hz := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2.1
        have h4 := congrArg Prod.fst hyz
        have h5 := congrArg Prod.snd hyz
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · by_cases hi : (i : ℕ) < nn j
          · have a := dil_mul_quotG hk hy ⟨i, hi⟩
            have b := dil_mul_quotG hk hz ⟨i, hi⟩
            simp only [Fin.eta] at a b
            rw [← a, ← b]
            exact congrArg _ (congrFun h4 ⟨i, hi⟩)
          · rw [(hy.1 i (not_lt.1 hi)).1, (hz.1 i (not_lt.1 hi)).1]
        · by_cases hi : (i : ℕ) < nn j
          · have a := Nat.mul_div_cancel' (hy.2 i).2
            have b := Nat.mul_div_cancel' (hz.2 i).2
            refine ZMod.val_injective _ ?_
            rw [← a, ← b]
            exact congrArg _ (congrFun h5 ⟨i, hi⟩)
          · rw [(hy.1 i (not_lt.1 hi)).2, (hz.1 i (not_lt.1 hi)).2])
    refine h3.trans (le_of_eq ?_)
    rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc, Finset.card_range]
    congr 2
    omega
  have hge : RR j = 2 ^ (j + 4) * (nn j : ℝ) * rr j * (((nn j)! : ℕ) : ℝ) ^ nn j *
      (2 * (rI j : ℝ) + 1) ^ nn j := by
    rw [RR_eq h1, ← hfq, ← mul_assoc (2 : ℝ)]
  have hcard' : ((S.filter fun y => y ∈ Gam d (nn j) ∧ nx y ≤ rr j).card : ℝ) ≤
      (2 * (rI j : ℝ) + 1) ^ nn j * (((nn j)! : ℕ) : ℝ) ^ nn j := by exact_mod_cast hcard
  simp only [bnd]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ((S.filter fun y => y ∈ Gam d (nn j) ∧ nx y ≤ rr j).card : ℝ) *
        (4 * (nn j : ℝ) * rr j / RR j)
      ≤ (2 * (rI j : ℝ) + 1) ^ nn j * (((nn j)! : ℕ) : ℝ) ^ nn j *
          (4 * (nn j : ℝ) * rr j / RR j) := by
        refine mul_le_mul_of_nonneg_right hcard' (div_nonneg ?_ hR.le)
        positivity
    _ = RR j / RR j * ((1 / 2 : ℝ) ^ j / 4) := by
        have h3 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
        rw [pow_add] at hge
        nth_rewrite 2 [hge]
        linear_combination (-(4 * (nn j : ℝ) * rr j * (((nn j)! : ℕ) : ℝ) ^ nn j *
          (2 * (rI j : ℝ) + 1) ^ nn j / RR j)) * h3
    _ = (1 / 2 : ℝ) ^ j / 4 := by rw [div_self hR.ne', one_mul]

/-! ## The cylinders `H_m` and the equality (E4.2) -/

/-- The dilation `q_d / q_k = d!/n_m!`. -/
def dil (d m : ℕ) : ℤ := ((d ! / (nn m)! : ℕ) : ℤ)

/-- The centre of the cylinder `H_m` in `ℤ^d`. -/
def cen (d m : ℕ) (i : Fin d) : ℤ :=
  dil d m * (if h : (i : ℕ) < nn m then (Dr (tr m)).cHat (loc m) ⟨i, h⟩ else 0)

/-- The sets `J^m_i` (after dilation). -/
def JJ (d m : ℕ) (i : Fin d) : Set ℤ :=
  if (i : ℕ) < nn m then
    if h : (i : ℕ) < ((Dr (tr m)).c (loc m)).length then
      Set.Icc (dil d m * (-((Dr (tr m)).M (((Dr (tr m)).c (loc m)).take i) : ℤ) -
        ((Dr (tr m)).c (loc m))[(i : ℕ)])) (-1)
    else if (i : ℕ) = ((Dr (tr m)).c (loc m)).length then
      {a | |a| ≤ dil d m * (Dr (tr m)).r (loc m) ∧ a ≠ 0}
    else {a | a ≠ 0}
  else {a | a ≠ 0}

/-- The cylinder `H_m` in `ℤ^d`, depending only on the free part. -/
def HHz (d m : ℕ) : Set (Fin d → ℤ) := {z | z - cen d m ∈ TorusMaximal.Hcen (JJ d m)}

/-- The cylinder `H_m` in the model `Md d`. -/
def HH (d m : ℕ) : Set (Md d) := {y | y.1 ∈ HHz d m}

theorem mem_HH {d m : ℕ} {y : Md d} : y ∈ HH d m ↔ y.1 ∈ HHz d m := Iff.rfl

theorem add_cen_mem_HHz (d m : ℕ) (z : Fin d → ℤ) :
    z + cen d m ∈ HHz d m ↔ z ∈ TorusMaximal.Hcen (JJ d m) := by
  change z + cen d m - cen d m ∈ TorusMaximal.Hcen (JJ d m) ↔ _
  rw [add_sub_cancel_right]

theorem isWall_JJ (d m : ℕ) (i : Fin d) : TorusMaximal.IsWall (JJ d m i) := by
  unfold JJ
  split_ifs
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inr (.inr rfl)
  · exact .inr (.inr rfl)

private lemma dil_mul_mem_JJ {d m : ℕ} (hk : nn m ≤ d) (i : Fin d) (hi : (i : ℕ) < nn m) (a : ℤ) :
    dil d m * a ∈ JJ d m i ↔ a ∈ (Dr (tr m)).JSet (loc m) ⟨i, hi⟩ := by
  have hs : (0 : ℤ) < dil d m := by
    unfold dil
    exact_mod_cast dil_pos hk
  unfold JJ Construction.JSet
  rw [ite_eq_left hi]
  split_ifs with h1 h2
  · refine and_congr (mul_le_mul_iff_right₀ hs) ⟨fun h => ?_, fun h => ?_⟩
    · have h3 : dil d m * a < 0 := by omega
      have h4 : a < 0 := by
        by_contra h5
        exact absurd h3 (not_lt.2 (mul_nonneg hs.le (not_lt.1 h5)))
      omega
    · have h3 : dil d m * a < 0 := mul_neg_of_pos_of_neg hs (by omega)
      omega
  · refine and_congr ?_ (mul_ne_zero_iff.trans (and_iff_right hs.ne'))
    rw [abs_mul, abs_of_pos hs]
    exact mul_le_mul_iff_right₀ hs
  · exact mul_ne_zero_iff.trans (and_iff_right hs.ne')

/-- On `Γ_{n_m}` the cylinder `H_m` of the model is the set `H_m` of the tree in the quotient. -/
theorem mem_HH_iff_mem_H {d m : ℕ} (h1 : 1 ≤ m) (hk : nn m ≤ d) {y : Md d}
    (hy : y ∈ Gam d (nn m)) :
    y ∈ HH d m ↔ quotG d (nn m) hk y ∈ (Dr (tr m)).H (loc m) := by
  obtain ⟨hl1, hl2, -⟩ := loc_spec h1
  obtain ⟨x, hx⟩ : ∃ x, x = quotG d (nn m) hk y := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = x - (Dr (tr m)).cHat (loc m) := ⟨_, rfl⟩
  have hs : dil d m ≠ 0 := by
    unfold dil
    exact_mod_cast (dil_pos hk).ne'
  have hw : ∀ (i : Fin d) (hi : (i : ℕ) < nn m),
      (y.1 - cen d m) i = dil d m * u ⟨i, hi⟩ := by
    intro i hi
    have h2 := dil_mul_quotG hk hy ⟨i, hi⟩
    simp only [Fin.eta] at h2
    rw [Pi.sub_apply, cen, dite_eq_left hi, hu, Pi.sub_apply, mul_sub, hx, dil, h2]
  have hw0 : ∀ i : Fin d, ¬ (i : ℕ) < nn m → (y.1 - cen d m) i = 0 := by
    intro i hi
    rw [Pi.sub_apply, cen, dite_eq_right hi, mul_zero, sub_zero, (hy.1 i (not_lt.1 hi)).1]
  have hH : x ∈ (Dr (tr m)).H (loc m) ↔ u ∈ (Dr (tr m)).Hc (loc m) := by
    change x ∈ (Dr (tr m)).H (loc m) ↔ u + (Dr (tr m)).cHat (loc m) ∈ (Dr (tr m)).H (loc m)
    rw [hu, sub_add_cancel]
  rw [← hx, hH, (Dr (tr m)).Hc_eq (Nat.succ_pos _) hl1 hl2]
  change y.1 - cen d m ∈ TorusMaximal.Hcen (JJ d m) ↔ _
  constructor
  · rintro (h0 | ⟨i, hi, hJ⟩)
    · have h0 : y.1 - cen d m = 0 := h0
      refine .inl (funext fun j => ?_)
      have h2 := hw ⟨j, j.isLt.trans_le hk⟩ j.isLt
      rw [h0] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left hs
    · have hin : (i : ℕ) < nn m := by
        by_contra h
        exact hi.2 (hw0 i h)
      refine .inr ⟨⟨i, hin⟩, ⟨fun l hl => ?_, fun h => hi.2 ?_⟩, ?_⟩
      · have hl' : (l : ℕ) < nn m := l.isLt
        have h2 := hi.1 ⟨l, hl'.trans_le hk⟩ (Fin.lt_def.2 (Fin.lt_def.1 hl))
        rw [hw ⟨l, hl'.trans_le hk⟩ hl'] at h2
        exact (mul_eq_zero.1 h2).resolve_left hs
      · rw [hw i hin, h, mul_zero]
      · rw [hw i hin] at hJ
        exact (dil_mul_mem_JJ hk i hin _).1 hJ
  · rintro (h0 | ⟨i, hi, hJ⟩)
    · have h0 : u = 0 := h0
      refine .inl (funext fun j => ?_)
      by_cases hj : (j : ℕ) < nn m
      · rw [hw j hj, h0, Pi.zero_apply, Pi.zero_apply, mul_zero]
      · exact hw0 j hj
    · have hid : (i : ℕ) < d := i.isLt.trans_le hk
      refine .inr ⟨⟨i, hid⟩, ⟨fun l hl => ?_, ?_⟩, ?_⟩
      · have hl' : (l : ℕ) < nn m := (Fin.lt_def.1 hl).trans i.isLt
        rw [hw l hl', hi.1 ⟨l, hl'⟩ (Fin.lt_def.2 (Fin.lt_def.1 hl)), mul_zero]
      · rw [hw ⟨i, hid⟩ i.isLt]
        exact mul_ne_zero hs hi.2
      · rw [hw ⟨i, hid⟩ i.isLt]
        exact (dil_mul_mem_JJ hk ⟨i, hid⟩ i.isLt _).2 hJ

/-- `F_{k+1}` in the model: `Γ_{k+1}` and the quotient in the set `A` of the tree `k`. -/
theorem mem_F_iff_quotG {d k : ℕ} (hk : k < d) (y : Md d) :
    emb d y ∈ F (k + 1) ↔ y ∈ Gam d (k + 1) ∧ quotG d (k + 1) hk y ∈ (Dr k).A := by
  rw [mem_F_iff hk]
  exact and_assoc.symm

/-- **(E4.2)**: `𝟏_{F_{n_m}} = 𝟏_{H_m}` on `Γ_{n_m} ∩ {|x| < R_m}`, when `m` is the root of its
tree or `|x| > r_{m-1}`. -/
theorem mem_F_iff_mem_HH {d m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ off d) {y : Md d}
    (hy : y ∈ Gam d (nn m)) (hR : nx y < RR m) (hlo : loc m = 1 ∨ rr (m - 1) < nx y) :
    emb d y ∈ F (tr m + 1) ↔ y ∈ HH d m := by
  have htd : tr m < d := tr_lt h1 hL
  have hk : nn m ≤ d := htd
  rw [mem_F_iff_quotG htd, mem_HH_iff_mem_H h1 hk hy]
  refine (and_iff_right hy).trans ?_
  have hx := nx_eq_quotG hk hy
  refine mem_A_iff_mem_H h1 (quotG d (nn m) hk y) ?_ (hlo.imp_right fun h => ?_)
  · rw [hx, div_lt_iff₀ (factR_pos _), mul_comm] at hR
    exact hR
  · rw [hx, lt_div_iff₀ (factR_pos _), mul_comm] at h
    exact h

/-- `F_{k+1} ⊂ Γ_{k+1} ∩ {|x| ≤ r_{b_{k+1}}}`. -/
theorem nx_le_of_mem_F {d k : ℕ} (hk : k < d) {y : Md d} (hy : emb d y ∈ F (k + 1)) :
    y ∈ Gam d (k + 1) ∧ nx y ≤ rr (off (k + 1)) := by
  obtain ⟨hG, hA⟩ := (mem_F_iff_quotG hk y).1 hy
  refine ⟨hG, ?_⟩
  rw [nx_eq_quotG (show k + 1 ≤ d from hk) hG, div_le_iff₀ (factR_pos _), mul_comm]
  exact absMax_le_of_mem hA

/-! ## The error symbol -/

/-- The indicator of a set of frequencies. -/
def ind {α : Type*} (B : Set α) : α → ℝ := B.indicator 1

theorem ind_of_mem {α : Type*} {B : Set α} {x : α} (h : x ∈ B) : ind B x = 1 := by
  simp only [ind, Set.indicator_of_mem h, Pi.one_apply]

theorem ind_of_notMem {α : Type*} {B : Set α} {x : α} (h : x ∉ B) : ind B x = 0 := by
  simp only [ind, Set.indicator_of_notMem h]

theorem ind_nonneg {α : Type*} (B : Set α) (x : α) : 0 ≤ ind B x := by
  by_cases h : x ∈ B
  · rw [ind_of_mem h]; exact zero_le_one
  · rw [ind_of_notMem h]

theorem ind_le_one {α : Type*} (B : Set α) (x : α) : ind B x ≤ 1 := by
  by_cases h : x ∈ B
  · rw [ind_of_mem h]
  · rw [ind_of_notMem h]; exact zero_le_one

/-- The indices `I_{k+1} = [off k + 1, off (k+1)]` of the nodes of the tree `k`. -/
def Ik (k : ℕ) : Finset ℕ := Finset.Icc (off k + 1) (off (k + 1))

theorem mem_Ik {k m : ℕ} : m ∈ Ik k ↔ off k < m ∧ m ≤ off (k + 1) := by
  rw [Ik, Finset.mem_Icc]
  exact Iff.rfl

theorem tr_of_mem_Ik {k m : ℕ} (h : m ∈ Ik k) : tr m = k := tr_eq (mem_Ik.mp h).1 (mem_Ik.mp h).2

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

/-- The symbol `e_{k+1}` of the remainder `ℰ_{k+1} = W_{k+1} - ∑_{m ∈ I_{k+1}} D̃_m T_{H_m} D_m`,
where `W_{k+1} = T_{F_{k+1}} - U_{a_{k+1} - 1}` and `a_{k+1} - 1 = off k`. -/
def symE (d k : ℕ) (y : Md d) : ℝ :=
  ind {y : Md d | emb d y ∈ F (k + 1)} y - symU (phi d) (off d) (off k) y -
    ∑ m ∈ Ik k, symDt (phi d) (off d) m y * ind (HH d m) y * symD (phi d) (off d) m y

/-- The decomposition (E5.1) on the level of symbols. -/
theorem ind_sub_symU_eq (d k : ℕ) (y : Md d) :
    ind {y : Md d | emb d y ∈ F (k + 1)} y - symU (phi d) (off d) (off k) y =
      ∑ m ∈ Ik k, symDt (phi d) (off d) m y * ind (HH d m) y * symD (phi d) (off d) m y +
        symE d k y := by
  rw [symE]
  ring

/-- `D̃_m = U_{min(m+1,L)} - U_{m-2}` for `1 ≤ m ≤ L`. -/
theorem symDt_eq {I : Type} {w : ℕ → I → ℝ} {L m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ L) (x : I) :
    symDt w L m x = symU w L (min (m + 1) L) x - symU w L (m - 2) x := by
  have h0 : symD w L (m - 1) x = symU w L (m - 1) x - symU w L (m - 2) x := by
    rcases Nat.lt_or_ge m 2 with h | h
    · obtain rfl : m = 1 := by omega
      simp [symD]
    · rw [symD_of_mem (by omega) (by omega), Nat.sub_sub]
  have h2 : symD w L (m + 1) x = symU w L (min (m + 1) L) x - symU w L m x := by
    rcases Nat.lt_or_ge m L with h | h
    · rw [min_eq_left (by omega), symD_of_mem (m := m + 1) (by omega) h, Nat.add_sub_cancel]
    · obtain rfl : m = L := by omega
      rw [min_eq_right (by omega), symD, ite_eq_right (by omega), sub_self]
  rw [symDt, h0, symD_of_mem h1 hL, h2]
  ring

private lemma sum_symD_Ik {d k : ℕ} (hk : k < d) (y : Md d) :
    ∑ m ∈ Ik k, symD (phi d) (off d) m y =
      symU (phi d) (off d) (off (k + 1)) y - symU (phi d) (off d) (off k) y := by
  have hd : off (k + 1) ≤ off d := off_strictMono.monotone hk
  have key : ∀ b, off k ≤ b → b ≤ off d → ∑ m ∈ Finset.Icc (off k + 1) b, symD (phi d) (off d) m y =
      symU (phi d) (off d) b y - symU (phi d) (off d) (off k) y := by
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
private lemma ind_mul_symU {d k : ℕ} (hk : k < d) (y : Md d) :
    ind {y : Md d | emb d y ∈ F (k + 1)} y * symU (phi d) (off d) (off k) y =
      symU (phi d) (off d) (off k) y := by
  by_cases h : symU (phi d) (off d) (off k) y = 0
  · rw [h, mul_zero]
  · obtain ⟨h1, h2, h3⟩ := symU_ne_zero (off_strictMono.monotone hk.le) h
    have hy : emb d y ∈ F (k + 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
        cases k with
        | zero => rw [off_zero] at h1; omega
        | succ j => exact ⟨j, rfl⟩
      have ht : nn (off (j + 1)) = j + 1 := by rw [nn, tr_off_succ]
      rw [ht] at h2
      have hkd : j + 1 + 1 ≤ d := hk
      have hG : y ∈ Gam d (j + 1 + 1) := Gam_mono (Nat.le_succ _) hkd h2
      refine (mem_F_iff_quotG hk y).2 ⟨hG, mem_A_of_abs_le fun i => ?_⟩
      have h4 : nx y < (NNq (j + 1) : ℝ) / ((j + 1 + 1)! : ℕ) := by
        rw [← rr_off_succ, rr_succ h1]
        exact h3
      rw [nx_eq_quotG hkd hG, div_lt_div_iff_of_pos_right (factR_pos _)] at h4
      have h5 : absMax (quotG d (j + 1 + 1) hkd y) ≤ NNq (j + 1) := by exact_mod_cast h4.le
      exact (abs_le_absMaxZ _ i).trans (by exact_mod_cast h5)
    rw [ind_of_mem (B := {y : Md d | emb d y ∈ F (k + 1)}) hy, one_mul]

/-- The formula for the symbol of the remainder. -/
theorem symE_eq {d k : ℕ} (hk : k < d) (y : Md d) :
    symE d k y = ind {y : Md d | emb d y ∈ F (k + 1)} y *
        (1 - symU (phi d) (off d) (off (k + 1)) y) +
      ∑ m ∈ Ik k, (ind {y : Md d | emb d y ∈ F (k + 1)} y -
        symDt (phi d) (off d) m y * ind (HH d m) y) * symD (phi d) (off d) m y := by
  have h1 : ∑ m ∈ Ik k, (ind {y : Md d | emb d y ∈ F (k + 1)} y -
        symDt (phi d) (off d) m y * ind (HH d m) y) * symD (phi d) (off d) m y =
      ind {y : Md d | emb d y ∈ F (k + 1)} y * ∑ m ∈ Ik k, symD (phi d) (off d) m y -
        ∑ m ∈ Ik k, symDt (phi d) (off d) m y * ind (HH d m) y * symD (phi d) (off d) m y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h1, sum_symD_Ik hk, symE]
  linear_combination ind_mul_symU hk y

/-- Estimate of the `m`-th summand: either `D_m ≤ 1 - U_{m-1}`, or (E4.2) and `U_{m-2}(γ) = 0`. -/
private lemma abs_term_le {d k m : ℕ} (hm : m ∈ Ik k) (hk : k < d) (y : Md d) :
    |(ind {y : Md d | emb d y ∈ F (k + 1)} y - symDt (phi d) (off d) m y * ind (HH d m) y) *
        symD (phi d) (off d) m y| ≤
      (if 2 ≤ m then bnd d (m - 1) y else 0) +
        (if m < off d then bnd d (m + 1) y else bnd d (off d) y) := by
  have hS := skale_phi d
  have htr := tr_of_mem_Ik hm
  obtain ⟨hm1, hm2⟩ := mem_Ik.mp hm
  have h1 : 1 ≤ m := by omega
  have hL : m ≤ off d := hm2.trans (off_strictMono.monotone hk)
  obtain ⟨hD0, hD1⟩ := hS.symD_mem_Icc m y
  have hDt := symDt_eq (w := phi d) h1 hL y
  have ht0 : 0 ≤ symDt (phi d) (off d) m y :=
    add_nonneg (add_nonneg (hS.symD_mem_Icc _ y).1 (hS.symD_mem_Icc _ y).1) (hS.symD_mem_Icc _ y).1
  have ht1 : symDt (phi d) (off d) m y ≤ 1 := by
    rw [hDt]
    have h0 : 0 ≤ symU (phi d) (off d) (m - 2) y := symU_nonneg _ _
    linarith [hS.symU_le_one (min (m + 1) (off d)) y]
  have hb1 : 0 ≤ (if 2 ≤ m then bnd d (m - 1) y else 0) := by
    split_ifs with h
    · exact bnd_nonneg (by omega) y
    · exact le_rfl
  have hb2 : 0 ≤ (if m < off d then bnd d (m + 1) y else bnd d (off d) y) := by
    split_ifs
    · exact bnd_nonneg (by omega) y
    · exact bnd_nonneg (by omega) y
  by_cases hDz : symD (phi d) (off d) m y = 0
  · rw [hDz, mul_zero, abs_zero]
    exact add_nonneg hb1 hb2
  obtain ⟨-, -, hG, hR⟩ := symD_ne_zero hDz
  by_cases hA : 2 ≤ m ∧ y ∈ Gam d (nn (m - 1)) ∧ nx y ≤ rr (m - 1)
  · -- `|x| ≤ r_{m-1}`, `γ ∈ Γ_{n_{m-1}}`
    obtain ⟨hm', hG', hr'⟩ := hA
    refine le_add_of_le_of_nonneg ?_ hb2
    rw [ite_eq_left hm']
    refine le_trans ?_ (one_sub_symU_le_bnd (by omega) (by omega) hG' hr')
    have h2 : symD (phi d) (off d) m y ≤ 1 - symU (phi d) (off d) (m - 1) y := by
      rw [symD_of_mem h1 hL]
      linarith [hS.symU_le_one m y]
    refine le_trans ?_ h2
    rw [abs_mul, abs_of_nonneg hD0]
    refine mul_le_of_le_one_left hD0 (abs_le.mpr ?_)
    have h3 := mul_nonneg ht0 (ind_nonneg (HH d m) y)
    have h4 := (mul_le_mul ht1 (ind_le_one (HH d m) y) (ind_nonneg (HH d m) y)
      zero_le_one).trans_eq (one_mul 1)
    constructor <;> linarith [ind_nonneg {y : Md d | emb d y ∈ F (k + 1)} y,
      ind_le_one {y : Md d | emb d y ∈ F (k + 1)} y]
  · refine le_add_of_nonneg_of_le hb1 ?_
    have hlo : loc m = 1 ∨ rr (m - 1) < nx y := by
      by_cases hl : loc m = 1
      · exact .inl hl
      · right
        obtain ⟨hl1, hl2, hl3⟩ := loc_spec h1
        have ht : tr (m - 1) = tr m := tr_eq (by omega) (by have := le_off_tr m; omega)
        by_contra h'
        refine hA ⟨by omega, ?_, not_lt.mp h'⟩
        rw [nn, ht]
        exact hG
    have hiff := mem_F_iff_mem_HH h1 hL hG hR hlo
    rw [htr] at hiff
    by_cases hF : emb d y ∈ F (k + 1)
    · rw [ind_of_mem (B := {y : Md d | emb d y ∈ F (k + 1)}) hF, ind_of_mem (hiff.mp hF),
        mul_one, abs_mul, abs_of_nonneg hD0, abs_of_nonneg (by linarith)]
      have h2 : symU (phi d) (off d) (m - 2) y = 0 := by
        by_contra h'
        obtain ⟨h3, h4, h5⟩ := symU_ne_zero (by omega : m - 2 ≤ off d) h'
        refine hA ⟨by omega, Gam_mono (nn_mono (by omega)) (tr_lt (by omega) (by omega)) h4, ?_⟩
        have h6 := rr_succ h3
        rw [show m - 2 + 1 = m - 1 by omega] at h6
        rw [h6]
        exact h5.le
      rw [h2, sub_zero] at hDt
      have h5 : (1 - symDt (phi d) (off d) m y) * symD (phi d) (off d) m y ≤
          1 - symU (phi d) (off d) (min (m + 1) (off d)) y := by
        rw [← hDt]
        nlinarith
      refine h5.trans ?_
      split_ifs with hmL
      · rw [min_eq_left (by omega)]
        refine one_sub_symU_le_bnd (by omega) hmL
          (Gam_mono (nn_mono (Nat.le_succ m)) (tr_lt (by omega) hmL) hG) ?_
        rw [rr_succ h1]
        exact hR.le
      · have hmd : m = off d := by omega
        have hkd : k + 1 = d := by
          have := off_strictMono.lt_iff_lt.not.mp (by omega : ¬ off (k + 1) < off d)
          omega
        rw [min_eq_right (by omega)]
        have h7 := (nx_le_of_mem_F hk hF).2
        rw [hkd, ← hmd] at h7
        have h8 := one_sub_symU_le_bnd h1 hL hG h7
        rwa [hmd] at h8
    · rw [ind_of_notMem (B := {y : Md d | emb d y ∈ F (k + 1)}) hF,
        ind_of_notMem fun h => hF (hiff.mpr h), mul_zero, sub_zero, zero_mul, abs_zero]
      exact hb2

/-- Each `η_j` occurs at most four times, in all trees together. -/
theorem sum_abs_symE_le_bnd {d : ℕ} (hd : 1 ≤ d) (y : Md d) :
    ∑ k ∈ Finset.range d, |symE d k y| ≤ 4 * ∑ j ∈ Finset.Icc 1 (off d), bnd d j y := by
  have hL : 1 ≤ off d := hd.trans (le_off d)
  have hoff : ∀ k, 1 ≤ off (k + 1) := fun k => (Nat.succ_pos k).trans_le (le_off (k + 1))
  have hfirst : ∀ k ∈ Finset.range d,
      |ind {y : Md d | emb d y ∈ F (k + 1)} y * (1 - symU (phi d) (off d) (off (k + 1)) y)| ≤
        bnd d (off (k + 1)) y := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hF : emb d y ∈ F (k + 1)
    · rw [ind_of_mem (B := {y : Md d | emb d y ∈ F (k + 1)}) hF, one_mul,
        abs_of_nonneg (by linarith [(skale_phi d).symU_le_one (off (k + 1)) y])]
      obtain ⟨hG, hr⟩ := nx_le_of_mem_F hk hF
      refine one_sub_symU_le_bnd (hoff k) (off_strictMono.monotone hk) ?_ hr
      rw [nn, tr_off_succ]
      exact hG
    · rw [ind_of_notMem (B := {y : Md d | emb d y ∈ F (k + 1)}) hF, zero_mul, abs_zero]
      exact bnd_nonneg (hoff k) y
  have hone : ∀ k ∈ Finset.range d, |symE d k y| ≤ bnd d (off (k + 1)) y +
      ∑ m ∈ Ik k, ((if 2 ≤ m then bnd d (m - 1) y else 0) +
        (if m < off d then bnd d (m + 1) y else bnd d (off d) y)) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [symE_eq hk']
    refine (abs_add_le _ _).trans (add_le_add (hfirst k hk) ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m hm => abs_term_le hm hk' y)
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_add_distrib, sum_Ik, Finset.sum_add_distrib]
  have hbnd : ∀ j ∈ Finset.Icc 1 (off d), 0 ≤ bnd d j y := fun j hj =>
    bnd_nonneg (Finset.mem_Icc.mp hj).1 y
  -- first terms: distinct indices `off 1 < off 2 < …`
  have hA : ∑ k ∈ Finset.range d, bnd d (off (k + 1)) y ≤
      ∑ j ∈ Finset.Icc 1 (off d), bnd d j y := by
    have hinj : Set.InjOn (fun k => off (k + 1)) (Finset.range d : Set ℕ) := fun a _ b _ h => by
      have := off_strictMono.injective h
      omega
    rw [← Finset.sum_image (f := fun j => bnd d j y) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => hbnd j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Icc.mpr ⟨hoff k, off_strictMono.monotone (Finset.mem_range.mp hk)⟩
  obtain ⟨q, hq⟩ : ∃ q, off d = q + 1 := ⟨off d - 1, by omega⟩
  have h2 : 0 ≤ ∑ j ∈ Finset.Icc 1 q, bnd d j y :=
    Finset.sum_nonneg fun j hj => bnd_nonneg (Finset.mem_Icc.mp hj).1 y
  rw [hq] at hA ⊢
  have e1 := sum_shift_down (fun j => bnd d j y) q
  have e2 := sum_shift_up (fun j => bnd d j y) q
  have e3 : ∑ m ∈ Finset.Icc 1 (q + 1), (if m < q + 1 then bnd d (m + 1) y else bnd d (q + 1) y) =
      ∑ m ∈ Finset.Icc 1 q, bnd d (m + 1) y + bnd d (q + 1) y := by
    rw [Finset.sum_Icc_succ_top (by omega), ite_eq_right (lt_irrefl _)]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [ite_eq_left (by omega)]
  have e4 := Finset.sum_Icc_succ_top (show 1 ≤ q + 1 by omega) fun j => bnd d j y
  have h1 := bnd_nonneg (d := d) (le_refl 1) y
  have h3 := bnd_nonneg (d := d) (Nat.succ_pos q) y
  rw [e1, e3]
  linarith

/-- **`∑_k ∑_γ |e_k(γ)| ≤ 1`**, over any finite set of frequencies. -/
theorem sum_abs_symE_le {d : ℕ} (hd : 1 ≤ d) (S : Finset (Md d)) :
    ∑ y ∈ S, ∑ k ∈ Finset.range d, |symE d k y| ≤ 1 := by
  calc ∑ y ∈ S, ∑ k ∈ Finset.range d, |symE d k y|
      ≤ ∑ y ∈ S, 4 * ∑ j ∈ Finset.Icc 1 (off d), bnd d j y :=
        Finset.sum_le_sum fun y _ => sum_abs_symE_le_bnd hd y
    _ = 4 * ∑ j ∈ Finset.Icc 1 (off d), ∑ y ∈ S, bnd d j y := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * ∑ j ∈ Finset.Icc 1 (off d), (1 / 2 : ℝ) ^ j / 4 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by norm_num)
        exact sum_bnd_le (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 S
    _ ≤ 1 := by
        rw [← Finset.sum_div, sum_half_pow]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ off d := by positivity
        linarith

end CompactVariation

#print axioms CompactVariation.uklad_model
#print axioms CompactVariation.skale_phi
#print axioms CompactVariation.one_sub_symU_le
#print axioms CompactVariation.mem_F_iff_mem_HH
#print axioms CompactVariation.sum_abs_symE_le
