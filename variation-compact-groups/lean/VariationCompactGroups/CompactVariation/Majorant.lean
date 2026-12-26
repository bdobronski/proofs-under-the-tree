import VariationCompactGroups.CompactVariation.Digit
import VariationCompactGroups.CompactVariation.Maximal
import VariationCompactGroups.CompactVariation.Modulation

/-!
# The majorant `𝒲` (Part I, Lemma 1.2)

Paper: `variation-compact-groups.tex`, Part I, §1, Lemma 1.2, steps "Small `m`" and (iv)
"Averaging".

`CompactVariation.majoranta`: for `2 < r`, `r' < q ≤ 2` there is a constant `C` and, for every `m`,
a map `W` with the properties `CompactVariation.Maj m r q C W`. CONDITIONAL on
`TorusVariation.VariationalCarleson`.

`W a = C₀ (V a + M_s (V a) + M_s a)`, where `V a u = V^r_{0 ≤ M ≤ m}(D_M a(u))`, `s = (r' + q)/2`.

Differences from the paper (in the proof only): in (iv) the average over `v ∈ B(u, R)` is taken in
`ℓ^1` (and then `ℓ^1 ≤ ℓ^s`), not directly in `ℓ^s`; for `m ≤ 16` the constant is explicit (`544`).
-/

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

namespace CompactVariation

namespace Majoranta

variable {m : ℕ} [NeZero m]

/-! ## `r`-variation: finiteness and homogeneity -/

theorem fin_ne_top {r : ℝ} (hr : 1 ≤ r) {M : ℕ} (w : Fin M → ℂ) : TorusVariation.rVar r w ≠ ∞ := by
  have hr0 : 0 < r := by linarith
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ?_)
    (TorusVariation.rVar_le_two_mul hr w)
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.sum_ne_top.2 fun i _ => ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.coe_ne_top)

theorem rVar_mul_le {I : Type*} [LinearOrder I] {r : ℝ} (hr : 0 < r) (c : ℂ) (z : I → ℂ) :
    TorusVariation.rVar r (fun i => c * z i) ≤ ‖c‖ₑ * TorusVariation.rVar r z := by
  refine TorusVariation.rVar_le_of fun u hu n => ?_
  have e : (∑ i ∈ range n, ‖c * z (u (i + 1)) - c * z (u i)‖ₑ ^ r) ^ (1 / r) =
      ‖c‖ₑ * (∑ i ∈ range n, ‖z (u (i + 1)) - z (u i)‖ₑ ^ r) ^ (1 / r) := by
    have h1 : ∀ i, ‖c * z (u (i + 1)) - c * z (u i)‖ₑ ^ r =
        ‖c‖ₑ ^ r * ‖z (u (i + 1)) - z (u i)‖ₑ ^ r := by
      intro i
      rw [← mul_sub, ← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
        ofReal_norm, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    simp only [h1]
    rw [← mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr.ne', ENNReal.rpow_one]
  rw [e]
  exact mul_le_mul' le_rfl (TorusVariation.sum_le_rVar hr z hu n)

theorem rVar_mul_eq {I : Type*} [LinearOrder I] {r : ℝ} (hr : 0 < r) (c : ℂ) (z : I → ℂ) :
    TorusVariation.rVar r (fun i => c * z i) = ‖c‖ₑ * TorusVariation.rVar r z := by
  refine le_antisymm (rVar_mul_le hr c z) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [← ofReal_norm (0 : ℂ), norm_zero, ENNReal.ofReal_zero, zero_mul]
    exact zero_le
  have h := rVar_mul_le hr c⁻¹ fun i => c * z i
  simp only [inv_mul_cancel_left₀ hc] at h
  refine (mul_le_mul' (le_refl ‖c‖ₑ) h).trans_eq ?_
  rw [← mul_assoc, ← ofReal_norm c, ← ofReal_norm c⁻¹, ← ENNReal.ofReal_mul (norm_nonneg _),
    norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), ENNReal.ofReal_one, one_mul]

/-! ## Linearity of `D_M` and `E^b_M` -/

theorem opD_add (M : ℕ) (a a' : ZMod m → ℂ) (u : ZMod m) :
    opD M (a + a') u = opD M a u + opD M a' u := by
  simp only [opD, Pi.add_apply, mul_add, sum_add_distrib]

theorem opD_mul (M : ℕ) (c : ℂ) (a : ZMod m → ℂ) (u : ZMod m) :
    opD M (fun v => c * a v) u = c * opD M a u := by
  simp only [opD, mul_sum]
  exact sum_congr rfl fun t _ => by ring

theorem opD_trans (M : ℕ) (a : ZMod m → ℂ) (t u : ZMod m) :
    opD M (fun v => a (v + t)) u = opD M a (u + t) := by
  unfold opD
  refine sum_congr rfl fun s _ => ?_
  dsimp only
  rw [sub_add_eq_add_sub]

theorem opE_add (b M : ℕ) (a a' : ZMod m → ℂ) (u : ZMod m) :
    opE b M (a + a') u = opE b M a u + opE b M a' u := by
  simp only [opE, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  split_ifs
  · rw [add_zero]
  · rw [Pi.add_apply, mul_add]

/-! ## `V a` -/

/-- `V a u = V^r_{0 ≤ M ≤ m}(D_M a(u))` as a real number. -/
def Vr (r : ℝ) (a : ZMod m → ℂ) (u : ZMod m) : ℝ :=
  (TorusVariation.rVar r fun M : Fin (m + 1) => opD M a u).toReal

theorem Vr_nonneg (r : ℝ) (a : ZMod m → ℂ) (u : ZMod m) : 0 ≤ Vr r a u := ENNReal.toReal_nonneg

theorem ofReal_Vr {r : ℝ} (hr : 1 ≤ r) (a : ZMod m → ℂ) (u : ZMod m) :
    ENNReal.ofReal (Vr r a u) = TorusVariation.rVar r fun M : Fin (m + 1) => opD M a u :=
  ENNReal.ofReal_toReal (fin_ne_top hr _)

theorem Vr_add {r : ℝ} (hr : 1 ≤ r) (a a' : ZMod m → ℂ) (u : ZMod m) :
    Vr r (a + a') u ≤ Vr r a u + Vr r a' u := by
  unfold Vr
  rw [← ENNReal.toReal_add (fin_ne_top hr _) (fin_ne_top hr _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin_ne_top hr _, fin_ne_top hr _⟩) ?_
  simp only [opD_add]
  exact TorusVariation.rVar_add_le hr _ _

theorem Vr_mul {r : ℝ} (hr : 0 < r) (c : ℂ) (a : ZMod m → ℂ) (u : ZMod m) :
    Vr r (fun v => c * a v) u = ‖c‖ * Vr r a u := by
  unfold Vr
  simp only [opD_mul]
  rw [rVar_mul_eq hr, ENNReal.toReal_mul, ← ofReal_norm c,
    ENNReal.toReal_ofReal (norm_nonneg _)]

theorem Vr_trans (r : ℝ) (a : ZMod m → ℂ) (t u : ZMod m) :
    Vr r (fun v => a (v + t)) u = Vr r a (u + t) := by
  simp only [Vr, opD_trans]

/-- Lemma 1.1 in real numbers. -/
theorem cyfra_fin (hVC : TorusVariation.VariationalCarleson) {r q : ℝ} (hr : 2 < r) (hq : r / (r - 1) < q) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (m : ℕ) [NeZero m] (a : ZMod m → ℂ),
      ∑ u, Vr r a u ^ q ≤ c * ∑ u, ‖a u‖ ^ q := by
  obtain ⟨C, hC, H⟩ := cyfra hVC hr hq
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun m _ a => ?_⟩
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hq0 : 0 < q := by
    have : 0 < r / (r - 1) := div_pos hr0 (by linarith)
    linarith
  have h0 : 0 ≤ ∑ u, ‖a u‖ ^ q := sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have e1 : ∀ u, ENNReal.ofReal (‖a u‖ ^ q) = ‖a u‖ₑ ^ q := fun u => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm]
  have e2 : ∀ u, ENNReal.ofReal (Vr r a u ^ q) ≤ (TorusVariation.rVar r fun M : ℕ => opD M a u) ^ q := by
    intro u
    rw [← ENNReal.ofReal_rpow_of_nonneg (Vr_nonneg _ _ _) hq0.le, ofReal_Vr hr1]
    refine ENNReal.rpow_le_rpow ?_ hq0.le
    exact TorusVariation.rVar_comp_le hr0 (φ := fun M : Fin (m + 1) => (M : ℕ)) (fun _ _ h => h)
      (fun M : ℕ => opD M a u)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg h0),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC,
    ENNReal.ofReal_sum_of_nonneg fun u _ => Real.rpow_nonneg (Vr_nonneg _ _ _) _,
    ENNReal.ofReal_sum_of_nonneg fun u _ => Real.rpow_nonneg (norm_nonneg _) _]
  simp only [e1]
  exact (sum_le_sum fun u _ => e2 u).trans (H m a)

/-! ## Averages over balls -/

theorem sum_norm_pow_le {E : Type*} [SeminormedAddCommGroup E] {s : ℝ} (hs : 0 < s)
    (f : ZMod m → E) (u : ZMod m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ v ∈ kula u ρ, ‖f v‖ ^ s ≤ (kula u ρ).card * Ms s f u ^ s := by
  have h := le_Ms hs f u hρ
  have hc : (0 : ℝ) < (kula u ρ).card := by exact_mod_cast card_kula_pos u hρ
  have h0 : 0 ≤ ((kula u ρ).card : ℝ)⁻¹ * ∑ v ∈ kula u ρ, ‖f v‖ ^ s :=
    mul_nonneg (inv_nonneg.2 hc.le) (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h hs.le
  rwa [← Real.rpow_mul h0, one_div_mul_cancel hs.ne', Real.rpow_one, inv_mul_le_iff₀ hc] at h2

theorem srednia_le_pot {ι : Type*} (B : Finset ι) (hB : B.Nonempty) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    {s : ℝ} (hs : 1 ≤ s) :
    (B.card : ℝ)⁻¹ * ∑ i ∈ B, f i ≤ ((B.card : ℝ)⁻¹ * ∑ i ∈ B, f i ^ s) ^ (1 / s) := by
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hs0 : 0 < s := by linarith
  have h := Real.rpow_arith_mean_le_arith_mean_rpow B (fun _ => (B.card : ℝ)⁻¹) f
    (fun _ _ => inv_nonneg.2 hc.le) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
    (fun i _ => hf i) hs
  simp only [← mul_sum] at h
  have h0 : 0 ≤ (B.card : ℝ)⁻¹ * ∑ i ∈ B, f i :=
    mul_nonneg (inv_nonneg.2 hc.le) (sum_nonneg fun i _ => hf i)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h (one_div_nonneg.2 hs0.le)
  rwa [← Real.rpow_mul h0, mul_one_div_cancel hs0.ne', Real.rpow_one] at h2

/-! ## Small `m` -/

theorem male {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hm : m ≤ 16) (b : ℕ) (a : ZMod m → ℂ)
    (u u' : ZMod m) :
    TorusVariation.rVar r (fun M : Fin (m + 1) => opE b M a u') ≤ ENNReal.ofReal (544 * Ms s a u) := by
  have hr0 : 0 < r := by linarith
  have hM0 : 0 ≤ Ms s a u := Ms_nonneg _ _ _
  have hsum : ∑ v, ‖a v‖ ≤ 16 * Ms s a u := by
    have h3 : kula u (m : ℝ) = univ :=
      kula_eq_univ u (Nat.cast_le.2 (Nat.div_le_self _ _))
    have h4 := sum_norm_pow_le one_pos a u (Nat.cast_nonneg m)
    rw [h3] at h4
    simp only [Real.rpow_one, card_univ, ZMod.card] at h4
    refine h4.trans (mul_le_mul ?_ (Ms_exp_mono one_pos hs a u) (Ms_nonneg _ _ _) (by norm_num))
    exact_mod_cast hm
  have hnorm : ∀ M : ℕ, ‖opE b M a u'‖ ≤ 16 * Ms s a u := by
    intro M
    have h1 : ‖opE b M a u'‖ ≤ ∑ t, ‖a (u' - t)‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
      split_ifs
      · rw [norm_zero]
        exact norm_nonneg _
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_kerD_le_one M t)
    have h2 : ∑ t, ‖a (u' - t)‖ = ∑ v, ‖a v‖ :=
      Equiv.sum_comp (Equiv.subLeft u') (fun v => ‖a v‖)
    exact h1.trans (h2.le.trans hsum)
  refine (TorusVariation.rVar_le_two_mul hr _).trans ?_
  obtain ⟨X, hX⟩ : ∃ X : ℝ≥0∞, X = ENNReal.ofReal (16 * Ms s a u) := ⟨_, rfl⟩
  have h6 : ∀ M : Fin (m + 1), ‖opE b M a u'‖ₑ ^ r ≤ X ^ r := fun M => by
    refine ENNReal.rpow_le_rpow ?_ hr0.le
    rw [hX, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm _)
  have h7 : ∑ M : Fin (m + 1), ‖opE b M a u'‖ₑ ^ r ≤ (17 * X) ^ r := by
    refine (sum_le_sum fun M _ => h6 M).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    refine mul_le_mul' ?_ le_rfl
    have h8 : ((m + 1 : ℕ) : ℝ≥0∞) ≤ 17 := by exact_mod_cast (by omega : m + 1 ≤ 17)
    refine h8.trans ?_
    have h9 := ENNReal.rpow_le_rpow_of_exponent_le (x := 17) (by norm_num) hr
    rwa [ENNReal.rpow_one] at h9
  have h10 : (∑ M : Fin (m + 1), ‖opE b M a u'‖ₑ ^ r) ^ (1 / r) ≤ 17 * X := by
    refine (ENNReal.rpow_le_rpow h7 (by positivity)).trans_eq ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  refine (mul_le_mul' le_rfl h10).trans_eq ?_
  rw [hX, ← ENNReal.ofReal_ofNat 17, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-! ## Large `m`: averaging -/

/-- `a 1_{B(u, ρ)}`. -/
def obc (u : ZMod m) (ρ : ℝ) (a : ZMod m → ℂ) : ZMod m → ℂ :=
  fun y => if y ∈ kula u ρ then a y else 0

theorem norm_obc_le (u : ZMod m) (ρ : ℝ) (a : ZMod m → ℂ) (y : ZMod m) :
    ‖obc u ρ a y‖ ≤ ‖a y‖ := by
  unfold obc
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

/-- `E^b_M a(v) = D_M a(v) - D_M a₁(v) + E^b_M a₁(v)`, `a₁ = a 1_{B(u,3R)}`, `|u - v| ≤ R`. -/
theorem rozklad (b M : ℕ) (R : ℝ) (hR : R = m / 2 ^ b) (a : ZMod m → ℂ) (u v : ZMod m)
    (huv : (absZ (u - v) : ℝ) ≤ R) :
    opE b M a v = opD M a v - opD M (obc u (3 * R) a) v + opE b M (obc u (3 * R) a) v := by
  obtain ⟨a2, ha2⟩ : ∃ a2 : ZMod m → ℂ,
      a2 = fun y => if y ∈ kula u (3 * R) then 0 else a y := ⟨_, rfl⟩
  have ea : obc u (3 * R) a + a2 = a := by
    funext y
    rw [Pi.add_apply, ha2]
    unfold obc
    dsimp only
    split_ifs
    · rw [add_zero]
    · rw [zero_add]
  have h2 : opE b M a2 v = opD M a2 v := by
    unfold opE opD
    refine sum_congr rfl fun t _ => ?_
    split_ifs with h
    · have ht : 2 * (absZ t : ℝ) ≤ R := by
        rw [hR]
        exact (Jadra.ciecie_iff b t).1 h
      have hmem : v - t ∈ kula u (3 * R) := by
        rw [mem_kula]
        have h3 := Jadra.absZ_add_le' (u - v) t
        rw [show u - v + t = u - (v - t) by abel] at h3
        have h4 : (0 : ℝ) ≤ absZ t := Nat.cast_nonneg _
        linarith
      have h0 : a2 (v - t) = 0 := by
        rw [ha2]
        exact ite_eq_left hmem
      rw [h0, mul_zero]
    · rfl
  have h3 := opE_add b M (obc u (3 * R) a) a2 v
  have h4 := opD_add M (obc u (3 * R) a) a2 v
  rw [ea] at h3 h4
  rw [h3, h4, h2]
  ring

/-- The term `E^b_M a₁(v)`: by (1.3) after truncating the kernel to `|t| ≤ 4R`. -/
theorem jadro_a1 {r s C3 : ℝ}
    (H3 : ∀ (m : ℕ) [NeZero m] (R K A : ℝ) (v w : ZMod m) (k a : ZMod m → ℂ), 1 / 2 ≤ R → 0 ≤ K →
      0 ≤ A → (∀ t, ‖k t‖ ≤ K * R / max (absZ t : ℝ) R ^ 2) → (absZ (v - w) : ℝ) ≤ 8 * R →
      SredniaLe s A R v a →
      TorusVariation.rVar r (fun M : Fin (m + 1) =>
          ∑ y, k (v - y) * GroupBasis.charZ m (w - y) ((M : ℕ) : ZMod m) * a y) ≤
        ENNReal.ofReal (C3 * K * A))
    (b : ℕ) (R A : ℝ) (hR : R = m / 2 ^ b) (hR2 : 1 / 2 ≤ R) (hA : 0 ≤ A) (hs0 : 0 ≤ s)
    (a : ZMod m → ℂ)
    (u v : ZMod m) (huv : (absZ (u - v) : ℝ) ≤ R) (hsr : SredniaLe s A R v a) :
    TorusVariation.rVar r (fun M : Fin (m + 1) => opE b M (obc u (3 * R) a) v) ≤
      ENNReal.ofReal (C3 * 2 * A) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ZMod m → ℂ,
      k = fun t => if (absZ t : ℝ) ≤ 4 * R then kapB b t else 0 := ⟨_, rfl⟩
  have hkb : ∀ t, ‖k t‖ ≤ 2 * R / max (absZ t : ℝ) R ^ 2 := by
    intro t
    rw [hk]
    dsimp only
    split_ifs with h
    · have h1 := norm_kapB_le b t
      rw [← hR] at h1
      have h2 : max (absZ t : ℝ) R ≤ 4 * R := max_le h (by linarith)
      have h3 : 0 < max (absZ t : ℝ) R := lt_max_of_lt_right hR0
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 := mul_le_mul_of_nonneg_left h2 h3.le
      nlinarith
    · rw [norm_zero]
      positivity
  have e : (fun M : Fin (m + 1) => opE b M (obc u (3 * R) a) v) = fun M : Fin (m + 1) =>
      (∑ y, k (v - y) * GroupBasis.charZ m (v - y) ((M : ℕ) : ZMod m) * obc u (3 * R) a y) +
        -∑ y, k (v - y) * obc u (3 * R) a y := by
    funext M
    rw [opE_eq (Nat.lt_succ_iff.1 M.isLt), ← sub_eq_add_neg, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ kula u (3 * R)
    · have h1 : (absZ (v - y) : ℝ) ≤ 4 * R := by
        rw [mem_kula] at hy
        have h2 := Jadra.absZ_add_le' (v - u) (u - y)
        rw [show v - u + (u - y) = v - y by abel, show v - u = -(u - v) by abel,
          Jadra.absZ_neg] at h2
        linarith
      have ek : k (v - y) = kapB b (v - y) := by
        rw [hk]
        exact ite_eq_left h1
      rw [ek]
      ring
    · have h0 : obc u (3 * R) a y = 0 := ite_eq_right hy
      rw [h0]
      ring
  rw [e, Modulacja.rVar_add_const]
  refine H3 m R 2 A v v k (obc u (3 * R) a) hR2 (by norm_num) hA hkb
    (by rw [sub_self, Jadra.absZ_zero, Nat.cast_zero]; linarith) fun ρ hρ => ?_
  refine le_trans (sum_le_sum fun y _ => ?_) (hsr ρ hρ)
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_obc_le _ _ _ _) hs0

/-- Large `m`: part (iv) of the proof of Lemma 1.2. -/
theorem duze (hVC : TorusVariation.VariationalCarleson) {r s : ℝ} (hr : 2 < r) (hs : r / (r - 1) < s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) [NeZero m] (b : ℕ) (a : ZMod m → ℂ) (u u' : ZMod m), 16 < m →
      2 ^ b ≤ 2 * m → 2 ^ b * absZ (u - u') ≤ 4 * m →
      (TorusVariation.rVar r fun M : Fin (m + 1) => opE b M a u').toReal ≤
        K * (Ms s (Vr r a) u + Ms s a u) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr' : 1 < r / (r - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hs1 : 1 ≤ s := (hr'.trans hs).le
  have hs0 : 0 < s := by linarith
  obtain ⟨C6, hC6, H6⟩ := przesuniecie hr hs
  obtain ⟨C3, hC3, H3⟩ := zanikajace hr hs
  obtain ⟨c, hc, Hc⟩ := cyfra_fin hVC hr hs
  obtain ⟨c6, hc6⟩ : ∃ c6 : ℝ, c6 = C6.toReal := ⟨_, rfl⟩
  have hc60 : 0 ≤ c6 := hc6 ▸ ENNReal.toReal_nonneg
  have eC6 : C6 = ENNReal.ofReal c6 := by rw [hc6, ENNReal.ofReal_toReal hC6]
  refine ⟨c6 * (7 * c + 1 + 10 * C3 + 5),
    mul_nonneg hc60 (by linarith), fun m _ b a u u' hm hb huu => ?_⟩
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, M0 = Ms s a u := ⟨_, rfl⟩
  have hM00 : 0 ≤ M0 := hM0 ▸ Ms_nonneg _ _ _
  rw [← hM0]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = m / 2 ^ b := ⟨_, rfl⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  have hR0 : 0 < R := hR ▸ div_pos hmR h2b
  have hR2 : 1 / 2 ≤ R := by
    have h1 : ((2 : ℝ) ^ b) ≤ 2 * m := by exact_mod_cast hb
    rw [hR, le_div_iff₀ h2b]
    linarith
  have huu' : (absZ (u - u') : ℝ) ≤ 4 * R := by
    have h1 : (2 : ℝ) ^ b * absZ (u - u') ≤ 4 * m := by exact_mod_cast huu
    rw [hR, ← mul_div_assoc, le_div_iff₀ h2b]
    linarith
  obtain ⟨a1, ha1⟩ : ∃ a1 : ZMod m → ℂ, a1 = obc u (3 * R) a := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (TorusVariation.rVar r fun M : Fin (m + 1) => opE b M a u').toReal :=
    ⟨_, rfl⟩
  rw [← hX]
  have key : ∀ v ∈ kula u R, X ≤ c6 * (Vr r a v + Vr r a1 v + (10 * C3 + 5) * M0) := by
    intro v hv
    rw [mem_kula] at hv
    have h1 : (absZ (u' - v) : ℝ) ≤ 5 * R := by
      have h2 := Jadra.absZ_add_le' (u' - u) (u - v)
      rw [show u' - u + (u - v) = u' - v by abel, show u' - u = -(u - u') by abel,
        Jadra.absZ_neg] at h2
      linarith
    have h2 : SredniaLe s (5 * M0) R v a := by
      intro ρ hρ
      have hρ0 : 0 ≤ ρ := by linarith
      have e : (univ.filter fun y : ZMod m => (absZ (y - v) : ℝ) ≤ ρ) = kula v ρ := by
        ext y
        rw [mem_filter, mem_kula, show y - v = -(v - y) by abel, Jadra.absZ_neg]
        simp
      rw [e]
      have hsub : kula v ρ ⊆ kula u (2 * ρ) := by
        intro y hy
        rw [mem_kula] at hy ⊢
        have h3 := Jadra.absZ_add_le' (u - v) (v - y)
        rw [show u - v + (v - y) = u - y by abel] at h3
        linarith
      have hcard : ((kula u (2 * ρ)).card : ℝ) ≤ 5 * (kula v ρ).card := by
        have h3 : (kula u (2 * ρ)).card ≤ (2 * 2 + 1) * (kula v ρ).card :=
          CompactVariation.card_kula_le u v hρ0 2 (le_of_eq (by norm_num))
        exact_mod_cast h3
      have h5 : (5 : ℝ) ≤ 5 ^ s := Real.self_le_rpow_of_one_le (by norm_num) hs1
      calc ∑ y ∈ kula v ρ, ‖a y‖ ^ s ≤ ∑ y ∈ kula u (2 * ρ), ‖a y‖ ^ s :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
        _ ≤ (kula u (2 * ρ)).card * Ms s a u ^ s :=
            sum_norm_pow_le hs0 a u (by linarith)
        _ ≤ (5 * (kula v ρ).card) * M0 ^ s := by
            rw [hM0]
            exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (Ms_nonneg _ _ _) _)
        _ ≤ (5 * M0) ^ s * (kula v ρ).card := by
            rw [Real.mul_rpow (by norm_num) hM00, mul_right_comm]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hM00 _)) (Nat.cast_nonneg _)
    have h3 : TorusVariation.rVar r (fun M : Fin (m + 1) => opE b M a v) ≤
        ENNReal.ofReal (Vr r a v) + ENNReal.ofReal (Vr r a1 v) +
          ENNReal.ofReal (C3 * 2 * (5 * M0)) := by
      have e : (fun M : Fin (m + 1) => opE b M a v) = fun M : Fin (m + 1) =>
          (opD M a v + (-1) * opD M a1 v) + opE b M a1 v := by
        funext M
        rw [rozklad b M R hR a u v hv, ← ha1]
        ring
      rw [e, ofReal_Vr hr1, ofReal_Vr hr1]
      refine (TorusVariation.rVar_add_le hr1 _ _).trans (add_le_add ?_ ?_)
      · refine (TorusVariation.rVar_add_le hr1 _ _).trans (add_le_add le_rfl ?_)
        refine (rVar_mul_le hr0 _ _).trans_eq ?_
        rw [← ofReal_norm, norm_neg, norm_one, ENNReal.ofReal_one, one_mul]
      · rw [ha1]
        exact jadro_a1 H3 b R (5 * M0) hR hR2 (by linarith) hs0.le a u v hv h2
    have h4 := H6 m b (5 * M0) u' v a hm hb (by linarith) (by rw [← hR]; exact h1)
      (by rw [← hR]; exact h2)
    have hV := Vr_nonneg r a v
    have hV1 := Vr_nonneg r a1 v
    have h30 : 0 ≤ C3 * 2 * (5 * M0) := mul_nonneg (by linarith) (by linarith)
    have h5 : TorusVariation.rVar r (fun M : Fin (m + 1) => opE b M a u') ≤
        ENNReal.ofReal (c6 * (Vr r a v + Vr r a1 v + (10 * C3 + 5) * M0)) := by
      refine h4.trans ((mul_le_mul' le_rfl (add_le_add h3 le_rfl)).trans_eq ?_)
      rw [eC6, ← ENNReal.ofReal_add hV hV1, ← ENNReal.ofReal_add (add_nonneg hV hV1) h30,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hV hV1) h30) (by linarith),
        ← ENNReal.ofReal_mul hc60]
      congr 1
      ring
    rw [hX]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hc60 (add_nonneg (add_nonneg hV hV1) (mul_nonneg (by linarith) hM00))) h5
  have hB : (kula u R).Nonempty := kula_nonempty u hR0.le
  have hcard : (0 : ℝ) < (kula u R).card := by exact_mod_cast hB.card_pos
  have havg : X ≤ c6 * (((kula u R).card : ℝ)⁻¹ * ∑ v ∈ kula u R, Vr r a v +
      ((kula u R).card : ℝ)⁻¹ * ∑ v ∈ kula u R, Vr r a1 v + (10 * C3 + 5) * M0) := by
    have h1 := sum_le_sum key
    rw [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_const,
      nsmul_eq_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) hcard
    field_simp
  have hA : ((kula u R).card : ℝ)⁻¹ * ∑ v ∈ kula u R, Vr r a v ≤ Ms s (Vr r a) u := by
    refine (srednia_le_pot _ hB _ (fun v => Vr_nonneg r a v) hs1).trans ?_
    have h := le_Ms hs0 (Vr r a) u hR0.le
    simpa only [Real.norm_of_nonneg (Vr_nonneg _ _ _)] using h
  have hA1 : ((kula u R).card : ℝ)⁻¹ * ∑ v ∈ kula u R, Vr r a1 v ≤ (7 * c + 1) * M0 := by
    refine (srednia_le_pot _ hB _ (fun v => Vr_nonneg r a1 v) hs1).trans ?_
    have h7 : ((kula u (3 * R)).card : ℝ) ≤ 7 * (kula u R).card := by
      have h3 : (kula u (3 * R)).card ≤ (2 * 3 + 1) * (kula u R).card :=
        CompactVariation.card_kula_le u u hR0.le 3 (le_of_eq (by norm_num))
      exact_mod_cast h3
    have ea1 : ∑ v, ‖a1 v‖ ^ s = ∑ v ∈ kula u (3 * R), ‖a v‖ ^ s := by
      have e : ∀ v, ‖a1 v‖ ^ s = if v ∈ kula u (3 * R) then ‖a v‖ ^ s else 0 := by
        intro v
        rw [ha1]
        unfold obc
        split_ifs
        · rfl
        · rw [norm_zero, Real.zero_rpow hs0.ne']
      rw [sum_congr rfl fun v _ => e v, sum_ite_mem, univ_inter]
    have h8 : ∑ v ∈ kula u R, Vr r a1 v ^ s ≤ (kula u R).card * ((7 * c + 1) * M0 ^ s) := by
      have hMs : 0 ≤ M0 ^ s := Real.rpow_nonneg hM00 _
      calc ∑ v ∈ kula u R, Vr r a1 v ^ s ≤ ∑ v, Vr r a1 v ^ s :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _)
              fun _ _ _ => Real.rpow_nonneg (Vr_nonneg _ _ _) _
        _ ≤ c * ∑ v, ‖a1 v‖ ^ s := Hc m a1
        _ ≤ c * ((7 * (kula u R).card) * M0 ^ s) := by
            refine mul_le_mul_of_nonneg_left ?_ hc
            rw [ea1]
            refine (sum_norm_pow_le hs0 a u (by linarith)).trans ?_
            rw [← hM0]
            exact mul_le_mul_of_nonneg_right h7 hMs
        _ ≤ (kula u R).card * ((7 * c + 1) * M0 ^ s) := by
            have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (kula u R).card) hMs
            nlinarith
    have h9 : ((kula u R).card : ℝ)⁻¹ * ∑ v ∈ kula u R, Vr r a1 v ^ s ≤ (7 * c + 1) * M0 ^ s := by
      rw [inv_mul_le_iff₀ hcard]
      exact h8
    have h10 : 0 ≤ ((kula u R).card : ℝ)⁻¹ * ∑ v ∈ kula u R, Vr r a1 v ^ s :=
      mul_nonneg (inv_nonneg.2 hcard.le)
        (sum_nonneg fun _ _ => Real.rpow_nonneg (Vr_nonneg _ _ _) _)
    refine (Real.rpow_le_rpow h10 h9 (one_div_nonneg.2 hs0.le)).trans ?_
    rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hM00 _), ← Real.rpow_mul hM00,
      mul_one_div_cancel hs0.ne', Real.rpow_one]
    refine mul_le_mul_of_nonneg_right ?_ hM00
    have h11 := Real.rpow_le_rpow_of_exponent_le (x := 7 * c + 1) (by linarith)
      ((div_le_one hs0).2 hs1)
    rwa [Real.rpow_one] at h11
  have hMsV : 0 ≤ Ms s (Vr r a) u := Ms_nonneg _ _ _
  refine havg.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc60
  have h12 := mul_nonneg hc hMsV
  have h13 := mul_nonneg hC3 hMsV
  nlinarith

/-! ## The majorant -/

/-- `W a = C₀ (V a + M_s (V a) + M_s a)`. -/
def Wm (r s C0 : ℝ) (a : ZMod m → ℂ) (u : ZMod m) : ℝ :=
  C0 * (Vr r a u + Ms s (Vr r a) u + Ms s a u)

theorem Wm_nonneg {r s C0 : ℝ} (hC0 : 0 ≤ C0) (a : ZMod m → ℂ) (u : ZMod m) :
    0 ≤ Wm r s C0 a u :=
  mul_nonneg hC0 (add_nonneg (add_nonneg (Vr_nonneg _ _ _) (Ms_nonneg _ _ _)) (Ms_nonneg _ _ _))

theorem suma3 {x y z p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : 0 ≤ p) :
    (x + y + z) ^ p ≤ 3 ^ p * (x ^ p + y ^ p + z ^ p) := by
  have h : ∀ w : ℝ, 0 ≤ w → x ≤ w → y ≤ w → z ≤ w →
      w ^ p ≤ x ^ p + y ^ p + z ^ p → (x + y + z) ^ p ≤ 3 ^ p * (x ^ p + y ^ p + z ^ p) := by
    intro w hw h1 h2 h3 h4
    have h5 : (x + y + z) ^ p ≤ (3 * w) ^ p :=
      Real.rpow_le_rpow (by linarith) (by linarith) hp
    rw [Real.mul_rpow (by norm_num) hw] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (by norm_num) _))
  have px := Real.rpow_nonneg hx p
  have py := Real.rpow_nonneg hy p
  have pz := Real.rpow_nonneg hz p
  rcases le_total x y with hxy | hxy
  · rcases le_total y z with hyz | hyz
    · exact h z hz (hxy.trans hyz) hyz le_rfl (by linarith)
    · exact h y hy hxy le_rfl hyz (by linarith)
  · rcases le_total x z with hxz | hxz
    · exact h z hz hxz (hxy.trans hxz) le_rfl (by linarith)
    · exact h x hx le_rfl hxy hxz (by linarith)

/-- Property (1) of Lemma 1.2. -/
theorem ogr (hVC : TorusVariation.VariationalCarleson) {r s p C0 : ℝ} (hr : 2 < r) (hs : r / (r - 1) < s)
    (hsp : s < p) (hC0 : 0 ≤ C0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) [NeZero m] (a : ZMod m → ℂ),
      ∑ u, Wm r s C0 a u ^ p ≤ K * ∑ u, ‖a u‖ ^ p := by
  have hr' : 1 < r / (r - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hs0 : 0 < s := by linarith
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨c, hc, Hc⟩ := cyfra_fin hVC hr (hs.trans hsp)
  obtain ⟨h, hh, Hh⟩ := HL hs0 hsp
  have h3 : (0 : ℝ) ≤ C0 ^ p * 3 ^ p :=
    mul_nonneg (Real.rpow_nonneg hC0 _) (Real.rpow_nonneg (by norm_num) _)
  have hK : 0 ≤ c + h * c + h := add_nonneg (add_nonneg hc (mul_nonneg hh hc)) hh
  refine ⟨C0 ^ p * 3 ^ p * (c + h * c + h), mul_nonneg h3 hK, fun m _ a => ?_⟩
  have h1 : ∀ u, Wm r s C0 a u ^ p ≤ C0 ^ p * 3 ^ p *
      (Vr r a u ^ p + Ms s (Vr r a) u ^ p + Ms s a u ^ p) := by
    intro u
    have hV := Vr_nonneg r a u
    have hMV : 0 ≤ Ms s (Vr r a) u := Ms_nonneg _ _ _
    have hMa : 0 ≤ Ms s a u := Ms_nonneg _ _ _
    rw [Wm, Real.mul_rpow hC0 (add_nonneg (add_nonneg hV hMV) hMa), mul_assoc]
    exact mul_le_mul_of_nonneg_left (suma3 hV hMV hMa hp0) (Real.rpow_nonneg hC0 _)
  refine (sum_le_sum fun u _ => h1 u).trans ?_
  rw [← mul_sum, mul_assoc (C0 ^ p * 3 ^ p)]
  refine mul_le_mul_of_nonneg_left ?_ h3
  rw [sum_add_distrib, sum_add_distrib, add_mul, add_mul]
  have hA := Hc m a
  have hB : ∑ u, Ms s (Vr r a) u ^ p ≤ h * c * ∑ u, ‖a u‖ ^ p := by
    have h2 := Hh m (Vr r a)
    simp only [Real.norm_of_nonneg (Vr_nonneg _ _ _)] at h2
    rw [mul_assoc]
    exact h2.trans (mul_le_mul_of_nonneg_left hA hh)
  exact add_le_add (add_le_add hA hB) (Hh m a)

end Majoranta

open Majoranta

/-- **Lemma 1.2** (Part I, §1): existence of the majorant `𝒲`. CONDITIONAL on
`TorusVariation.VariationalCarleson`. -/
theorem majoranta (hVC : TorusVariation.VariationalCarleson) {r q : ℝ} (hr : 2 < r) (hq : r / (r - 1) < q)
    (hq2 : q ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) [NeZero m], ∃ W, Maj m r q C W := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr' : 1 < r / (r - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (r / (r - 1) + q) / 2 := ⟨_, rfl⟩
  have hs : r / (r - 1) < s := by linarith
  have hsq : s < q := by linarith
  have hs2 : s < 2 := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨K, hK, HK⟩ := duze hVC hr hs
  obtain ⟨C0, hC0def⟩ : ∃ C0 : ℝ, C0 = 545 + K := ⟨_, rfl⟩
  have hC0 : 0 ≤ C0 := by linarith
  have hC01 : 1 ≤ C0 := by linarith
  obtain ⟨Kq, hKq, Hq⟩ := ogr (p := q) hVC hr hs hsq hC0
  obtain ⟨K2, hK2, H2⟩ := ogr (p := 2) hVC hr hs hs2 hC0
  refine ⟨1 + Kq + K2, by linarith, fun m _ => ⟨Wm r s C0, ?_⟩⟩
  have hbd2 : ∀ a : ZMod m → ℂ, ∑ u, Wm r s C0 a u ^ 2 ≤ K2 * ∑ u, ‖a u‖ ^ 2 := fun a => by
    have h := H2 m a
    simpa only [Real.rpow_two] using h
  have htrans : ∀ (a : ZMod m → ℂ) (t u : ZMod m),
      Wm r s C0 (fun v => a (v + t)) u = Wm r s C0 a (u + t) := by
    intro a t u
    have e : Vr r (fun v => a (v + t)) = fun v => Vr r a (v + t) :=
      funext fun v => Vr_trans r a t v
    unfold Wm
    rw [Vr_trans, e, Ms_shift s (Vr r a) t u, Ms_shift s a t u]
  have hsmul : ∀ (c : ℂ) (a : ZMod m → ℂ) (u : ZMod m),
      Wm r s C0 (c • a) u = ‖c‖ * Wm r s C0 a u := by
    intro c a u
    have e0 : (c • a) = fun v => c * a v := rfl
    have e : Vr r (c • a) = fun v => ‖c‖ • Vr r a v := by
      funext v
      rw [e0, Vr_mul hr0, smul_eq_mul]
    have e1 : Ms s (c • a) u = ‖c‖ * Ms s a u := Ms_smul hs0 c a u
    have e2 : Ms s (fun v => ‖c‖ • Vr r a v) u = ‖c‖ * Ms s (Vr r a) u := by
      rw [Ms_smul hs0 ‖c‖ (Vr r a) u, norm_norm]
    unfold Wm
    rw [e, e1, e2]
    dsimp only
    rw [smul_eq_mul]
    ring
  refine
    { nonneg := Wm_nonneg hC0
      bd := fun a => (Hq m a).trans (mul_le_mul_of_nonneg_right (by linarith)
        (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
      bd2 := fun a => (hbd2 a).trans (mul_le_mul_of_nonneg_right (by linarith)
        (sum_nonneg fun _ _ => sq_nonneg _))
      D := ?_, E := ?_, add := ?_, smul := hsmul, trans := htrans, char := ?_ }
  · intro a u
    rw [← ofReal_Vr hr1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hV := Vr_nonneg r a u
    have h1 : 0 ≤ Ms s (Vr r a) u := Ms_nonneg _ _ _
    have h2 : 0 ≤ Ms s a u := Ms_nonneg _ _ _
    refine le_trans ?_ (le_mul_of_one_le_left (add_nonneg (add_nonneg hV h1) h2) hC01)
    linarith
  · intro a b u u' hb huu
    have hV := Vr_nonneg r a u
    have h1 : 0 ≤ Ms s (Vr r a) u := Ms_nonneg _ _ _
    have h2 : 0 ≤ Ms s a u := Ms_nonneg _ _ _
    have hsum := add_nonneg (add_nonneg hV h1) h2
    rcases le_or_gt m 16 with hm | hm
    · refine (male hr1 hs1 hm b a u u').trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul (by linarith) (by linarith) h2 hC0
    · rw [← ENNReal.ofReal_toReal (fin_ne_top hr1 fun M : Fin (m + 1) => opE b M a u')]
      refine ENNReal.ofReal_le_ofReal ((HK m b a u u' hm hb huu).trans ?_)
      exact mul_le_mul (by linarith) (by linarith) (add_nonneg h1 h2) hC0
  · intro a a' u
    have e : ∀ v, ‖Vr r (a + a') v‖ ≤ ‖Vr r a v + Vr r a' v‖ := fun v => by
      rw [Real.norm_of_nonneg (Vr_nonneg _ _ _),
        Real.norm_of_nonneg (add_nonneg (Vr_nonneg _ _ _) (Vr_nonneg _ _ _))]
      exact Vr_add hr1 a a' v
    have h1 : Ms s (Vr r (a + a')) u ≤ Ms s (Vr r a) u + Ms s (Vr r a') u :=
      (Ms_mono hs0 e u).trans (Ms_add_le hs1 (Vr r a) (Vr r a') u)
    have h2 : Ms s (a + a') u ≤ Ms s a u + Ms s a' u := Ms_add_le hs1 a a' u
    have h3 := Vr_add hr1 a a' u
    unfold Wm
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hC0
  · intro k u
    have hconst : ∀ v, Wm r s C0 (GroupBasis.charZ m k) v = Wm r s C0 (GroupBasis.charZ m k) u := by
      intro v
      have h := htrans (GroupBasis.charZ m k) (v - u) u
      rw [show u + (v - u) = v by abel] at h
      have e : (fun w => GroupBasis.charZ m k (w + (v - u))) =
          GroupBasis.charZ m k (v - u) • GroupBasis.charZ m k := by
        funext w
        rw [Pi.smul_apply, smul_eq_mul, Jadra.charZ_add_right, mul_comm]
      rw [← h, e, hsmul, Jadra.norm_charZ, one_mul]
    have h := hbd2 (GroupBasis.charZ m k)
    rw [sum_congr rfl fun v _ => by rw [hconst v]] at h
    simp only [Jadra.norm_charZ, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      mul_one] at h
    have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    have h1 : Wm r s C0 (GroupBasis.charZ m k) u ^ 2 ≤ K2 := by
      rw [mul_comm K2] at h
      exact le_of_mul_le_mul_left h hm
    refine (pow_le_pow_iff_left₀ (Wm_nonneg hC0 _ _) (by linarith) two_ne_zero).1 (h1.trans ?_)
    have h2 : (1 : ℝ) ≤ 1 + Kq + K2 := by linarith
    exact (by linarith : K2 ≤ 1 + Kq + K2).trans (le_self_pow₀ h2 two_ne_zero)

end CompactVariation

#print axioms CompactVariation.majoranta
