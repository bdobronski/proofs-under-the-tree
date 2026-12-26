import VariationCompactGroups.CompactVariation.Interface
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Positive part: the kernels of a single digit

Reference: `variation-compact-groups.tex`, Part I, §1, proof of Lemma 1.2: (1.1), (1.2), (1.3).
Everything is UNCONDITIONAL.

* `CompactVariation.roznica_jadra`: (1.1), with the constant `256`;
* `CompactVariation.krotki`: (1.2) combined with Hölder's inequality, with `ℓ^s`, `s > r'`;
* `CompactVariation.zanikajace`: (1.3), with averages in `ℓ^s`, `s > r'` (hypothesis `SredniaLe`,
  no supremum);
* `CompactVariation.kerD_eq_kap`, `CompactVariation.opE_eq`, `CompactVariation.norm_kapB_le`,
  `CompactVariation.norm_kerD_le_one`: facts about the kernel needed in Lemma 1.2.

Difference in the proof: in (1.2), instead of Bernstein's inequality in `L^r` and the
Hausdorff–Young inequality we use only `V^2` (Plancherel on `[0,1]`), the bound for `V^∞` by the
sum of moduli, and the decomposition of `g` into layers `|g| ~ 2^j λ`.
-/

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate Real

noncomputable section

namespace CompactVariation

/-- `κ(t) = 1 / (m (e(t/m) - 1))`, `κ(0) = 0`. -/
def kap {m : ℕ} [NeZero m] (t : ZMod m) : ℂ := ((m : ℂ) * (GroupBasis.charZ m t 1 - 1))⁻¹

/-- `κ^b = κ (1 - χ_b)` with the sharp cut-off. -/
def kapB {m : ℕ} [NeZero m] (b : ℕ) (t : ZMod m) : ℂ :=
  if 2 ^ (b + 1) * absZ t ≤ m then 0 else kap t

/-- The averages `⟨|a|^s⟩_{B(v,ρ)}`, `ρ ≥ R`, are `≤ A^s` (counting measure). -/
def SredniaLe {m : ℕ} [NeZero m] (s A R : ℝ) (v : ZMod m) (a : ZMod m → ℂ) : Prop :=
  ∀ ρ : ℝ, R ≤ ρ →
    ∑ y ∈ univ.filter (fun y => (absZ (y - v) : ℝ) ≤ ρ), ‖a y‖ ^ s ≤
      A ^ s * (univ.filter fun y : ZMod m => (absZ (y - v) : ℝ) ≤ ρ).card

namespace Jadra

variable {m : ℕ} [NeZero m]

/-! ## Distance from zero in `ℤ/m` -/

theorem absZ_zero : absZ (0 : ZMod m) = 0 := by simp [absZ]

theorem absZ_neg (t : ZMod m) : absZ (-t) = absZ t := ZMod.natAbs_valMinAbs_neg t

theorem absZ_add_le (a b : ZMod m) : absZ (a + b) ≤ absZ a + absZ b :=
  (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

theorem absZ_add_le' (a b : ZMod m) : (absZ (a + b) : ℝ) ≤ absZ a + absZ b := by
  exact_mod_cast absZ_add_le a b

theorem two_mul_absZ_le (t : ZMod m) : 2 * absZ t ≤ m := by
  have := ZMod.natAbs_valMinAbs_le t
  unfold absZ
  omega

theorem abs_valMinAbs (t : ZMod m) : |(t.valMinAbs : ℝ)| = absZ t := by
  rw [absZ, Nat.cast_natAbs, Int.cast_abs]

theorem absZ_pos {t : ZMod m} (ht : t ≠ 0) : (0 : ℝ) < absZ t := by
  have : absZ t ≠ 0 := by simpa [absZ] using ht
  exact_mod_cast Nat.pos_of_ne_zero this

theorem card_kula_le (v : ZMod m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((univ.filter fun y : ZMod m => (absZ (y - v) : ℝ) ≤ ρ).card : ℝ) ≤ 2 * ρ + 1 := by
  have h : (univ.filter fun y : ZMod m => (absZ (y - v) : ℝ) ≤ ρ).card ≤
      (Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊).card := by
    refine card_le_card_of_injOn (fun y => (y - v).valMinAbs) (fun y hy => ?_)
      (fun y _ z _ h => ?_)
    · have h1 : (absZ (y - v) : ℝ) ≤ ρ := (mem_filter.1 hy).2
      have h2 : absZ (y - v) ≤ ⌊ρ⌋₊ := Nat.le_floor h1
      unfold absZ at h2
      rw [mem_coe, mem_Icc]
      dsimp only
      omega
    · have := congrArg (fun k : ℤ => (k : ZMod m)) h
      simpa using this
  rw [Int.card_Icc] at h
  have e : ((⌊ρ⌋₊ : ℤ) + 1 - -(⌊ρ⌋₊ : ℤ)).toNat = 2 * ⌊ρ⌋₊ + 1 := by omega
  rw [e] at h
  have h1 := Nat.floor_le hρ
  have h2 : ((univ.filter fun y : ZMod m => (absZ (y - v) : ℝ) ≤ ρ).card : ℝ) ≤
      2 * (⌊ρ⌋₊ : ℝ) + 1 := by exact_mod_cast h
  linarith

/-! ## Characters of `ℤ/m` -/

theorem norm_charZ (φ x : ZMod m) : ‖GroupBasis.charZ m φ x‖ = 1 := Circle.norm_coe _

theorem charZ_comm (a b : ZMod m) : GroupBasis.charZ m a b = GroupBasis.charZ m b a := by
  rw [GroupBasis.charZ, GroupBasis.charZ, mul_comm]

theorem charZ_add_right (t x y : ZMod m) :
    GroupBasis.charZ m t (x + y) = GroupBasis.charZ m t x * GroupBasis.charZ m t y := by
  simp only [GroupBasis.charZ, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem charZ_add_left (x y t : ZMod m) :
    GroupBasis.charZ m (x + y) t = GroupBasis.charZ m x t * GroupBasis.charZ m y t := by
  rw [charZ_comm, charZ_add_right, charZ_comm t x, charZ_comm t y]

theorem charZ_zero_right (t : ZMod m) : GroupBasis.charZ m t 0 = 1 := by simp [GroupBasis.charZ]

theorem charZ_natCast (t : ZMod m) (j : ℕ) :
    GroupBasis.charZ m t (j : ZMod m) = GroupBasis.charZ m t 1 ^ j := by
  induction j with
  | zero => simp [charZ_zero_right]
  | succ j ih => rw [Nat.cast_succ, charZ_add_right, ih, pow_succ]

theorem charZ_intCast (h j : ℤ) : GroupBasis.charZ m (h : ZMod m) (j : ZMod m) =
    Complex.exp (Complex.I * ((2 * π * ((h : ℝ) * j) / m : ℝ) : ℂ)) := by
  rw [GroupBasis.charZ, ← Int.cast_mul, ZMod.toCircle_intCast]
  congr 1
  push_cast
  ring

theorem norm_charZ_sub_one_le (h j : ℤ) :
    ‖GroupBasis.charZ m (h : ZMod m) (j : ZMod m) - 1‖ ≤ 2 * π * |(h : ℝ)| * |(j : ℝ)| / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  rw [charZ_intCast, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)).trans (le_of_eq ?_)
  rw [abs_div, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hm, abs_two,
    abs_of_pos Real.pi_pos]
  ring

theorem le_norm_charZ_sub_one (t : ZMod m) :
    4 * (absZ t : ℝ) / m ≤ ‖GroupBasis.charZ m t 1 - 1‖ := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have e : GroupBasis.charZ m t 1 =
      Complex.exp (Complex.I * ((2 * π * (t.valMinAbs : ℝ) / m : ℝ) : ℂ)) := by
    have := charZ_intCast (m := m) t.valMinAbs 1
    rw [ZMod.coe_valMinAbs, Int.cast_one, Int.cast_one, mul_one] at this
    exact this
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have h2 : 2 * (absZ t : ℝ) ≤ m := by exact_mod_cast two_mul_absZ_le t
  have hx : |2 * π * (t.valMinAbs : ℝ) / m / 2| = π * absZ t / m := by
    rw [show 2 * π * (t.valMinAbs : ℝ) / m / 2 = π / m * t.valMinAbs by ring, abs_mul,
      abs_valMinAbs, abs_of_pos (div_pos Real.pi_pos hm)]
    ring
  have h3 : π * absZ t / m ≤ π / 2 := by
    rw [div_le_iff₀ hm]
    nlinarith [Real.pi_pos]
  have h4 := Real.mul_abs_le_abs_sin (x := 2 * π * (t.valMinAbs : ℝ) / m / 2)
    (by rw [hx]; exact h3)
  rw [hx] at h4
  have h5 : 2 / π * (π * absZ t / m) = 2 * absZ t / m := by
    have := Real.pi_ne_zero
    field_simp
  rw [h5] at h4
  calc 4 * (absZ t : ℝ) / m = 2 * (2 * absZ t / m) := by ring
    _ ≤ _ := by linarith

/-! ## The kernel `κ` -/

theorem norm_kap_le {t : ZMod m} (ht : t ≠ 0) : ‖kap t‖ ≤ 1 / (4 * absZ t) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have h1 := absZ_pos ht
  have h2 := le_norm_charZ_sub_one t
  have h3 : 4 * (absZ t : ℝ) ≤ ‖(m : ℂ) * (GroupBasis.charZ m t 1 - 1)‖ := by
    rw [norm_mul, Complex.norm_natCast]
    rw [div_le_iff₀ hm] at h2
    linarith
  rw [kap, norm_inv, one_div]
  exact inv_anti₀ (by positivity) h3

theorem charZ_one_ne_one {t : ZMod m} (ht : t ≠ 0) : GroupBasis.charZ m t 1 - 1 ≠ 0 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have h1 := absZ_pos ht
  have h2 := le_norm_charZ_sub_one t
  intro h
  rw [h, norm_zero] at h2
  have : 0 < 4 * (absZ t : ℝ) / m := by positivity
  linarith

theorem ciecie_iff (b : ℕ) (t : ZMod m) :
    2 ^ (b + 1) * absZ t ≤ m ↔ 2 * (absZ t : ℝ) ≤ m / 2 ^ b := by
  rw [le_div_iff₀ (by positivity), ← Nat.cast_le (α := ℝ)]
  push_cast
  rw [pow_succ]
  constructor <;> intro h <;> linarith

end Jadra

open Jadra

theorem norm_kapB_le {m : ℕ} [NeZero m] (b : ℕ) (t : ZMod m) :
    ‖kapB b t‖ ≤ 1 / (2 * max (absZ t : ℝ) (m / 2 ^ b)) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hR : (0 : ℝ) < m / 2 ^ b := by positivity
  rw [kapB]
  split_ifs with h
  · rw [norm_zero]
    positivity
  · rw [ciecie_iff, not_le] at h
    have h1 : (0 : ℝ) < absZ t := by linarith
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [absZ_zero, Nat.cast_zero] at h1
      exact lt_irrefl _ h1
    refine (norm_kap_le ht0).trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    have := max_le (show (absZ t : ℝ) ≤ 2 * absZ t by linarith) h.le
    linarith

/-- **(1.1)**, with the constant `256`; `R = m 2^{-b}`. -/
theorem roznica_jadra (m : ℕ) [NeZero m] (b : ℕ) (t h : ZMod m)
    (hh : (absZ h : ℝ) ≤ 8 * (m / 2 ^ b)) :
    ‖kapB b (t + h) - kapB b t‖ ≤ 256 * (m / 2 ^ b) / max (absZ t : ℝ) (m / 2 ^ b) ^ 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hR : (0 : ℝ) < m / 2 ^ b := by positivity
  have hb1 := norm_kapB_le b (t + h)
  have hb2 := norm_kapB_le b t
  have hcut : ∀ x : ZMod m, (m : ℝ) / 2 ^ b < 2 * absZ x → kapB b x = kap x := by
    intro x hx
    rw [kapB, ite_eq_right]
    rw [ciecie_iff, not_le]
    exact hx
  by_cases hc : (absZ t : ℝ) < 16 * (m / 2 ^ b)
  · have h1 : ∀ x : ZMod m, 1 / (2 * max (absZ x : ℝ) (m / 2 ^ b)) ≤
        1 / (2 * (m / 2 ^ b)) := fun x =>
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (hb1.trans (h1 _)) (hb2.trans (h1 _))).trans ?_
    have h2 : max (absZ t : ℝ) (m / 2 ^ b) ≤ 16 * (m / 2 ^ b) := max_le hc.le (by linarith)
    have h3 : 0 < max (absZ t : ℝ) (m / 2 ^ b) := lt_max_of_lt_right hR
    generalize (m : ℝ) / 2 ^ b = R at *
    have e : 1 / (2 * R) + 1 / (2 * R) = 1 / R := by
      field_simp
      norm_num
    rw [e, le_div_iff₀ (by positivity)]
    calc 1 / R * max (absZ t : ℝ) R ^ 2 ≤ 1 / R * (16 * R) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3.le h2 2) (by positivity)
      _ = 256 * R := by
          field_simp
          ring
  · rw [not_lt] at hc
    have htri : (absZ t : ℝ) ≤ absZ (t + h) + absZ h := by
      have := absZ_add_le' (t + h) (-h)
      rwa [add_neg_cancel_right, absZ_neg] at this
    have hth : (absZ t : ℝ) / 2 ≤ absZ (t + h) := by linarith
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [absZ_zero, Nat.cast_zero] at hc
      linarith
    have hth0 : t + h ≠ 0 := by
      intro e
      rw [e, absZ_zero, Nat.cast_zero] at hth
      linarith
    have hT := absZ_pos ht0
    rw [hcut _ (by linarith), hcut _ (by linarith), max_eq_left (by linarith)]
    have hX := charZ_one_ne_one hth0
    have hY := charZ_one_ne_one ht0
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    rw [kap, kap, inv_sub_inv (mul_ne_zero hmC hX) (mul_ne_zero hmC hY), norm_div, norm_mul
      ((m : ℂ) * (GroupBasis.charZ m (t + h) 1 - 1))]
    have hnum : ‖(m : ℂ) * (GroupBasis.charZ m t 1 - 1) - (m : ℂ) * (GroupBasis.charZ m (t + h) 1 - 1)‖ ≤
        2 * π * (8 * (m / 2 ^ b)) := by
      have e : (m : ℂ) * (GroupBasis.charZ m t 1 - 1) - (m : ℂ) * (GroupBasis.charZ m (t + h) 1 - 1) =
          -((m : ℂ) * (GroupBasis.charZ m t 1 * (GroupBasis.charZ m h 1 - 1))) := by
        rw [charZ_add_left]
        ring
      rw [e, norm_neg, norm_mul, norm_mul, Complex.norm_natCast, norm_charZ, one_mul]
      have h1 := norm_charZ_sub_one_le (m := m) h.valMinAbs 1
      rw [ZMod.coe_valMinAbs, Int.cast_one, abs_valMinAbs, Int.cast_one, abs_one, mul_one] at h1
      calc (m : ℝ) * ‖GroupBasis.charZ m h 1 - 1‖ ≤ m * (2 * π * absZ h / m) :=
            mul_le_mul_of_nonneg_left h1 hm.le
        _ = 2 * π * absZ h := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    have hden : ∀ x : ZMod m, 4 * (absZ x : ℝ) ≤ ‖(m : ℂ) * (GroupBasis.charZ m x 1 - 1)‖ := by
      intro x
      have h2 := le_norm_charZ_sub_one x
      rw [div_le_iff₀ hm] at h2
      rw [norm_mul, Complex.norm_natCast]
      linarith
    have hden2 : (4 * ((absZ t : ℝ) / 2)) * (4 * absZ t) ≤
        ‖(m : ℂ) * (GroupBasis.charZ m (t + h) 1 - 1)‖ * ‖(m : ℂ) * (GroupBasis.charZ m t 1 - 1)‖ :=
      mul_le_mul ((mul_le_mul_of_nonneg_left hth (by norm_num)).trans (hden _)) (hden t)
        (by positivity) (norm_nonneg _)
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden2).trans ?_
    generalize (m : ℝ) / 2 ^ b = R at *
    generalize (absZ t : ℝ) = T at *
    have e : 2 * π * (8 * R) / (4 * (T / 2) * (4 * T)) = 2 * π * R / T ^ 2 := by
      field_simp
      ring
    rw [e]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hR.le) (by positivity)
    linarith [Real.pi_lt_d2]

/-- `D_M(t) = κ(t) (e(Mt/m) - 1)` for `t ≠ 0`, `M ≤ m`. -/
theorem kerD_eq_kap {m : ℕ} [NeZero m] {M : ℕ} (hM : M ≤ m) {t : ZMod m} (ht : t ≠ 0) :
    kerD m M t = kap t * (GroupBasis.charZ m t (M : ZMod m) - 1) := by
  have e : (univ.filter fun s : ZMod m => s.val < M) =
      (range M).image fun j : ℕ => (j : ZMod m) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro h
      exact ⟨s.val, h, ZMod.natCast_zmod_val s⟩
    · rintro ⟨j, hj, rfl⟩
      rwa [ZMod.val_natCast_of_lt (hj.trans_le hM)]
  have hx : GroupBasis.charZ m t 1 ≠ 1 := sub_ne_zero.1 (charZ_one_ne_one ht)
  have hinj : ∀ i ∈ range M, ∀ j ∈ range M, (i : ZMod m) = (j : ZMod m) → i = j := by
    intro i hi j hj h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ((mem_range.1 hi).trans_le hM),
      ZMod.val_natCast_of_lt ((mem_range.1 hj).trans_le hM)] at this
  have hsum : ∑ s ∈ univ.filter (fun s : ZMod m => s.val < M), GroupBasis.charZ m s t =
      ∑ j ∈ range M, GroupBasis.charZ m t 1 ^ j := by
    rw [e, sum_image hinj]
    exact sum_congr rfl fun j _ => by rw [charZ_comm, charZ_natCast]
  rw [kerD, hsum, geom_sum_eq hx, charZ_natCast t M, kap, mul_inv]
  ring

theorem norm_kerD_le_one {m : ℕ} [NeZero m] (M : ℕ) (t : ZMod m) : ‖kerD m M t‖ ≤ 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  rw [kerD, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hm, mul_one]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_charZ, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_filter_le _ _).trans_eq (by rw [card_univ, ZMod.card])

/-- `E^b_M a(u) = G_u(M) - G_u(0)`, where `G_u(M) = ∑_y κ^b(u-y) e(M(u-y)/m) a(y)`. -/
theorem opE_eq {m : ℕ} [NeZero m] {b M : ℕ} (hM : M ≤ m) (a : ZMod m → ℂ) (u : ZMod m) :
    opE b M a u =
      ∑ y, kapB b (u - y) * (GroupBasis.charZ m (u - y) (M : ZMod m) - 1) * a y := by
  have e : ∀ t : ZMod m, (if 2 ^ (b + 1) * absZ t ≤ m then 0 else kerD m M t * a (u - t)) =
      kapB b t * (GroupBasis.charZ m t (M : ZMod m) - 1) * a (u - t) := by
    intro t
    rw [kapB]
    split_ifs with h
    · rw [zero_mul, zero_mul]
    · have ht : t ≠ 0 := by
        rintro rfl
        apply h
        rw [absZ_zero, mul_zero]
        exact Nat.zero_le _
      rw [kerD_eq_kap hM ht]
  rw [opE, sum_congr rfl fun t _ => e t]
  refine Fintype.sum_equiv (Equiv.subLeft u) _ _ fun t => ?_
  simp [Equiv.subLeft_apply, sub_sub_cancel]

namespace Jadra

variable {m : ℕ} [NeZero m]

/-! ## Plancherel on `[0,1]` and quadratic variation -/

def cz (t : ZMod m) : ℂ := ((2 * π * t.valMinAbs : ℝ) : ℂ) * Complex.I

def wiel (g : ZMod m → ℂ) (α : ℝ) : ℂ := ∑ t, g t * Complex.exp (cz t * α)

theorem wiel_deriv (g : ZMod m → ℂ) (α : ℝ) :
    HasDerivAt (wiel g) (wiel (fun t => g t * cz t) α) α := by
  unfold wiel
  refine HasDerivAt.fun_sum fun t _ => ?_
  have h : HasDerivAt (fun x : ℝ => cz t * (x : ℂ)) (cz t) α := by
    simpa using ((hasDerivAt_id (α : ℂ)).const_mul (cz t)).comp_ofReal
  refine (h.cexp.const_mul (g t)).congr_deriv ?_
  ring

theorem wiel_continuous (g : ZMod m → ℂ) : Continuous (wiel g) := by
  unfold wiel
  fun_prop

theorem calka_exp (t u : ZMod m) :
    ∫ x in (0 : ℝ)..1, Complex.exp ((cz t - cz u) * x) = if t = u then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have hne : cz t - cz u ≠ 0 := by
      rw [sub_ne_zero]
      intro e
      apply h
      have h1 : t.valMinAbs = u.valMinAbs := by
        rw [cz, cz] at e
        have h2 := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero e)
        have hp : (2 * π) ≠ 0 := by positivity
        exact_mod_cast mul_left_cancel₀ hp h2
      exact ZMod.injective_valMinAbs h1
    rw [integral_exp_mul_complex hne]
    have e1 : (cz t - cz u) * ((1 : ℝ) : ℂ) =
        ((t.valMinAbs - u.valMinAbs : ℤ) : ℂ) * (2 * π * Complex.I) := by
      rw [cz, cz]
      push_cast
      ring
    rw [e1, Complex.exp_int_mul_two_pi_mul_I]
    simp

theorem plancherel (g : ZMod m → ℂ) :
    ∫ x in (0 : ℝ)..1, ‖wiel g x‖ ^ 2 = ∑ t, ‖g t‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have e : ∀ x : ℝ, ((‖wiel g x‖ ^ 2 : ℝ) : ℂ) =
      ∑ t, ∑ u, g t * conj (g u) * Complex.exp ((cz t - cz u) * x) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj', wiel, map_sum, sum_mul_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    have h1 : conj (cz u * (x : ℂ)) = -(cz u * x) := by
      rw [cz]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [map_mul, ← Complex.exp_conj, h1, sub_mul, sub_eq_add_neg, Complex.exp_add]
    ring
  simp_rw [e]
  have hi : ∀ t u : ZMod m, IntervalIntegrable
      (fun x : ℝ => g t * conj (g u) * Complex.exp ((cz t - cz u) * x)) volume 0 1 :=
    fun t u => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro t _
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [intervalIntegral.integral_finsetSum fun u _ => hi t u]
  simp_rw [intervalIntegral.integral_const_mul, calka_exp, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq univ t, ite_eq_left (mem_univ _), Complex.mul_conj', Complex.ofReal_pow]

theorem kwadrat_calki {h : ℝ → ℝ} (hc : Continuous h) {α β : ℝ} (hab : α ≤ β) :
    (∫ x in α..β, h x) ^ 2 ≤ (β - α) * ∫ x in α..β, h x ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hd : 0 < β - α := by linarith
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c * (β - α) = ∫ x in α..β, h x :=
    ⟨_, div_mul_cancel₀ _ hd.ne'⟩
  have h0 : 0 ≤ ∫ x in α..β, (h x - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have i1 : IntervalIntegrable (fun x => h x ^ 2) volume α β :=
    (hc.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => 2 * c * h x) volume α β :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have e : ∫ x in α..β, (h x - c) ^ 2 =
      (∫ x in α..β, h x ^ 2) - 2 * c * (∫ x in α..β, h x) + c ^ 2 * (β - α) := by
    have e0 : (fun x => (h x - c) ^ 2) = fun x => (h x ^ 2 - 2 * c * h x) + c ^ 2 := by
      funext x
      ring
    rw [e0, intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e, ← hc'] at h0
  rw [← hc']
  nlinarith [mul_nonneg hd.le h0]

theorem przyrost_krotki {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    {α β : ℝ} (hab : α ≤ β) : ‖f β - f α‖ ^ 2 ≤ (β - α) * ∫ x in α..β, ‖f' x‖ ^ 2 := by
  have e : ∫ x in α..β, f' x = f β - f α :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hc.intervalIntegrable _ _)
  rw [← e]
  refine le_trans ?_ (kwadrat_calki hc.norm hab)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (intervalIntegral.norm_integral_le_integral_norm hab) 2

theorem wartosc_le {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    {x δ p : ℝ} (hδ : 0 < δ) (hp : p ∈ Set.Icc x (x + δ)) :
    δ * ‖f p‖ ^ 2 ≤ 2 * (∫ y in x..x + δ, ‖f y‖ ^ 2) +
      2 * δ ^ 2 * ∫ y in x..x + δ, ‖f' y‖ ^ 2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hx : x ≤ x + δ := by linarith
  have i0 : ∀ a b : ℝ, IntervalIntegrable (fun y => ‖f' y‖ ^ 2) volume a b := fun a b =>
    (hc.norm.pow 2).intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun y => ‖f y‖ ^ 2) volume x (x + δ) :=
    (hfc.norm.pow 2).intervalIntegrable _ _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∫ y in x..x + δ, ‖f' y‖ ^ 2 := ⟨_, rfl⟩
  have hseg : ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ x + δ → ‖f b - f a‖ ^ 2 ≤ δ * Q := by
    intro a b ha hab hb
    refine (przyrost_krotki hf hc hab).trans ?_
    refine mul_le_mul (by linarith) ?_ (intervalIntegral.integral_nonneg hab
      fun _ _ => sq_nonneg _) hδ.le
    rw [hQ]
    exact intervalIntegral.integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (i0 _ _)
  have key : ∀ τ ∈ Set.Icc x (x + δ), ‖f p‖ ^ 2 ≤ 2 * ‖f τ‖ ^ 2 + 2 * (δ * Q) := by
    intro τ hτ
    have h1 : ‖f τ - f p‖ ^ 2 ≤ δ * Q := by
      rcases le_total p τ with h | h
      · exact hseg p τ hp.1 h hτ.2
      · rw [norm_sub_rev]
        exact hseg τ p hτ.1 h hp.2
    have h2 : ‖f p‖ ≤ ‖f τ‖ + ‖f τ - f p‖ := norm_le_norm_add_norm_sub _ _
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖f τ‖ - ‖f τ - f p‖)]
  have h := intervalIntegral.integral_mono_on (μ := volume) hx
    (intervalIntegrable_const (c := ‖f p‖ ^ 2))
    ((i1.const_mul 2).add (intervalIntegrable_const (c := 2 * (δ * Q)))) key
  rw [intervalIntegral.integral_add (i1.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, add_sub_cancel_left] at h
  rw [← hQ]
  nlinarith

theorem przyrost {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f')
    {δ α β : ℝ} (hδ : 0 < δ) (hab : α ≤ β) :
    ‖f β - f α‖ ^ 2 ≤ 8 * ∫ x in α..β, (δ⁻¹ * ‖f x‖ ^ 2 + δ * ‖f' x‖ ^ 2) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have iF : ∀ a b : ℝ, IntervalIntegrable
      (fun x => δ⁻¹ * ‖f x‖ ^ 2 + δ * ‖f' x‖ ^ 2) volume a b := fun a b =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i1 : ∀ a b : ℝ, IntervalIntegrable (fun y => ‖f y‖ ^ 2) volume a b := fun a b =>
    (hfc.norm.pow 2).intervalIntegrable _ _
  have i2 : ∀ a b : ℝ, IntervalIntegrable (fun y => ‖f' y‖ ^ 2) volume a b := fun a b =>
    (hc.norm.pow 2).intervalIntegrable _ _
  have hF0 : ∀ x, 0 ≤ δ⁻¹ * ‖f x‖ ^ 2 + δ * ‖f' x‖ ^ 2 := fun x => by positivity
  have hJ0 : 0 ≤ ∫ x in α..β, (δ⁻¹ * ‖f x‖ ^ 2 + δ * ‖f' x‖ ^ 2) :=
    intervalIntegral.integral_nonneg hab fun x _ => hF0 x
  rcases le_or_gt (β - α) δ with h | h
  · have h1 : δ * ∫ x in α..β, ‖f' x‖ ^ 2 ≤
        ∫ x in α..β, (δ⁻¹ * ‖f x‖ ^ 2 + δ * ‖f' x‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab ((i2 _ _).const_mul _) (iF _ _) fun x _ => ?_
      exact le_add_of_nonneg_left (by positivity)
    have h2 := (przyrost_krotki hf hc hab).trans (mul_le_mul_of_nonneg_right h
      (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _))
    linarith
  · have half : ∀ x p : ℝ, α ≤ x → x + δ ≤ β → p ∈ Set.Icc x (x + δ) →
        ‖f p‖ ^ 2 ≤ 2 * ∫ x in α..β, (δ⁻¹ * ‖f x‖ ^ 2 + δ * ‖f' x‖ ^ 2) := by
      intro x p hx1 hx2 hp
      have h1 := wartosc_le hf hc hδ hp
      have h2 : ∫ y in x..x + δ, (δ⁻¹ * ‖f y‖ ^ 2 + δ * ‖f' y‖ ^ 2) ≤
          ∫ x in α..β, (δ⁻¹ * ‖f x‖ ^ 2 + δ * ‖f' x‖ ^ 2) :=
        intervalIntegral.integral_mono_interval hx1 (by linarith) hx2
          (Filter.Eventually.of_forall hF0) (iF _ _)
      have h3 : δ * ∫ y in x..x + δ, (δ⁻¹ * ‖f y‖ ^ 2 + δ * ‖f' y‖ ^ 2) =
          (∫ y in x..x + δ, ‖f y‖ ^ 2) + δ ^ 2 * ∫ y in x..x + δ, ‖f' y‖ ^ 2 := by
        rw [intervalIntegral.integral_add ((i1 _ _).const_mul _) ((i2 _ _).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        field_simp
      refine le_of_mul_le_mul_left (h1.trans ?_) hδ
      have h4 := mul_le_mul_of_nonneg_left h2 hδ.le
      linarith
    have ha := half α α le_rfl (by linarith) ⟨le_rfl, by linarith⟩
    have hb := half (β - δ) β (by linarith) (by linarith) ⟨by linarith, by linarith⟩
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f β) (f α)) 2
    nlinarith [sq_nonneg (‖f β‖ - ‖f α‖)]

theorem charZ_eq_exp (t : ZMod m) (M : ℕ) :
    GroupBasis.charZ m t (M : ZMod m) = Complex.exp (cz t * (((M : ℝ) / m : ℝ) : ℂ)) := by
  have := charZ_intCast (m := m) t.valMinAbs M
  rw [ZMod.coe_valMinAbs, Int.cast_natCast, Int.cast_natCast] at this
  rw [this, cz]
  congr 1
  push_cast
  ring

/-- `V^2(P)^2 ≤ 400 L ‖g‖_2^2` for `P(M) = ∑ g(t) e(tM/m)`, `0 ≤ M ≤ m`, `g` on `|t| ≤ L`. -/
theorem wariacja_kwadratowa {L : ℝ} (hL : 1 ≤ L) (g : ZMod m → ℂ)
    (hg : ∀ t, g t ≠ 0 → (absZ t : ℝ) ≤ L) {u : ℕ → Fin (m + 1)} (hu : Monotone u) (n : ℕ) :
    ∑ i ∈ range n, ‖(∑ t, g t * GroupBasis.charZ m t ((u (i + 1) : ℕ) : ZMod m)) -
        ∑ t, g t * GroupBasis.charZ m t ((u i : ℕ) : ZMod m)‖ ^ 2 ≤ 400 * L * ∑ t, ‖g t‖ ^ 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hL0 : 0 < L := by linarith
  have e : ∀ M : ℕ, ∑ t, g t * GroupBasis.charZ m t (M : ZMod m) = wiel g ((M : ℝ) / m) := fun M =>
    sum_congr rfl fun t _ => by rw [charZ_eq_exp]
  simp_rw [e]
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, α = fun i => ((u i : ℕ) : ℝ) / m := ⟨_, rfl⟩
  have hαm : Monotone α := by
    intro i j hij
    rw [hα]
    refine div_le_div_of_nonneg_right ?_ hm.le
    exact_mod_cast hu hij
  have hα0 : ∀ i, 0 ≤ α i := fun i => by
    rw [hα]
    positivity
  have hα1 : ∀ i, α i ≤ 1 := fun i => by
    rw [hα]
    dsimp only
    rw [div_le_one hm]
    exact_mod_cast Nat.lt_succ_iff.1 (u i).isLt
  have eα : ∀ i, ((u i : ℕ) : ℝ) / m = α i := fun i => by rw [hα]
  simp_rw [eα]
  have hc : Continuous (wiel fun t => g t * cz t) := wiel_continuous _
  have hc0 : Continuous (wiel g) := wiel_continuous _
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x =>
      L⁻¹⁻¹ * ‖wiel g x‖ ^ 2 + L⁻¹ * ‖wiel (fun t => g t * cz t) x‖ ^ 2 := ⟨_, rfl⟩
  have iF : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => by
    rw [hF]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    rw [hF]
    dsimp only
    positivity
  have h1 : ∀ i, ‖wiel g (α (i + 1)) - wiel g (α i)‖ ^ 2 ≤ 8 * ∫ x in α i..α (i + 1), F x := by
    intro i
    rw [hF]
    exact przyrost (wiel_deriv g) hc (inv_pos.2 hL0) (hαm (Nat.le_succ i))
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← mul_sum, intervalIntegral.sum_integral_adjacent_intervals fun k _ => iF _ _]
  have h2 : ∫ x in α 0..α n, F x ≤ ∫ x in (0 : ℝ)..1, F x :=
    intervalIntegral.integral_mono_interval (hα0 0) (hαm (Nat.zero_le n)) (hα1 n)
      (Filter.Eventually.of_forall hF0) (iF _ _)
  have h3 : ∫ x in (0 : ℝ)..1, F x =
      L * (∑ t, ‖g t‖ ^ 2) + L⁻¹ * ∑ t, ‖g t * cz t‖ ^ 2 := by
    rw [hF, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, plancherel, plancherel, inv_inv]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h4 : ∑ t, ‖g t * cz t‖ ^ 2 ≤ (2 * π * L) ^ 2 * ∑ t, ‖g t‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    by_cases ht : g t = 0
    · simp [ht]
    have hcz : ‖cz t‖ = 2 * π * absZ t := by
      rw [cz, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_valMinAbs]
    rw [norm_mul, mul_pow, mul_comm, hcz]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hg t ht) (by positivity)) 2
  have hS : 0 ≤ ∑ t, ‖g t‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h5 : L⁻¹ * ∑ t, ‖g t * cz t‖ ^ 2 ≤ 4 * π ^ 2 * L * ∑ t, ‖g t‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hL0.le)).trans_eq ?_
    field_simp
    ring
  have hπ : π ^ 2 ≤ 10 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h6 : 4 * π ^ 2 * L * ∑ t, ‖g t‖ ^ 2 ≤ 40 * L * ∑ t, ‖g t‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hL0.le) hS
  have h7 : 0 ≤ L * ∑ t, ‖g t‖ ^ 2 := mul_nonneg hL0.le hS
  linarith

/-! ## Tools for `V^r` -/

theorem rVar_le_ofReal {I : Type*} [LinearOrder I] {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (z : I → ℂ) (h : ∀ u : ℕ → I, Monotone u → ∀ n,
      ∑ i ∈ range n, ‖z (u (i + 1)) - z (u i)‖ ^ r ≤ B ^ r) :
    TorusVariation.rVar r z ≤ ENNReal.ofReal B := by
  refine TorusVariation.rVar_le_of fun u hu n => ?_
  have e : ∑ i ∈ range n, ‖z (u (i + 1)) - z (u i)‖ₑ ^ r =
      ENNReal.ofReal (∑ i ∈ range n, ‖z (u (i + 1)) - z (u i)‖ ^ r) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine sum_congr rfl fun i _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  rw [e]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h u hu n))
    (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hB,
    mul_one_div_cancel hr.ne', Real.rpow_one]

theorem rVar_sum_le {I κ : Type*} [LinearOrder I] {r : ℝ} (hr : 1 ≤ r) (S : Finset κ)
    (z : κ → I → ℂ) :
    TorusVariation.rVar r (fun i => ∑ j ∈ S, z j i) ≤ ∑ j ∈ S, TorusVariation.rVar r (z j) := by
  classical
  have hr0 : 0 < r := by linarith
  induction S using Finset.induction_on with
  | empty =>
    refine TorusVariation.rVar_le_of fun u _ n => ?_
    simp [ENNReal.zero_rpow_of_pos hr0, hr0]
  | insert a S ha ih =>
    simp only [sum_insert ha]
    exact (TorusVariation.rVar_add_le hr _ _).trans (add_le_add le_rfl ih)

theorem sum_pow_le (g : ZMod m → ℂ) {lam N : ℝ} (hlam : 0 ≤ lam) (hb : ∀ t, ‖g t‖ ≤ lam)
    (hc : ((univ.filter fun t => g t ≠ 0).card : ℝ) ≤ N) {k : ℕ} (hk : k ≠ 0) :
    ∑ t, ‖g t‖ ^ k ≤ N * lam ^ k := by
  have e : ∑ t ∈ univ.filter (fun t => g t ≠ 0), ‖g t‖ ^ k = ∑ t, ‖g t‖ ^ k := by
    refine sum_filter_of_ne fun t _ h h0 => h ?_
    rw [h0, norm_zero, zero_pow hk]
  rw [← e]
  refine (sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hb t) k).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hlam k)

/-- One layer: `|g| ≤ λ`, at most `N` points in the support, support in `|t| ≤ L`. -/
theorem poziom {r L lam N : ℝ} (hr : 2 < r) (hL : 1 ≤ L) (hlam : 0 ≤ lam) (hN : 0 ≤ N)
    (g : ZMod m → ℂ) (hg : ∀ t, g t ≠ 0 → (absZ t : ℝ) ≤ L) (hb : ∀ t, ‖g t‖ ≤ lam)
    (hc : ((univ.filter fun t => g t ≠ 0).card : ℝ) ≤ N) :
    TorusVariation.rVar r (fun M : Fin (m + 1) => ∑ t, g t * GroupBasis.charZ m t ((M : ℕ) : ZMod m)) ≤
      ENNReal.ofReal (200 * L ^ (1 / r) * lam * N ^ (1 - 1 / r)) := by
  have hr0 : 0 < r := by linarith
  have hL0 : 0 < L := by linarith
  have hθ : 0 < 1 - 1 / r := by
    have : 1 / r < 1 := (div_lt_one hr0).2 (by linarith)
    linarith
  refine rVar_le_ofReal hr0 (by positivity) _ fun u hu n => ?_
  have h1 : ∑ t, ‖g t‖ ≤ N * lam := by
    have := sum_pow_le g hlam hb hc (k := 1) one_ne_zero
    simpa using this
  have h2 : ∑ t, ‖g t‖ ^ 2 ≤ N * lam ^ 2 := sum_pow_le g hlam hb hc two_ne_zero
  have hP : ∀ M : ZMod m, ‖∑ t, g t * GroupBasis.charZ m t M‖ ≤ N * lam := fun M => by
    refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) h1)
    exact sum_congr rfl fun t _ => by rw [norm_mul, norm_charZ, mul_one]
  have hV := wariacja_kwadratowa hL g hg hu n
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun i =>
      ‖(∑ t, g t * GroupBasis.charZ m t ((u (i + 1) : ℕ) : ZMod m)) -
        ∑ t, g t * GroupBasis.charZ m t ((u i : ℕ) : ZMod m)‖ := ⟨_, rfl⟩
  have ed : ∀ i, ‖(∑ t, g t * GroupBasis.charZ m t ((u (i + 1) : ℕ) : ZMod m)) -
        ∑ t, g t * GroupBasis.charZ m t ((u i : ℕ) : ZMod m)‖ = d i := fun i => by rw [hd]
  simp_rw [ed] at hV ⊢
  have hd0 : ∀ i, 0 ≤ d i := fun i => by
    rw [hd]
    exact norm_nonneg _
  have hdB : ∀ i, d i ≤ 2 * N * lam := fun i => by
    rw [hd]
    exact (norm_sub_le _ _).trans ((add_le_add (hP _) (hP _)).trans_eq (by ring))
  have hB0 : 0 ≤ 2 * N * lam := by positivity
  have h3 : ∑ i ∈ range n, d i ^ r ≤ (2 * N * lam) ^ (r - 2) * ∑ i ∈ range n, d i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have e : d i ^ r = d i ^ (r - 2) * d i ^ 2 := by
      rw [← Real.rpow_natCast (d i) 2, ← Real.rpow_add' (hd0 i)]
      · rw [Nat.cast_ofNat, sub_add_cancel]
      · rw [Nat.cast_ofNat, sub_add_cancel]
        exact hr0.ne'
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hd0 i) (hdB i) (by linarith))
      (sq_nonneg _)
  have h4 : ∑ i ∈ range n, d i ^ 2 ≤ 400 * L * (N * lam ^ 2) :=
    hV.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine h3.trans ((mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hB0 _)).trans ?_)
  have eR : (200 * L ^ (1 / r) * lam * N ^ (1 - 1 / r)) ^ r =
      200 ^ r * L * lam ^ r * N ^ (r - 1) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hlam,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL0.le,
      ← Real.rpow_mul hN, one_div_mul_cancel hr0.ne', Real.rpow_one]
    have : (1 - 1 / r) * r = r - 1 := by
      field_simp
    rw [this]
  have eL : (2 * N * lam) ^ (r - 2) * (400 * L * (N * lam ^ 2)) =
      (2 ^ (r - 2) * 400) * L * lam ^ r * N ^ (r - 1) := by
    have e1 : N ^ (r - 2) * N = N ^ (r - 1) := by
      have h := Real.rpow_add' hN (y := r - 2) (z := 1) (by linarith)
      rw [Real.rpow_one] at h
      rw [← h]
      congr 1
      ring
    have e2 : lam ^ (r - 2) * lam ^ 2 = lam ^ r := by
      have h := Real.rpow_add' hlam (y := r - 2) (z := 2) (by linarith)
      rw [Real.rpow_two, sub_add_cancel] at h
      exact h.symm
    rw [Real.mul_rpow (by positivity) hlam, Real.mul_rpow (by positivity) hN, ← e1, ← e2]
    ring
  rw [eR, eL]
  have h5 : (2 : ℝ) ^ (r - 2) * 400 ≤ 200 ^ r := by
    have e1 : (2 : ℝ) ^ (r - 2) * 400 = 2 ^ r * 100 := by
      rw [Real.rpow_sub two_pos, Real.rpow_two]
      ring
    have e2 : (200 : ℝ) ^ r = 2 ^ r * 100 ^ r := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le (by norm_num) (by linarith))
      (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h5 hL0.le) (Real.rpow_nonneg hlam _)) (Real.rpow_nonneg hN _)

end Jadra

/-- **(1.2)** combined with Hölder: `g` on `|t| ≤ L` and in the ball `|t - c| ≤ ρ`, `s > r'`. -/
theorem krotki {r s : ℝ} (hr : 2 < r) (hs : r / (r - 1) < s) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : ℕ) [NeZero m] (L ρ : ℝ) (c : ZMod m) (g : ZMod m → ℂ), 1 ≤ L → 1 ≤ ρ →
      (∀ t, g t ≠ 0 → (absZ t : ℝ) ≤ L ∧ (absZ (t - c) : ℝ) ≤ ρ) →
      TorusVariation.rVar r (fun M : Fin (m + 1) => ∑ t, g t * GroupBasis.charZ m t ((M : ℕ) : ZMod m)) ≤
        ENNReal.ofReal (C * L ^ (1 / r) * ρ ^ (1 - 1 / r) *
          (ρ⁻¹ * ∑ t, ‖g t‖ ^ s) ^ (1 / s)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hs1 : 1 < s := lt_trans (by rw [lt_div_iff₀ hr1]; linarith) hs
  have hs0 : 0 < s := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 - 1 / r := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    have : 1 / r < 1 := (div_lt_one hr0).2 (by linarith)
    rw [hθ]
    linarith
  have hθ1 : θ ≤ 1 := by
    have : 0 ≤ 1 / r := by positivity
    rw [hθ]
    linarith
  have hsθ : 1 < s * θ := by
    have e : s * θ = s * (r - 1) / r := by
      rw [hθ]
      field_simp
    rw [e, lt_div_iff₀ hr0, one_mul]
    rwa [div_lt_iff₀ hr1] at hs
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 ^ (1 - s * θ) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    positivity
  have hq1 : q < 1 := by
    rw [hq]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq1' : 0 < 1 - q := by linarith
  refine ⟨200 * ((2 : ℝ) ^ s) ^ θ * (1 - q)⁻¹ * 3, by positivity, ?_⟩
  intro m _ L ρ c g hL hρ hg
  have hρ0 : 0 < ρ := by linarith
  have hL0 : 0 < L := by linarith
  by_cases h0 : ∀ t, g t = 0
  · refine le_trans (b := 0) ?_ zero_le
    refine TorusVariation.rVar_le_of fun u _ n => ?_
    simp [h0, ENNReal.zero_rpow_of_pos hr0, hr0]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ t, ‖g t‖ ^ s := ⟨_, rfl⟩
  rw [← hS, ← hθ]
  have hS0 : 0 < S := by
    obtain ⟨t0, ht0⟩ := not_forall.1 h0
    rw [hS]
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.2 ht0) s)
      (single_le_sum (f := fun t => ‖g t‖ ^ s)
        (fun t _ => Real.rpow_nonneg (norm_nonneg _) _) (mem_univ t0))
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 3 * ρ := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    rw [hN]
    positivity
  have hE : ((univ.filter fun t => g t ≠ 0).card : ℝ) ≤ N := by
    have h1 : (univ.filter fun t => g t ≠ 0) ⊆
        univ.filter fun t : ZMod m => (absZ (t - c) : ℝ) ≤ ρ := by
      intro t ht
      rw [mem_filter] at ht ⊢
      exact ⟨mem_univ _, (hg t ht.2).2⟩
    have h2 := card_kula_le c hρ0.le
    have h3 : ((univ.filter fun t => g t ≠ 0).card : ℝ) ≤
        ((univ.filter fun t : ZMod m => (absZ (t - c) : ℝ) ≤ ρ).card : ℝ) := by
      exact_mod_cast card_le_card h1
    rw [hN]
    linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (S / N) ^ (1 / s) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]
    positivity
  have hlams : lam ^ s = S / N := by
    rw [hlam, ← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hex : ∀ t, ∃ j : ℕ, ‖g t‖ ≤ 2 ^ j * lam := by
    intro t
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖g t‖ / lam) (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ hlam0] at hn
    exact ⟨n, hn.le⟩
  obtain ⟨lv, hlv⟩ : ∃ lv : ZMod m → ℕ, lv = fun t => Nat.find (hex t) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = univ.sup lv + 1 := ⟨_, rfl⟩
  obtain ⟨gj, hgj⟩ : ∃ gj : ℕ → ZMod m → ℂ, gj = fun j t => if lv t = j then g t else 0 :=
    ⟨_, rfl⟩
  have hsum : ∀ t, ∑ j ∈ range J, gj j t = g t := by
    intro t
    have : lv t ∈ range J := by
      rw [mem_range, hJ]
      exact Nat.lt_succ_of_le (le_sup (mem_univ t))
    rw [hgj]
    dsimp only
    rw [sum_ite_eq (range J) (lv t), ite_eq_left this]
  have hsplit : (fun M : Fin (m + 1) => ∑ t, g t * GroupBasis.charZ m t ((M : ℕ) : ZMod m)) =
      fun M : Fin (m + 1) => ∑ j ∈ range J, ∑ t, gj j t * GroupBasis.charZ m t ((M : ℕ) : ZMod m) := by
    funext M
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by rw [← sum_mul, hsum]
  rw [hsplit]
  refine (rVar_sum_le (by linarith) _ _).trans ?_
  have h2s : (1 : ℝ) ≤ 2 ^ s := Real.one_le_rpow one_le_two hs0.le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 200 * L ^ (1 / r) * lam * N ^ θ * ((2 : ℝ) ^ s) ^ θ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  have hpiece : ∀ j, TorusVariation.rVar r
      (fun M : Fin (m + 1) => ∑ t, gj j t * GroupBasis.charZ m t ((M : ℕ) : ZMod m)) ≤
      ENNReal.ofReal (K * q ^ j) := by
    intro j
    have hne : ∀ t, gj j t ≠ 0 → lv t = j ∧ g t ≠ 0 := by
      intro t ht
      rw [hgj] at ht
      exact ite_ne_right_iff.1 ht
    have hval : ∀ t, gj j t ≠ 0 → gj j t = g t := by
      intro t ht
      rw [hgj]
      exact ite_eq_left (hne t ht).1
    have hb : ∀ t, ‖gj j t‖ ≤ 2 ^ j * lam := by
      intro t
      by_cases ht : gj j t = 0
      · rw [ht, norm_zero]
        positivity
      rw [hval t ht, ← (hne t ht).1, hlv]
      exact Nat.find_spec (hex t)
    have hcard : ((univ.filter fun t => gj j t ≠ 0).card : ℝ) ≤
        N * (2 ^ s * ((2 : ℝ) ^ (-s)) ^ j) := by
      have hsub : (univ.filter fun t => gj j t ≠ 0) ⊆ univ.filter fun t => g t ≠ 0 := by
        intro t ht
        rw [mem_filter] at ht ⊢
        exact ⟨mem_univ _, (hne t ht.2).2⟩
      rcases j with - | k
      · rw [pow_zero, mul_one]
        have h1 : ((univ.filter fun t => gj 0 t ≠ 0).card : ℝ) ≤ N := by
          refine le_trans ?_ hE
          exact_mod_cast card_le_card hsub
        exact h1.trans (le_mul_of_one_le_right hN0.le h2s)
      · have h2s0 : (0 : ℝ) < 2 ^ s := by positivity
        have e : (2 : ℝ) ^ s * ((2 : ℝ) ^ (-s)) ^ (k + 1) = (((2 : ℝ) ^ s) ^ k)⁻¹ := by
          have h3 : (2 : ℝ) ^ (-s) = (2 ^ s)⁻¹ := Real.rpow_neg zero_le_two s
          rw [h3, inv_pow, pow_succ, mul_inv]
          field_simp
        rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have hlow : ∀ t ∈ univ.filter (fun t => gj (k + 1) t ≠ 0),
            (2 ^ k * lam) ^ s ≤ ‖g t‖ ^ s := by
          intro t ht
          rw [mem_filter] at ht
          have hk : k < Nat.find (hex t) := by
            have h4 := (hne t ht.2).1
            rw [hlv] at h4
            dsimp only at h4
            omega
          have h5 := Nat.find_min (hex t) hk
          exact Real.rpow_le_rpow (by positivity) (le_of_not_ge h5) hs0.le
        have h6 := (card_nsmul_le_sum _ _ _ hlow).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun t _ _ => Real.rpow_nonneg (norm_nonneg (g t)) s)
        rw [nsmul_eq_mul, ← hS] at h6
        have e2 : (2 ^ k * lam) ^ s = ((2 : ℝ) ^ s) ^ k * (S / N) := by
          rw [Real.mul_rpow (by positivity) hlam0.le, hlams, ← Real.rpow_natCast 2 k,
            ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ), Real.rpow_mul zero_le_two,
            Real.rpow_natCast]
        rw [e2, ← mul_assoc, mul_div_assoc', div_le_iff₀ hN0, mul_comm S N] at h6
        exact le_of_mul_le_mul_right h6 hS0
    have hpos : (0 : ℝ) ≤ N * (2 ^ s * ((2 : ℝ) ^ (-s)) ^ j) := by positivity
    refine (poziom hr hL (by positivity) hpos (gj j)
      (fun t ht => (hg t (hne t ht).2).1) hb hcard).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have eq1 : (((2 : ℝ) ^ (-s)) ^ j) ^ θ = (((2 : ℝ) ^ (-s)) ^ θ) ^ j := by
      have h2n : (0 : ℝ) ≤ 2 ^ (-s) := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2n, mul_comm (j : ℝ), Real.rpow_mul h2n,
        Real.rpow_natCast]
    have eq2 : ((2 : ℝ) ^ (-s)) ^ θ * 2 = q := by
      rw [hq, ← Real.rpow_mul zero_le_two, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one,
        neg_mul, mul_comm]
    rw [← hθ, Real.mul_rpow hN0.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
      eq1, hK, ← eq2, mul_pow]
    ring
  refine (sum_le_sum fun j _ => hpiece j).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hK0 (pow_nonneg hq0 j)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hgeo : ∑ j ∈ range J, q ^ j ≤ (1 - q)⁻¹ := by
    refine ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (range J)
      fun j _ => pow_nonneg hq0 j).trans_eq ?_
    exact tsum_geometric_of_lt_one hq0 hq1
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hgeo hK0).trans ?_
  have hmain : lam * N ^ θ ≤ 3 * ρ ^ θ * (ρ⁻¹ * S) ^ (1 / s) := by
    have h1 : lam ≤ (ρ⁻¹ * S) ^ (1 / s) := by
      rw [hlam, inv_mul_eq_div]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      exact div_le_div_of_nonneg_left hS0.le hρ0 (by rw [hN]; linarith)
    have h2 : N ^ θ ≤ 3 * ρ ^ θ := by
      rw [hN, Real.mul_rpow (by norm_num) hρ0.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1).trans_eq (Real.rpow_one _)
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
    ring
  have h3 : 0 ≤ 200 * L ^ (1 / r) * ((2 : ℝ) ^ s) ^ θ * (1 - q)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left hmain h3
  rw [hK]
  calc 200 * L ^ (1 / r) * lam * N ^ θ * ((2 : ℝ) ^ s) ^ θ * (1 - q)⁻¹
      = 200 * L ^ (1 / r) * ((2 : ℝ) ^ s) ^ θ * (1 - q)⁻¹ * (lam * N ^ θ) := by ring
    _ ≤ 200 * L ^ (1 / r) * ((2 : ℝ) ^ s) ^ θ * (1 - q)⁻¹ *
          (3 * ρ ^ θ * (ρ⁻¹ * S) ^ (1 / s)) := h4
    _ = _ := by ring

/-- **(1.3)** with averages in `ℓ^s`, `s > r'`: a kernel `|k(t)| ≤ K R / max(|t|,R)^2`,
`|v - w| ≤ 8R`. -/
theorem zanikajace {r s : ℝ} (hr : 2 < r) (hs : r / (r - 1) < s) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : ℕ) [NeZero m] (R K A : ℝ) (v w : ZMod m) (k a : ZMod m → ℂ), 1 / 2 ≤ R → 0 ≤ K →
      0 ≤ A → (∀ t, ‖k t‖ ≤ K * R / max (absZ t : ℝ) R ^ 2) → (absZ (v - w) : ℝ) ≤ 8 * R →
      SredniaLe s A R v a →
      TorusVariation.rVar r (fun M : Fin (m + 1) =>
          ∑ y, k (v - y) * GroupBasis.charZ m (w - y) ((M : ℕ) : ZMod m) * a y) ≤
        ENNReal.ofReal (C * K * A) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hs1 : 1 < s := lt_trans (by rw [lt_div_iff₀ hr1]; linarith) hs
  have hs0 : 0 < s := by linarith
  obtain ⟨C0, hC0, H⟩ := krotki hr hs
  refine ⟨288 * C0, by positivity, ?_⟩
  intro m _ R K A v w k a hR hK hA hk hvw hav
  have hR0 : 0 < R := by linarith
  have hre : (fun M : Fin (m + 1) =>
        ∑ y, k (v - y) * GroupBasis.charZ m (w - y) ((M : ℕ) : ZMod m) * a y) =
      fun M : Fin (m + 1) =>
        ∑ t, k (v - w + t) * a (w - t) * GroupBasis.charZ m t ((M : ℕ) : ZMod m) := by
    funext M
    symm
    refine Fintype.sum_equiv (Equiv.subLeft w) _ _ fun t => ?_
    have e1 : v - (w - t) = v - w + t := by abel
    simp only [Equiv.subLeft_apply, sub_sub_cancel, e1]
    ring
  rw [hre]
  have hex : ∀ t : ZMod m, ∃ j : ℕ, (absZ (v - w + t) : ℝ) ≤ 2 ^ j * R := by
    intro t
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((absZ (v - w + t) : ℝ) / R) (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ hR0] at hn
    exact ⟨n, hn.le⟩
  obtain ⟨lv, hlv⟩ : ∃ lv : ZMod m → ℕ, lv = fun t => Nat.find (hex t) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = univ.sup lv + 1 := ⟨_, rfl⟩
  obtain ⟨gj, hgj⟩ : ∃ gj : ℕ → ZMod m → ℂ,
      gj = fun j t => if lv t = j then k (v - w + t) * a (w - t) else 0 := ⟨_, rfl⟩
  have hsum : ∀ t, ∑ j ∈ range J, gj j t = k (v - w + t) * a (w - t) := by
    intro t
    have : lv t ∈ range J := by
      rw [mem_range, hJ]
      exact Nat.lt_succ_of_le (le_sup (mem_univ t))
    rw [hgj]
    dsimp only
    rw [sum_ite_eq (range J) (lv t), ite_eq_left this]
  have hsplit : (fun M : Fin (m + 1) =>
        ∑ t, k (v - w + t) * a (w - t) * GroupBasis.charZ m t ((M : ℕ) : ZMod m)) =
      fun M : Fin (m + 1) => ∑ j ∈ range J, ∑ t, gj j t * GroupBasis.charZ m t ((M : ℕ) : ZMod m) := by
    funext M
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by rw [← sum_mul, hsum]
  rw [hsplit]
  refine (rVar_sum_le (by linarith) _ _).trans ?_
  have hKA : 0 ≤ 144 * C0 * K * A := by positivity
  have hpiece : ∀ j, TorusVariation.rVar r
      (fun M : Fin (m + 1) => ∑ t, gj j t * GroupBasis.charZ m t ((M : ℕ) : ZMod m)) ≤
      ENNReal.ofReal (144 * C0 * K * A * (1 / 2) ^ j) := by
    intro j
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ j * R := ⟨_, rfl⟩
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    have hPR : R ≤ P := by
      rw [hP]
      exact le_mul_of_one_le_left hR0.le h2j
    have hP2 : 1 / 2 ≤ P := by linarith
    have hP0 : 0 < P := by linarith
    have hne : ∀ t, gj j t ≠ 0 → lv t = j := by
      intro t ht
      rw [hgj] at ht
      exact (ite_ne_right_iff.1 ht).1
    have hin : ∀ t, lv t = j → (absZ (v - w + t) : ℝ) ≤ P := by
      intro t ht
      rw [hP, ← ht, hlv]
      exact Nat.find_spec (hex t)
    have hwv : (absZ (w - v) : ℝ) ≤ 8 * R := by
      rwa [show w - v = -(v - w) by abel, absZ_neg]
    have hsupp : ∀ t, gj j t ≠ 0 →
        (absZ t : ℝ) ≤ 9 * P ∧ (absZ (t - (w - v)) : ℝ) ≤ max 1 P := by
      intro t ht
      have h1 := hin t (hne t ht)
      constructor
      · have h2 := absZ_add_le' (v - w + t) (w - v)
        rw [show v - w + t + (w - v) = t by abel] at h2
        linarith
      · rw [show t - (w - v) = v - w + t by abel]
        exact h1.trans (le_max_right _ _)
    refine (H m (9 * P) (max 1 P) (w - v) (gj j) (by linarith) (le_max_left _ _) hsupp).trans
      (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 4 * K * R / P ^ 2 := ⟨_, rfl⟩
    have hB0 : 0 ≤ B := by
      rw [hB]
      positivity
    have hbound : ∀ t, ‖gj j t‖ ^ s ≤
        if lv t = j then (B * ‖a (w - t)‖) ^ s else 0 := by
      intro t
      by_cases ht : lv t = j
      · rw [ite_eq_left ht]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hs0.le
        have e : gj j t = k (v - w + t) * a (w - t) := by
          rw [hgj]
          exact ite_eq_left ht
        rw [e, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hmax : P / 2 ≤ max (absZ (v - w + t) : ℝ) R := by
          rcases j with - | i
          · rw [pow_zero, one_mul] at hP
            exact le_trans (by linarith) (le_max_right _ _)
          · have hk : i < Nat.find (hex t) := by
              rw [hlv] at ht
              dsimp only at ht
              omega
            have h5 := Nat.find_min (hex t) hk
            refine le_trans ?_ (le_max_left _ _)
            have e2 : P / 2 = 2 ^ i * R := by
              rw [hP, pow_succ]
              ring
            rw [e2]
            exact le_of_not_ge h5
        refine (hk _).trans ?_
        have e3 : B = K * R / (P / 2) ^ 2 := by
          rw [hB]
          field_simp
          ring
        rw [e3]
        exact div_le_div_of_nonneg_left (mul_nonneg hK hR0.le) (by positivity)
          (pow_le_pow_left₀ (by positivity) hmax 2)
      · have e : gj j t = 0 := by
          rw [hgj]
          exact ite_eq_right ht
        rw [ite_eq_right ht, e, norm_zero, Real.zero_rpow hs0.ne']
    have hS : ∑ t, ‖gj j t‖ ^ s ≤ (B * A) ^ s * (4 * P) := by
      refine (sum_le_sum fun t _ => hbound t).trans ?_
      rw [← sum_filter]
      have h1 : ∑ t ∈ univ.filter (fun t => lv t = j), ‖a (w - t)‖ ^ s ≤
          ∑ y ∈ univ.filter (fun y => (absZ (y - v) : ℝ) ≤ P), ‖a y‖ ^ s := by
        have hinj : ∀ x ∈ univ.filter (fun t => lv t = j), ∀ y ∈ univ.filter (fun t => lv t = j),
            w - x = w - y → x = y := fun x _ y _ h => sub_right_injective h
        rw [← sum_image (f := fun y => ‖a y‖ ^ s) hinj]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
        intro y hy
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
        rw [mem_filter] at ht ⊢
        refine ⟨mem_univ _, ?_⟩
        rw [show w - t - v = -(v - w + t) by abel, absZ_neg]
        exact hin t ht.2
      have h2 := hav P hPR
      have h3 : ((univ.filter fun y : ZMod m => (absZ (y - v) : ℝ) ≤ P).card : ℝ) ≤ 4 * P := by
        have := card_kula_le v hP0.le
        linarith
      have e : ∑ t ∈ univ.filter (fun t => lv t = j), (B * ‖a (w - t)‖) ^ s =
          B ^ s * ∑ t ∈ univ.filter (fun t => lv t = j), ‖a (w - t)‖ ^ s := by
        rw [mul_sum]
        exact sum_congr rfl fun t _ => Real.mul_rpow hB0 (norm_nonneg _)
      rw [e, Real.mul_rpow hB0 hA, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hB0 _)
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hA _))
    have hρ0 : (0 : ℝ) < max 1 P := lt_max_of_lt_left one_pos
    have hBA : 0 ≤ B * A := mul_nonneg hB0 hA
    have havg : ((max 1 P)⁻¹ * ∑ t, ‖gj j t‖ ^ s) ^ (1 / s) ≤ 4 * (B * A) := by
      have h1 : (max 1 P)⁻¹ * ∑ t, ‖gj j t‖ ^ s ≤ (B * A) ^ s * 4 := by
        rw [inv_mul_le_iff₀ hρ0]
        refine hS.trans ?_
        have h2 : 4 * P ≤ 4 * max 1 P := by linarith [le_max_right (1 : ℝ) P]
        refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hBA _)).trans_eq ?_
        ring
      have hnn : 0 ≤ (max 1 P)⁻¹ * ∑ t, ‖gj j t‖ ^ s :=
        mul_nonneg (inv_nonneg.2 hρ0.le)
          (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      refine (Real.rpow_le_rpow hnn h1 (by positivity)).trans ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hBA _) (by norm_num), ← Real.rpow_mul hBA,
        mul_one_div_cancel hs0.ne', Real.rpow_one, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hBA
      have h3 : (1 : ℝ) / s ≤ 1 := (div_le_one hs0).2 hs1.le
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) h3).trans_eq (Real.rpow_one _)
    have hfac : (9 * P) ^ (1 / r) * (max 1 P) ^ (1 - 1 / r) ≤ 9 * P := by
      have hθ : 0 ≤ 1 - 1 / r := by
        have : 1 / r ≤ 1 := (div_le_one hr0).2 (by linarith)
        linarith
      have h1 : max 1 P ≤ 9 * P := max_le (by linarith) (by linarith)
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ0.le h1 hθ)
        (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
      rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
    have h1 : C0 * (9 * P) ^ (1 / r) * (max 1 P) ^ (1 - 1 / r) *
        ((max 1 P)⁻¹ * ∑ t, ‖gj j t‖ ^ s) ^ (1 / s) ≤ C0 * (9 * P) * (4 * (B * A)) := by
      rw [mul_assoc C0]
      refine mul_le_mul (mul_le_mul_of_nonneg_left hfac hC0) havg ?_ (by positivity)
      exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 hρ0.le)
        (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) _
    refine h1.trans (le_of_eq ?_)
    have h2j0 : (2 : ℝ) ^ j ≠ 0 := by positivity
    rw [hB, hP, div_pow, one_pow]
    field_simp
    ring
  refine (sum_le_sum fun j _ => hpiece j).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hKA (pow_nonneg (by norm_num) j)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_geometric_two_le J) hKA).trans_eq ?_
  ring

end CompactVariation

#print axioms CompactVariation.roznica_jadra
#print axioms CompactVariation.krotki
#print axioms CompactVariation.zanikajace
#print axioms CompactVariation.opE_eq
