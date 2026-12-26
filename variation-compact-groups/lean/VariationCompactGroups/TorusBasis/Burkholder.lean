import VariationCompactGroups.TorusBasis.CharacterBasis

/-!
# Burkholder's theorem for constant signs (with no assumptions)

Goal: `TorusBasis.burkholderTheorem : TorusBasis.BurkholderTheorem`, that is, discharging the
literature assumption `TorusBasis.BurkholderTheorem` of `TorusBasis/CharacterBasis.lean` (the
definitions `TorusBasis.mdiff`, `TorusBasis.BurkholderBound`, `TorusBasis.BurkholderTheorem` are
used from there, not restated). The paper `character-basis` cites this theorem after Bañuelos,
Theorem 1.1.1.

The final theorem `TorusBasis.burkholderTheorem` has no `sorry` and depends only on the axioms
`propext`, `Classical.choice`, `Quot.sound` (see `#print axioms` at the end of the file).

METHOD OF PROOF (Burkholder's function of 1984 in the variables `u = y + x`, `v = y - x`, with a
non-optimal constant). Let `P = p.toReal > 1`, `β = |P - 2| / P < 1` and
`W(u, v) = u v M^{P-2} - β M^P`, `M = max(|u|, |v|)`
(for `x = (u - v)/2`, `y = (u + v)/2` this is `(|x|+|y|)^{P-1} ((1-β)|y| - (1+β)|x|)`).
1. `W` is concave in `u` for fixed `v`, and symmetric, `W(u, v) = W(v, u)`
   (`bW_concaveOn`, `bW_comm`). For fixed `v`, `w = |v|`: on `[-w, w]` the function is affine,
   on `[w, ∞)` and `(-∞, -w]` it has the form `±w t^{P-1} - β t^P` (concave, since the second
   derivative `(P-1) t^{P-3} (±(P-2) w - β P t) ≤ 0` for `t ≥ w`: `concaveOn_piece`), and at the
   gluing points it lies below the extension of the affine part (`piece_le_line`); gluing:
   `concaveOn_glue`.
2. A concave function has a supergradient at every point; `sgrad` (the supremum of the right
   difference quotients) is jointly measurable in `(u, v)`: `measurable_sgrad`, `le_sgrad`.
3. The martingale step (`integral_bW_step`): if `u, v` are `m`-measurable and `𝔼[d | m] = 0`,
   then `𝔼 W(u + d, v) ≤ 𝔼 W(u, v)`, since `W(u + d, v) ≤ W(u, v) + A(u, v) d` and
   `𝔼[A(u, v) d] = 0`. Integrability of `A(u, v) d` follows from the two-sided estimate
   `W(u + d, v) - W(u, v) ≤ A d ≤ W(u, v) - W(u - d, v)`, without Hölder's inequality.
4. Induction (`integral_bW_le_zero`): for `f_n = X_n`, `g_n = ∑_{j ≤ n} ε_j d_j` we have
   `𝔼 W(g_n + f_n, g_n - f_n) ≤ 0`. Start: `W(u, 0) ≤ 0` and `W(0, v) ≤ 0`. Step: for `ε = 1` only
   `u` changes (by `2 d`), for `ε = -1` only `v` (by `-2 d`).
5. Majorization (`bW_majorizes`): `a |y|^P - b |x|^P ≤ W(y + x, y - x)` with constants
   `a = majA β > 0`, `b = majB P β`. Hence `a 𝔼|g_J|^P ≤ b 𝔼|f_J|^P`, that is,
   `BurkholderBound p ((b/a)^{1/P})`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace TorusBasis

namespace Burkholder

/-! ## The special function and the constants -/

/-- Burkholder's function in the variables `u = y + x`, `v = y - x`:
`W(u, v) = u v M^{P-2} - β M^P`, `M = max(|u|, |v|)`. -/
def bW (P β u v : ℝ) : ℝ := u * v * (max |u| |v|) ^ (P - 2) - β * (max |u| |v|) ^ P

/-- The constant `a` from the majorization. -/
def majA (β : ℝ) : ℝ := (1 - β) / 2

/-- The auxiliary constant `K = 2(1+β)/(1-β)` from the majorization. -/
def majK (β : ℝ) : ℝ := 2 * (1 + β) / (1 - β)

/-- The constant `b` from the majorization. -/
def majB (P β : ℝ) : ℝ := majA β * majK β ^ P + (1 + β) * (1 + majK β) ^ (P - 1)

/-- The choice `β = |P - 2| / P`. -/
def burkBeta (P : ℝ) : ℝ := |P - 2| / P

/-- The constant in Burkholder's inequality (not optimal), depending only on `P`. -/
def burkC (P : ℝ) : ℝ := (majB P (burkBeta P) / majA (burkBeta P)) ^ P⁻¹

theorem one_lt_toReal {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) : 1 < p.toReal := by
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1

theorem beta_nonneg {P β : ℝ} (hP : 1 < P) (hβ : |P - 2| ≤ P * β) : 0 ≤ β := by
  by_contra h
  have h1 : P * β < 0 := mul_neg_of_pos_of_neg (by linarith) (not_le.1 h)
  linarith [abs_nonneg (P - 2)]

theorem burkBeta_spec {P : ℝ} (hP : 1 < P) :
    |P - 2| ≤ P * burkBeta P ∧ 0 ≤ burkBeta P ∧ burkBeta P < 1 := by
  have hP0 : 0 < P := by linarith
  unfold burkBeta
  refine ⟨by rw [mul_div_cancel₀ _ hP0.ne'], by positivity, ?_⟩
  rw [div_lt_one hP0, abs_lt]
  constructor <;> linarith

theorem majA_pos {β : ℝ} (hβ1 : β < 1) : 0 < majA β := by
  unfold majA
  linarith

theorem majK_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : 0 < majK β := by
  unfold majK
  exact div_pos (by linarith) (by linarith)

theorem majB_nonneg {P β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : 0 ≤ majB P β := by
  have hK : 0 ≤ majK β := (majK_pos hβ0 hβ1).le
  unfold majB
  have h1 : 0 ≤ majK β ^ P := Real.rpow_nonneg hK _
  have h2 : 0 ≤ (1 + majK β) ^ (P - 1) := Real.rpow_nonneg (by linarith) _
  have h3 := (majA_pos hβ1).le
  linarith [mul_nonneg h3 h1, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + β) h2]

/-! ## One-variable calculus -/

theorem mul_rpow_sub_one {P u : ℝ} (hP : 1 < P) (hu : 0 ≤ u) : u * u ^ (P - 1) = u ^ P := by
  rcases hu.eq_or_lt with rfl | hu0
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · rw [Real.rpow_sub_one hu0.ne', mul_div_cancel₀ _ hu0.ne']

theorem mul_rpow_sub_two {P u : ℝ} (hP : 1 < P) (hu : 0 ≤ u) :
    u * u ^ (P - 2) = u ^ (P - 1) := by
  rcases hu.eq_or_lt with rfl | hu0
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · rw [show P - 2 = P - 1 - 1 by ring, Real.rpow_sub_one hu0.ne', mul_div_cancel₀ _ hu0.ne']

/-- The outer piece is concave: for `t ≥ w ≥ 0` the second derivative of
`a w t^{P-1} - β t^P` is `(P-1) t^{P-3} (a (P-2) w - β P t) ≤ 0`. -/
theorem concaveOn_piece {P β a w : ℝ} (hP : 1 < P) (hw : 0 ≤ w) (hβ : 0 ≤ β)
    (ha : a * (P - 2) ≤ P * β) :
    ConcaveOn ℝ (Ici w) (fun u : ℝ => a * w * u ^ (P - 1) - β * u ^ P) := by
  have hd1 : ∀ x : ℝ, 0 < x → HasDerivAt (fun u : ℝ => a * w * u ^ (P - 1) - β * u ^ P)
      (a * w * ((P - 1) * x ^ (P - 1 - 1)) - β * (P * x ^ (P - 1))) x := by
    intro x hx
    exact ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _).sub
      ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _)
  have hd2 : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun u : ℝ => a * w * ((P - 1) * u ^ (P - 1 - 1)) - β * (P * u ^ (P - 1)))
        (a * w * ((P - 1) * ((P - 1 - 1) * x ^ (P - 1 - 1 - 1))) -
          β * (P * ((P - 1) * x ^ (P - 1 - 1)))) x := by
    intro x hx
    exact ((((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _).const_mul _).sub
      (((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _).const_mul _))
  have hev : ∀ x : ℝ, 0 < x → deriv (fun u : ℝ => a * w * u ^ (P - 1) - β * u ^ P) =ᶠ[𝓝 x]
      fun u => a * w * ((P - 1) * u ^ (P - 1 - 1)) - β * (P * u ^ (P - 1)) := by
    intro x hx
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hd1 y hy).deriv
  refine concaveOn_of_deriv2_nonpos (convex_Ici w) ?_ ?_ ?_ ?_
  · exact ((continuous_const.mul (Real.continuous_rpow_const (by linarith))).sub
      (continuous_const.mul (Real.continuous_rpow_const (by linarith)))).continuousOn
  · rw [interior_Ici]
    intro x hx
    exact (hd1 x (hw.trans_lt hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    have hx0 : 0 < x := hw.trans_lt hx
    exact ((hev x hx0).differentiableAt_iff.2 (hd2 x hx0).differentiableAt).differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    have hx0 : 0 < x := hw.trans_lt hx
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, (hev x hx0).deriv_eq,
      (hd2 x hx0).deriv]
    have hr : x ^ (P - 1 - 1) = x ^ (P - 1 - 1 - 1) * x := by
      rw [Real.rpow_sub_one hx0.ne' (P - 1 - 1), div_mul_cancel₀ _ hx0.ne']
    have hr0 : 0 ≤ x ^ (P - 1 - 1 - 1) := Real.rpow_nonneg hx0.le _
    rw [hr]
    have h1 : a * (P - 2) * w ≤ β * P * x := by
      linarith [mul_le_mul_of_nonneg_right ha hw,
        mul_nonneg (mul_nonneg hβ (by linarith : (0 : ℝ) ≤ P)) (sub_nonneg.2 (le_of_lt hx))]
    have e : a * w * ((P - 1) * ((P - 1 - 1) * x ^ (P - 1 - 1 - 1))) -
        β * (P * ((P - 1) * (x ^ (P - 1 - 1 - 1) * x))) =
        (P - 1) * x ^ (P - 1 - 1 - 1) * (a * (P - 2) * w - β * P * x) := by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hr0) (by linarith)

/-- The outer piece lies below the extension of the affine part. -/
theorem piece_le_line {P β a w u : ℝ} (hP : 1 < P) (hw : 0 ≤ w) (hβ : 0 ≤ β)
    (ha : a * (P - 2) ≤ P * β) (hu : w ≤ u) :
    a * w * u ^ (P - 1) - β * u ^ P ≤ a * u * w ^ (P - 1) - β * w ^ P := by
  rcases hw.eq_or_lt with rfl | hw0
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    have := Real.rpow_nonneg hu P
    linarith [mul_nonneg hβ this]
  rcases hu.eq_or_lt with rfl | huw
  · exact le_of_eq (by ring)
  have hc := concaveOn_piece (a := a) hP hw hβ ha
  have hd : HasDerivAt (fun u : ℝ => a * w * u ^ (P - 1) - β * u ^ P)
      (a * w * ((P - 1) * w ^ (P - 1 - 1)) - β * (P * w ^ (P - 1))) w :=
    ((Real.hasDerivAt_rpow_const (Or.inl hw0.ne')).const_mul _).sub
      ((Real.hasDerivAt_rpow_const (Or.inl hw0.ne')).const_mul _)
  have hs := hc.slope_le_of_hasDerivAt (mem_Ici.2 le_rfl) (mem_Ici.2 hu) huw hd
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 huw)] at hs
  have h1 : w ^ (P - 1) = w ^ (P - 1 - 1) * w := by
    rw [Real.rpow_sub_one hw0.ne' (P - 1), div_mul_cancel₀ _ hw0.ne']
  have h2 : w ^ P = w ^ (P - 1 - 1) * w * w := by
    rw [← h1, Real.rpow_sub_one hw0.ne' P, div_mul_cancel₀ _ hw0.ne']
  have hr : 0 ≤ w ^ (P - 1 - 1) := Real.rpow_nonneg hw _
  rw [h1, h2] at hs ⊢
  linarith [mul_nonneg (mul_nonneg (mul_nonneg hr hw) (sub_nonneg.2 hu)) (sub_nonneg.2 ha)]

/-- Gluing concavity at a point `a`: a function concave on `S ∩ (-∞, a]` and on `S ∩ [a, ∞)`,
which on `S` lies below one straight line through `(a, f a)`, is concave on `S`. -/
theorem concaveOn_glue {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ} {a s : ℝ} (ha : a ∈ S)
    (h1 : ConcaveOn ℝ (S ∩ Iic a) f) (h2 : ConcaveOn ℝ (S ∩ Ici a) f)
    (hs : ∀ t ∈ S, f t ≤ f a + s * (t - a)) : ConcaveOn ℝ S f := by
  have key : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 →
      p * f x + q * f y ≤ f (p * x + q * y) := by
    intro x hx y hy hxy p q hp hq hpq
    rcases le_or_gt y a with hya | hay
    · simpa only [smul_eq_mul] using h1.2 ⟨hx, hxy.trans hya⟩ ⟨hy, hya⟩ hp hq hpq
    rcases le_or_gt a x with hax | hxa
    · simpa only [smul_eq_mul] using h2.2 ⟨hx, hax⟩ ⟨hy, hay.le⟩ hp hq hpq
    have hfx := hs x hx
    have hfy := hs y hy
    have ea : a = p * a + q * a := by linear_combination (-a) * hpq
    have efa : f a * p + f a * q = f a := by linear_combination f a * hpq
    rcases le_total (p * x + q * y) a with hza | haz
    · set l := (a - (p * x + q * y)) / (a - x) with hl
      have hxa' : 0 < a - x := sub_pos.2 hxa
      have hl1 : l * (a - x) = a - (p * x + q * y) := div_mul_cancel₀ _ hxa'.ne'
      have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.2 hza) hxa'.le
      have hlp : l ≤ p := by
        rw [hl, div_le_iff₀ hxa']
        linarith [mul_le_mul_of_nonneg_left hay.le hq]
      have hc := h1.2 ⟨hx, hxa.le⟩ ⟨ha, le_refl a⟩ hl0 (by linarith : 0 ≤ 1 - l) (by ring)
      simp only [smul_eq_mul] at hc
      have ez : l * x + (1 - l) * a = p * x + q * y := by linear_combination -hl1
      rw [ez] at hc
      have e : s * ((p - l) * (x - a)) + s * (q * (y - a)) = 0 := by
        linear_combination s * hl1 - s * a * hpq
      linarith [mul_nonneg (sub_nonneg.2 hlp) (sub_nonneg.2 hfx),
        mul_nonneg hq (sub_nonneg.2 hfy)]
    · set l := ((p * x + q * y) - a) / (y - a) with hl
      have hay' : 0 < y - a := sub_pos.2 hay
      have hl1 : l * (y - a) = (p * x + q * y) - a := div_mul_cancel₀ _ hay'.ne'
      have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.2 haz) hay'.le
      have hlq : l ≤ q := by
        rw [hl, div_le_iff₀ hay']
        linarith [mul_le_mul_of_nonneg_left hxa.le hp]
      have hc := h2.2 ⟨ha, le_refl a⟩ ⟨hy, hay.le⟩ (by linarith : 0 ≤ 1 - l) hl0 (by ring)
      simp only [smul_eq_mul] at hc
      have ez : (1 - l) * a + l * y = p * x + q * y := by linear_combination hl1
      rw [ez] at hc
      have e : s * (p * (x - a)) + s * ((q - l) * (y - a)) = 0 := by
        linear_combination -s * hl1 - s * a * hpq
      linarith [mul_nonneg hp (sub_nonneg.2 hfx),
        mul_nonneg (sub_nonneg.2 hlq) (sub_nonneg.2 hfy)]
  refine ⟨hS, fun x hx y hy p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact key x hx y hy hxy p q hp hq hpq
  · have := key y hy x hx hyx q p hq hp (by linarith)
    rwa [add_comm (q * f y), add_comm (q * y)] at this

/-! ## Properties of the function `W` -/

theorem bW_comm (P β u v : ℝ) : bW P β u v = bW P β v u := by
  unfold bW
  rw [max_comm, mul_comm u v]

/-- **Concavity in the first variable** (and, by `bW_comm`, also in the second). -/
theorem bW_concaveOn {P β : ℝ} (hP : 1 < P) (hβ : |P - 2| ≤ P * β) (v : ℝ) :
    ConcaveOn ℝ univ (fun u : ℝ => bW P β u v) := by
  have hβ0 : 0 ≤ β := beta_nonneg hP hβ
  obtain ⟨c, w, hw, hc, rfl, hvw⟩ :
      ∃ c w : ℝ, 0 ≤ w ∧ (c = 1 ∨ c = -1) ∧ v = c * w ∧ |c * w| = w := by
    rcases le_total 0 v with h | h
    · exact ⟨1, v, h, Or.inl rfl, by rw [one_mul], by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, -v, by linarith, Or.inr rfl, by ring, by
        rw [show (-1 : ℝ) * -v = v by ring, abs_of_nonpos h]⟩
  have hac : ∀ a : ℝ, (a = 1 ∨ a = -1) → a * (P - 2) ≤ P * β := by
    rintro a (rfl | rfl)
    · linarith [le_abs_self (P - 2)]
    · linarith [neg_abs_le (P - 2)]
  have hc' : -c = 1 ∨ -c = -1 := by
    rcases hc with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  have E1 : ∀ u, w ≤ u → bW P β u (c * w) = c * w * u ^ (P - 1) - β * u ^ P := by
    intro u hu
    have hu0 : 0 ≤ u := hw.trans hu
    unfold bW
    rw [hvw, abs_of_nonneg hu0, max_eq_left hu, ← mul_rpow_sub_two hP hu0]
    ring
  have E2 : ∀ u, |u| ≤ w → bW P β u (c * w) = c * u * w ^ (P - 1) - β * w ^ P := by
    intro u hu
    unfold bW
    rw [hvw, max_eq_right hu, ← mul_rpow_sub_two hP hw]
    ring
  have E3 : ∀ u, u ≤ -w → bW P β u (c * w) = -c * w * (-u) ^ (P - 1) - β * (-u) ^ P := by
    intro u hu
    have hu0 : 0 ≤ -u := by linarith
    unfold bW
    rw [hvw, abs_of_nonpos (by linarith), max_eq_left (by linarith : w ≤ -u),
      ← mul_rpow_sub_two hP hu0]
    ring
  have F : ∀ t, bW P β t (c * w) ≤ c * t * w ^ (P - 1) - β * w ^ P := by
    intro t
    rcases le_or_gt w t with h | h
    · rw [E1 t h]
      exact piece_le_line hP hw hβ0 (hac c hc) h
    rcases le_or_gt t (-w) with h' | h'
    · rw [E3 t h']
      have h3 := piece_le_line hP hw hβ0 (hac (-c) hc') (u := -t) (by linarith)
      have e : -c * -t * w ^ (P - 1) = c * t * w ^ (P - 1) := by ring
      rw [e] at h3
      exact h3
    · exact (E2 t (abs_le.2 ⟨h'.le, h.le⟩)).le
  have hmid : ConcaveOn ℝ (Iic w ∩ Ici (-w)) (fun u => bW P β u (c * w)) := by
    refine ⟨(convex_Iic w).inter (convex_Ici (-w)), fun x hx y hy p q hp hq hpq => ?_⟩
    have hz : p • x + q • y ∈ Iic w ∩ Ici (-w) :=
      ((convex_Iic w).inter (convex_Ici (-w))) hx hy hp hq hpq
    change p • bW P β x (c * w) + q • bW P β y (c * w) ≤ bW P β (p • x + q • y) (c * w)
    rw [E2 x (abs_le.2 ⟨hx.2, hx.1⟩), E2 y (abs_le.2 ⟨hy.2, hy.1⟩),
      E2 _ (abs_le.2 ⟨hz.2, hz.1⟩)]
    simp only [smul_eq_mul]
    exact le_of_eq (by linear_combination (-(β * w ^ P)) * hpq)
  have hleft : ConcaveOn ℝ (Iic w ∩ Iic (-w)) (fun u => bW P β u (c * w)) := by
    have hψ := concaveOn_piece (a := -c) hP hw hβ0 (hac (-c) hc')
    refine ⟨(convex_Iic w).inter (convex_Iic (-w)), fun x hx y hy p q hp hq hpq => ?_⟩
    have hz : p • x + q • y ∈ Iic w ∩ Iic (-w) :=
      ((convex_Iic w).inter (convex_Iic (-w))) hx hy hp hq hpq
    change p • bW P β x (c * w) + q • bW P β y (c * w) ≤ bW P β (p • x + q • y) (c * w)
    rw [E3 x hx.2, E3 y hy.2, E3 _ hz.2]
    have h3 := hψ.2 (x := -x) (y := -y) (mem_Ici.2 (by linarith [mem_Iic.1 hx.2]))
      (mem_Ici.2 (by linarith [mem_Iic.1 hy.2])) hp hq hpq
    have e : -(p • x + q • y) = p • (-x) + q • (-y) := by
      simp only [smul_eq_mul]
      ring
    rw [e]
    exact h3
  have hIic : ConcaveOn ℝ (univ ∩ Iic w) (fun u => bW P β u (c * w)) := by
    rw [univ_inter]
    refine concaveOn_glue (s := c * w ^ (P - 1)) (convex_Iic w) (a := -w)
      (mem_Iic.2 (by linarith)) hleft hmid fun t _ => ?_
    rw [E2 (-w) (by rw [abs_neg, abs_of_nonneg hw])]
    have h3 := F t
    linarith
  have hIci : ConcaveOn ℝ (univ ∩ Ici w) (fun u => bW P β u (c * w)) := by
    rw [univ_inter]
    have hψ := concaveOn_piece (a := c) hP hw hβ0 (hac c hc)
    exact hψ.congr fun u hu => (E1 u hu).symm
  refine concaveOn_glue (s := c * w ^ (P - 1)) convex_univ (mem_univ w) hIic hIci fun t _ => ?_
  rw [E2 w (by rw [abs_of_nonneg hw])]
  have h3 := F t
  linarith

theorem bW_zero_right_nonpos {P β : ℝ} (hβ : 0 ≤ β) (u : ℝ) : bW P β u 0 ≤ 0 := by
  unfold bW
  have h : 0 ≤ (max |u| |(0 : ℝ)|) ^ P := Real.rpow_nonneg (le_max_of_le_left (abs_nonneg u)) _
  nlinarith [mul_nonneg hβ h]

theorem bW_zero_left_nonpos {P β : ℝ} (hβ : 0 ≤ β) (v : ℝ) : bW P β 0 v ≤ 0 := by
  rw [bW_comm]
  exact bW_zero_right_nonpos hβ v

/-- Growth: `|W(u, v)| ≤ (1 + β)(|u|^P + |v|^P)`. -/
theorem abs_bW_le {P β : ℝ} (hP : 1 < P) (hβ : 0 ≤ β) (u v : ℝ) :
    |bW P β u v| ≤ (1 + β) * (|u| ^ P + |v| ^ P) := by
  unfold bW
  have hM0 : 0 ≤ max |u| |v| := le_max_of_le_left (abs_nonneg u)
  have hr : 0 ≤ (max |u| |v|) ^ (P - 2) := Real.rpow_nonneg hM0 _
  have hMP : (max |u| |v|) ^ P ≤ |u| ^ P + |v| ^ P := by
    have h1 := Real.rpow_nonneg (abs_nonneg u) P
    have h2 := Real.rpow_nonneg (abs_nonneg v) P
    rcases le_total |u| |v| with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  have h1 : |u * v * (max |u| |v|) ^ (P - 2)| ≤ (max |u| |v|) ^ P := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr, ← mul_rpow_sub_one hP hM0,
      ← mul_rpow_sub_two hP hM0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg v) hM0) hr
  have hP0 := Real.rpow_nonneg hM0 P
  have h2 := mul_nonneg hβ hP0
  have h3 := mul_nonneg hβ (sub_nonneg.2 hMP)
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

theorem measurable_bW (P β : ℝ) : Measurable (fun z : ℝ × ℝ => bW P β z.1 z.2) := by
  unfold bW
  fun_prop

theorem max_abs_add_abs_sub (x y : ℝ) : max |y + x| |y - x| = |x| + |y| := by
  apply le_antisymm
  · exact max_le (by linarith [abs_add_le y x]) (by linarith [abs_sub y x])
  · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]
      exact le_max_of_le_left (by linarith [le_abs_self (y + x)])
    · rw [abs_of_nonneg hx, abs_of_nonpos hy]
      exact le_max_of_le_right (by linarith [neg_abs_le (y - x)])
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]
      exact le_max_of_le_right (by linarith [le_abs_self (y - x)])
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]
      exact le_max_of_le_left (by linarith [neg_abs_le (y + x)])

/-- **Majorization**: `a |y|^P - b |x|^P ≤ W(y + x, y - x)`. -/
theorem bW_majorizes {P β : ℝ} (hP : 1 < P) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x y : ℝ) :
    majA β * |y| ^ P - majB P β * |x| ^ P ≤ bW P β (y + x) (y - x) := by
  have hP0 : 0 < P := by linarith
  have hX0 : 0 ≤ |x| := abs_nonneg x
  have hY0 : 0 ≤ |y| := abs_nonneg y
  have hM0 : 0 ≤ |x| + |y| := by linarith
  have hR0 : 0 ≤ (|x| + |y|) ^ (P - 1) := Real.rpow_nonneg hM0 _
  have hbW : bW P β (y + x) (y - x) =
      (|x| + |y|) ^ (P - 1) * ((1 - β) * |y| - (1 + β) * |x|) := by
    unfold bW
    rw [max_abs_add_abs_sub]
    have e : (y + x) * (y - x) = (|y| - |x|) * (|x| + |y|) := by
      have h1 : |y| * |y| = y * y := abs_mul_abs_self y
      have h2 : |x| * |x| = x * x := abs_mul_abs_self x
      linear_combination h2 - h1
    rw [e, ← mul_rpow_sub_one hP hM0, ← mul_rpow_sub_two hP hM0]
    ring
  rw [hbW]
  have hA : majA β = (1 - β) / 2 := rfl
  have hK0 : 0 < majK β := majK_pos hβ0 hβ1
  have hK : majK β * (1 - β) = 2 * (1 + β) := by
    unfold majK
    exact div_mul_cancel₀ _ (by linarith)
  have hXP := Real.rpow_nonneg hX0 P
  have hYP := Real.rpow_nonneg hY0 P
  rcases le_or_gt (2 * (1 + β) * |x|) ((1 - β) * |y|) with h | h
  · have h1 : |y| ^ (P - 1) ≤ (|x| + |y|) ^ (P - 1) :=
      Real.rpow_le_rpow hY0 (by linarith) (by linarith)
    have h2 : majA β * |y| ≤ (1 - β) * |y| - (1 + β) * |x| := by
      rw [hA]
      linarith
    have h3 : 0 ≤ majA β * |y| := mul_nonneg (majA_pos hβ1).le hY0
    have h4 : |y| ^ (P - 1) * (majA β * |y|) ≤
        (|x| + |y|) ^ (P - 1) * ((1 - β) * |y| - (1 + β) * |x|) := mul_le_mul h1 h2 h3 hR0
    have h5 : |y| ^ (P - 1) * (majA β * |y|) = majA β * |y| ^ P := by
      rw [← mul_rpow_sub_one hP hY0]
      ring
    have h6 := mul_nonneg (majB_nonneg (P := P) hβ0 hβ1) hXP
    linarith
  · have hYK : |y| ≤ majK β * |x| := by
      have e : (1 - β) * (majK β * |x|) = 2 * (1 + β) * |x| := by linear_combination |x| * hK
      have h1 : (1 - β) * |y| ≤ (1 - β) * (majK β * |x|) := by linarith
      exact le_of_mul_le_mul_left h1 (by linarith)
    have h1 : (|x| + |y|) ^ (P - 1) ≤ (1 + majK β) ^ (P - 1) * |x| ^ (P - 1) := by
      rw [← Real.mul_rpow (by linarith) hX0]
      exact Real.rpow_le_rpow hM0 (by linarith) (by linarith)
    have h2 : |y| ^ P ≤ majK β ^ P * |x| ^ P := by
      rw [← Real.mul_rpow hK0.le hX0]
      exact Real.rpow_le_rpow hY0 hYK hP0.le
    have h3 : -((1 + β) * |x|) ≤ (1 - β) * |y| - (1 + β) * |x| := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - β) hY0]
    have h4 : (|x| + |y|) ^ (P - 1) * -((1 + β) * |x|) ≤
        (|x| + |y|) ^ (P - 1) * ((1 - β) * |y| - (1 + β) * |x|) :=
      mul_le_mul_of_nonneg_left h3 hR0
    have h5 : (|x| + |y|) ^ (P - 1) * ((1 + β) * |x|) ≤
        (1 + majK β) ^ (P - 1) * |x| ^ (P - 1) * ((1 + β) * |x|) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) hX0)
    have h7 : majA β * |y| ^ P ≤ majA β * (majK β ^ P * |x| ^ P) :=
      mul_le_mul_of_nonneg_left h2 (majA_pos hβ1).le
    have h8 : (1 + majK β) ^ (P - 1) * |x| ^ (P - 1) * ((1 + β) * |x|) =
        (1 + β) * (1 + majK β) ^ (P - 1) * |x| ^ P := by
      rw [← mul_rpow_sub_one hP hX0]
      ring
    unfold majB
    linarith

/-! ## A measurable supergradient of a function concave in the first variable -/

/-- The supremum of the right difference quotients with steps `1/(n+1)`; for a function concave in
`u` this is the right derivative. -/
def sgrad (F : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  ⨆ n : ℕ, ((n : ℝ) + 1) * (F (u + 1 / ((n : ℝ) + 1)) v - F u v)

theorem measurable_sgrad {F : ℝ → ℝ → ℝ} (hF : Measurable (fun z : ℝ × ℝ => F z.1 z.2)) :
    Measurable (fun z : ℝ × ℝ => sgrad F z.1 z.2) := by
  unfold sgrad
  refine Measurable.iSup fun n => ?_
  have h1 : Measurable (fun z : ℝ × ℝ => F (z.1 + 1 / ((n : ℝ) + 1)) z.2) :=
    hF.comp ((measurable_fst.add_const _).prodMk measurable_snd)
  exact (h1.sub hF).const_mul _

/-- The supergradient inequality: `F(t, v) ≤ F(u, v) + sgrad F u v · (t - u)`. -/
theorem le_sgrad {F : ℝ → ℝ → ℝ} {v : ℝ} (hF : ConcaveOn ℝ univ (fun u : ℝ => F u v)) (u t : ℝ) :
    F t v ≤ F u v + sgrad F u v * (t - u) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have e : ∀ n : ℕ, ((n : ℝ) + 1) * (F (u + 1 / ((n : ℝ) + 1)) v - F u v) =
      (F (u + 1 / ((n : ℝ) + 1)) v - F u v) / (u + 1 / ((n : ℝ) + 1) - u) := by
    intro n
    rw [add_sub_cancel_left, one_div, div_inv_eq_mul, mul_comm]
  have hupper : ∀ t' : ℝ, t' < u → ∀ n : ℕ,
      ((n : ℝ) + 1) * (F (u + 1 / ((n : ℝ) + 1)) v - F u v) ≤ (F u v - F t' v) / (u - t') := by
    intro t' ht n
    rw [e n]
    exact hF.slope_anti_adjacent (mem_univ t') (mem_univ _) ht
      (by linarith [one_div_pos.2 (hpos n)])
  have hbdd : BddAbove
      (range fun n : ℕ => ((n : ℝ) + 1) * (F (u + 1 / ((n : ℝ) + 1)) v - F u v)) := by
    refine ⟨(F u v - F (u - 1) v) / (u - (u - 1)), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hupper (u - 1) (by linarith) n
  rcases lt_trichotomy t u with h | rfl | h
  · have h1 : sgrad F u v ≤ (F u v - F t v) / (u - t) := ciSup_le (hupper t h)
    rw [le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · rw [sub_self, mul_zero, add_zero]
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    have hsn : ((n : ℝ) + 1) * (F (u + 1 / ((n : ℝ) + 1)) v - F u v) ≤ sgrad F u v :=
      le_ciSup hbdd n
    have hh := one_div_pos.2 (hpos n)
    have hs : (F t v - F (u + 1 / ((n : ℝ) + 1)) v) / (t - (u + 1 / ((n : ℝ) + 1))) ≤
        (F (u + 1 / ((n : ℝ) + 1)) v - F u v) / (u + 1 / ((n : ℝ) + 1) - u) :=
      hF.slope_anti_adjacent (mem_univ u) (mem_univ t) (by linarith) (by linarith)
    rw [← e n, div_le_iff₀ (by linarith)] at hs
    have e2 : ((n : ℝ) + 1) * (F (u + 1 / ((n : ℝ) + 1)) v - F u v) * (1 / ((n : ℝ) + 1)) =
        F (u + 1 / ((n : ℝ) + 1)) v - F u v := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_right hsn (sub_nonneg.2 h.le)
    linarith

/-! ## The probabilistic part -/

/-- Integrability of `W(u, v)` for `u, v ∈ L^p`. -/
theorem integrable_bW {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp : p ≠ ∞) {β : ℝ} (hβ : 0 ≤ β) {u v : Ω → ℝ} (hu : MemLp u p μ)
    (hv : MemLp v p μ) : Integrable (fun ω => bW p.toReal β (u ω) (v ω)) μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hb := ((hu.integrable_norm_rpow hp0 hp).add (hv.integrable_norm_rpow hp0 hp)).const_mul
    (1 + β)
  refine hb.mono' ?_ (Eventually.of_forall fun ω => ?_)
  · exact ((measurable_bW _ β).comp_aemeasurable
      (hu.aestronglyMeasurable.aemeasurable.prodMk
        hv.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  · simp only [Pi.add_apply, Real.norm_eq_abs]
    exact abs_bW_le (one_lt_toReal hp1 hp) hβ _ _

/-- **The martingale step.** If `u, v` are `m`-measurable and `𝔼[d | m] = 0`, then
`𝔼 W(u + d, v) ≤ 𝔼 W(u, v)`. -/
theorem integral_bW_step {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {β : ℝ}
    (hβ : |p.toReal - 2| ≤ p.toReal * β) {u v d : Ω → ℝ} (hum : StronglyMeasurable[m] u)
    (hvm : StronglyMeasurable[m] v) (hu : MemLp u p μ) (hv : MemLp v p μ) (hd : MemLp d p μ)
    (hd0 : μ[d | m] =ᵐ[μ] 0) :
    ∫ ω, bW p.toReal β (u ω + d ω) (v ω) ∂μ ≤ ∫ ω, bW p.toReal β (u ω) (v ω) ∂μ := by
  have hP := one_lt_toReal hp1 hp
  have hβ0 : 0 ≤ β := beta_nonneg hP hβ
  have hAm : StronglyMeasurable[m] (fun ω => sgrad (bW p.toReal β) (u ω) (v ω)) :=
    ((measurable_sgrad (measurable_bW p.toReal β)).comp
      (hum.measurable.prodMk hvm.measurable)).stronglyMeasurable
  have T : ∀ ω t, bW p.toReal β t (v ω) ≤
      bW p.toReal β (u ω) (v ω) + sgrad (bW p.toReal β) (u ω) (v ω) * (t - u ω) :=
    fun ω t => le_sgrad (bW_concaveOn hP hβ (v ω)) (u ω) t
  have I0 : Integrable (fun ω => bW p.toReal β (u ω) (v ω)) μ := integrable_bW hp1 hp hβ0 hu hv
  have Ip : Integrable (fun ω => bW p.toReal β (u ω + d ω) (v ω)) μ :=
    integrable_bW hp1 hp hβ0 (hu.add hd) hv
  have Im : Integrable (fun ω => bW p.toReal β (u ω - d ω) (v ω)) μ :=
    integrable_bW hp1 hp hβ0 (hu.sub hd) hv
  have hAd : Integrable (fun ω => sgrad (bW p.toReal β) (u ω) (v ω) * d ω) μ := by
    refine (((Ip.sub I0).abs).add ((I0.sub Im).abs)).mono'
      ((hAm.mono hm).aestronglyMeasurable.mul hd.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    have h1 := T ω (u ω + d ω)
    have h2 := T ω (u ω - d ω)
    rw [add_sub_cancel_left] at h1
    rw [show u ω - d ω - u ω = -d ω by ring] at h2
    simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;>
    linarith [neg_abs_le (bW p.toReal β (u ω + d ω) (v ω) - bW p.toReal β (u ω) (v ω)),
      le_abs_self (bW p.toReal β (u ω) (v ω) - bW p.toReal β (u ω - d ω) (v ω)),
      abs_nonneg (bW p.toReal β (u ω + d ω) (v ω) - bW p.toReal β (u ω) (v ω)),
      abs_nonneg (bW p.toReal β (u ω) (v ω) - bW p.toReal β (u ω - d ω) (v ω))]
  have hint0 : ∫ ω, sgrad (bW p.toReal β) (u ω) (v ω) * d ω ∂μ = 0 := by
    have hc := condExp_mul_of_stronglyMeasurable_left hAm hAd (hd.integrable hp1.le)
    calc ∫ ω, sgrad (bW p.toReal β) (u ω) (v ω) * d ω ∂μ
        = ∫ ω, (μ[(fun ω => sgrad (bW p.toReal β) (u ω) (v ω)) * d | m]) ω ∂μ :=
          (integral_condExp hm).symm
      _ = ∫ _, (0 : ℝ) ∂μ := integral_congr_ae (by
          filter_upwards [hc, hd0] with ω h1 h2
          rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero])
      _ = 0 := integral_zero _ _
  calc ∫ ω, bW p.toReal β (u ω + d ω) (v ω) ∂μ
      ≤ ∫ ω, (bW p.toReal β (u ω) (v ω) + sgrad (bW p.toReal β) (u ω) (v ω) * d ω) ∂μ :=
        integral_mono Ip (I0.add hAd) fun ω => by
          have h1 := T ω (u ω + d ω)
          rwa [add_sub_cancel_left] at h1
    _ = ∫ ω, bW p.toReal β (u ω) (v ω) ∂μ := by rw [integral_add I0 hAd, hint0, add_zero]

/-- The transform `g_n = ∑_{j ≤ n} ε_j d_j`. -/
def trf {Ω : Type*} (ε : ℕ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ε j * mdiff X j ω

theorem trf_zero {Ω : Type*} (ε : ℕ → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    trf ε X 0 ω = ε 0 * X 0 ω := by
  simp only [trf, zero_add, Finset.sum_range_one, mdiff]

theorem trf_succ {Ω : Type*} (ε : ℕ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    trf ε X (n + 1) ω = trf ε X n ω + ε (n + 1) * (X (n + 1) ω - X n ω) := by
  unfold trf
  rw [Finset.sum_range_succ]
  rfl

theorem integral_bW_trf_le_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) (hL : ∀ j, MemLp (X j) p μ) {β : ℝ}
    (hβ : |p.toReal - 2| ≤ p.toReal * β) {ε : ℕ → ℝ} (hε : ∀ j, ε j = 1 ∨ ε j = -1) (n : ℕ) :
    ∫ ω, bW p.toReal β (trf ε X n ω + X n ω) (trf ε X n ω - X n ω) ∂μ ≤ 0 := by
  have hβ0 : 0 ≤ β := beta_nonneg (one_lt_toReal hp1 hp) hβ
  have hint : ∀ j, Integrable (X j) μ := fun j => (hL j).integrable hp1.le
  have hdm : ∀ i j, i ≤ j → StronglyMeasurable[ℱ j] (mdiff X i) := by
    intro i j hij
    cases i with
    | zero => exact (hX.stronglyAdapted 0).mono (ℱ.mono hij)
    | succ i =>
      exact ((hX.stronglyAdapted (i + 1)).mono (ℱ.mono hij)).sub
        ((hX.stronglyAdapted i).mono (ℱ.mono ((Nat.le_succ i).trans hij)))
  have hd : ∀ j, MemLp (mdiff X j) p μ := by
    intro j
    cases j with
    | zero => exact hL 0
    | succ j => exact (hL (j + 1)).sub (hL j)
  have hgm : ∀ n, StronglyMeasurable[ℱ n] (trf ε X n) := fun n =>
    Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      (hdm i n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_mul (ε i)
  have hg : ∀ n, MemLp (trf ε X n) p μ := fun n =>
    memLp_finsetSum _ fun j _ => (hd j).const_mul (ε j)
  induction n with
  | zero =>
    refine integral_nonpos fun ω => ?_
    change bW p.toReal β (trf ε X 0 ω + X 0 ω) (trf ε X 0 ω - X 0 ω) ≤ 0
    rw [trf_zero]
    rcases hε 0 with h | h
    · rw [h, one_mul, sub_self]
      exact bW_zero_right_nonpos hβ0 _
    · rw [h, neg_one_mul, neg_add_cancel]
      exact bW_zero_left_nonpos hβ0 _
  | succ n ih =>
    have hc0 : ∀ c : ℝ, μ[c • (X (n + 1) - X n) | ℱ n] =ᵐ[μ] 0 := by
      intro c
      filter_upwards [condExp_smul c (X (n + 1) - X n) (ℱ n) (μ := μ),
        condExp_sub (hint (n + 1)) (hint n) (ℱ n), hX.condExp_ae_eq (Nat.le_succ n),
        hX.condExp_ae_eq (le_refl n)] with ω h1 h2 h3 h4
      rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, sub_self, smul_zero, Pi.zero_apply]
    have hdL : ∀ c : ℝ, MemLp (c • (X (n + 1) - X n)) p μ := fun c =>
      ((hL (n + 1)).sub (hL n)).const_smul c
    have hXm : StronglyMeasurable[ℱ n] (X n) := hX.stronglyAdapted n
    rcases hε (n + 1) with h | h
    · have S := integral_bW_step (ℱ.le n) hp1 hp hβ (u := fun ω => trf ε X n ω + X n ω)
        (v := fun ω => trf ε X n ω - X n ω) (d := (2 : ℝ) • (X (n + 1) - X n))
        ((hgm n).add hXm) ((hgm n).sub hXm) ((hg n).add (hL n)) ((hg n).sub (hL n))
        (hdL 2) (hc0 2)
      refine le_trans (le_of_eq ?_) (S.trans ih)
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [trf_succ, h, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      congr 1 <;> ring
    · have S := integral_bW_step (ℱ.le n) hp1 hp hβ (u := fun ω => trf ε X n ω - X n ω)
        (v := fun ω => trf ε X n ω + X n ω) (d := (-2 : ℝ) • (X (n + 1) - X n))
        ((hgm n).sub hXm) ((hgm n).add hXm) ((hg n).sub (hL n)) ((hg n).add (hL n))
        (hdL (-2)) (hc0 (-2))
      have ih' : ∫ ω, bW p.toReal β (trf ε X n ω - X n ω) (trf ε X n ω + X n ω) ∂μ ≤ 0 := by
        rw [show (fun ω => bW p.toReal β (trf ε X n ω - X n ω) (trf ε X n ω + X n ω)) =
          fun ω => bW p.toReal β (trf ε X n ω + X n ω) (trf ε X n ω - X n ω) from
          funext fun ω => bW_comm _ _ _ _]
        exact ih
      refine le_trans (le_of_eq ?_) (S.trans ih')
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [trf_succ, h, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [bW_comm]
      congr 1 <;> ring

/-- **Induction in time**: `𝔼 W(g_n + f_n, g_n - f_n) ≤ 0`, where `f_n = X_n`,
`g_n = ∑_{j ≤ n} ε_j d_j`. -/
theorem integral_bW_le_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) (hL : ∀ j, MemLp (X j) p μ) {β : ℝ}
    (hβ : |p.toReal - 2| ≤ p.toReal * β) {ε : ℕ → ℝ} (hε : ∀ j, ε j = 1 ∨ ε j = -1) (n : ℕ) :
    ∫ ω, bW p.toReal β ((∑ j ∈ Finset.range (n + 1), ε j * mdiff X j ω) + X n ω)
      ((∑ j ∈ Finset.range (n + 1), ε j * mdiff X j ω) - X n ω) ∂μ ≤ 0 :=
  integral_bW_trf_le_zero hX hp1 hp hL hβ hε n

/-! ## The final theorem -/

/-- **Burkholder's inequality for constant signs**, with the constant `burkC p.toReal`, in every
universe. -/
theorem burkholderBound.{u} {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) :
    BurkholderBound.{u} p (burkC p.toReal) := by
  intro Ω mΩ μ _ ℱ X hX hL J ε hε
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP : 1 < p.toReal := one_lt_toReal hp1 hp
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨hβ, hβ0, hβ1⟩ := burkBeta_spec hP
  set β := burkBeta p.toReal with hβdef
  have ha := majA_pos hβ1
  have hb := majB_nonneg (P := p.toReal) hβ0 hβ1
  have hd : ∀ j, MemLp (mdiff X j) p μ := by
    intro j
    cases j with
    | zero => exact hL 0
    | succ j => exact (hL (j + 1)).sub (hL j)
  have mg : MemLp (fun ω => ∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω) p μ :=
    memLp_finsetSum _ fun j _ => (hd j).const_mul (ε j)
  simp only [sum_mdiff]
  have mf : MemLp (fun ω => X J ω) p μ := hL J
  -- the integral inequality `a 𝔼|g|^P ≤ b 𝔼|f|^P`
  have ig := mg.integrable_norm_rpow hp0 hp
  have iF := mf.integrable_norm_rpow hp0 hp
  simp only [Real.norm_eq_abs] at ig iF
  have key : majA β * ∫ ω, |∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω| ^ p.toReal ∂μ ≤
      majB p.toReal β * ∫ ω, |X J ω| ^ p.toReal ∂μ := by
    have h1 := integral_bW_le_zero hX hp1 hp hL hβ hε J
    have h2 : ∫ ω, (majA β * |∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω| ^ p.toReal -
        majB p.toReal β * |X J ω| ^ p.toReal) ∂μ ≤
        ∫ ω, bW p.toReal β ((∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω) + X J ω)
          ((∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω) - X J ω) ∂μ :=
      integral_mono ((ig.const_mul _).sub (iF.const_mul _))
        (integrable_bW hp1 hp hβ0 (mg.add mf) (mg.sub mf))
        fun ω => bW_majorizes hP hβ0 hβ1 _ _
    rw [integral_sub (ig.const_mul _) (iF.const_mul _), integral_const_mul,
      integral_const_mul] at h2
    linarith
  rw [mg.eLpNorm_eq_integral_rpow_norm hp0 hp, mf.eLpNorm_eq_integral_rpow_norm hp0 hp]
  simp only [Real.norm_eq_abs]
  have hIg : 0 ≤ ∫ ω, |∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω| ^ p.toReal ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hIf : 0 ≤ ∫ ω, |X J ω| ^ p.toReal ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hc : 0 ≤ majB p.toReal β / majA β := div_nonneg hb ha.le
  have hcC : burkC p.toReal = (majB p.toReal β / majA β) ^ p.toReal⁻¹ := rfl
  rw [hcC, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.mul_rpow hc hIf]
  refine Real.rpow_le_rpow hIg ?_ (inv_nonneg.2 hP0.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

end Burkholder

/-- **Burkholder's theorem for constant signs**, with no assumptions: for every `1 < p < ∞` there is
a constant `c` depending only on `p` such that `BurkholderBound p c`. This discharges the literature
assumption `TorusBasis.BurkholderTheorem` (cited in the paper after Bañuelos, Theorem 1.1.1). -/
theorem burkholderTheorem : BurkholderTheorem :=
  fun p hp1 hp => ⟨Burkholder.burkC p.toReal, Burkholder.burkholderBound hp1 hp.ne⟩

end TorusBasis

#print axioms TorusBasis.burkholderTheorem
