import VariationCompactGroups.CompactVariation.Decomposition
import Mathlib.Data.Int.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Positive part: interpolation

Reference: `variation-compact-groups.tex`, Part I, §7, "End of the proof of Theorem 1".

* `Slaby p r`: the restricted weak type estimate for the form `Λ` of Propositions 6.2, 6.3,
  with a constant independent of `d, m, J, E, N, w` (counting measure);
* `slaby_all`: `Slaby p r` for all `p > 1`, `r > max(2, p/(p-1))`;
* `mocny`: from two values `p₀ < p < p₁`, the strong estimate (7.1) in `L^p(ℓ^r)`.

Differences from the paper (simplifications): `r = ∞` is never used (a finite large `R` is
enough), there is no Riesz–Thorin (the weights are interpolated over the levels `|w_l| ~ 2^{-k}`)
and no general Marcinkiewicz theorem (the sum over levels is bilinear, on finite sets).
-/

open scoped ComplexConjugate

noncomputable section

namespace CompactVariation

/-- Restricted weak type of the linearized form: `|Λ(f)| ≤ C |F|^{1/p} |E|^{1/p'}` for
`|f| ≤ 1_F`, with a constant independent of the group and of the linearization data. -/
def Slaby (p r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (d m J : ℕ) [NeZero m], 2 ≤ m → ∀ (L : Lin d m J (r / (r - 1)))
    (Fs : Finset (Fin d → ZMod m)) (f : (Fin d → ZMod m) → ℂ),
    (∀ x, ‖f x‖ ≤ if x ∈ Fs then 1 else 0) →
    ‖form L Finset.univ f‖ ≤ C * (Fs.card : ℝ) ^ (1 / p) * (L.E.card : ℝ) ^ (1 - 1 / p)

/-! ## Two geometric sums -/

theorem sum_two_rpow_abs {c : ℝ} (hc : 0 < c) : ∃ S : ℝ, 0 ≤ S ∧ ∀ (τ : ℝ) (s : Finset ℤ),
    ∑ k ∈ s, (2 : ℝ) ^ (-(c * |(k : ℝ) - τ|)) ≤ S := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-c) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x < 1 := by
    rw [hx]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hc)
  have hS : ∀ (t : Finset ℤ) (g : ℤ → ℕ), Set.InjOn g t → ∑ k ∈ t, x ^ g k ≤ (1 - x)⁻¹ := by
    intro t g hg
    rw [← Finset.sum_image (f := fun n => x ^ n) hg, ← tsum_geometric_of_lt_one hx0.le hx1]
    exact (summable_geometric_of_lt_one hx0.le hx1).sum_le_tsum _ fun _ _ => pow_nonneg hx0.le _
  refine ⟨(2 : ℝ) ^ c * (2 * (1 - x)⁻¹), ?_, fun τ s => ?_⟩
  · have : 0 ≤ (1 - x)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hx1.le)
    positivity
  have hterm : ∀ k : ℤ, (2 : ℝ) ^ (-(c * |(k : ℝ) - τ|)) ≤
      (2 : ℝ) ^ c * x ^ (k - ⌊τ⌋).natAbs := by
    intro k
    have h1 : (((k - ⌊τ⌋).natAbs : ℕ) : ℝ) = |(k : ℝ) - ⌊τ⌋| := by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    have h2 : |(k : ℝ) - ⌊τ⌋| ≤ |(k : ℝ) - τ| + 1 := by
      have h3 := Int.floor_le τ
      have h4 := Int.lt_floor_add_one τ
      have h5 := abs_sub_le (k : ℝ) τ ⌊τ⌋
      have h6 : |τ - ⌊τ⌋| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    rw [hx, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add two_pos, h1]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := mul_le_mul_of_nonneg_left h2 hc.le
    linarith
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [← Finset.mul_sum, two_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k => ⌊τ⌋ ≤ k)]
  refine add_le_add (hS _ _ ?_) (hS _ _ ?_)
  · intro a ha b hb h
    rw [Finset.coe_filter] at ha hb
    simp only [Set.mem_ofPred_eq] at ha hb h
    omega
  · intro a ha b hb h
    rw [Finset.coe_filter] at ha hb
    simp only [Set.mem_ofPred_eq] at ha hb h
    omega

/-- `∑_k min(2^{-ak} A, 2^{bk} B) ≤ S A^{1-θ} B^θ`, `θ = a/(a+b)`. -/
theorem sum_min_two_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ S : ℝ, 0 ≤ S ∧
    ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B → ∀ s : Finset ℤ,
    ∑ k ∈ s, min ((2 : ℝ) ^ (-(a * k)) * A) ((2 : ℝ) ^ (b * k) * B) ≤
      S * (A ^ (1 - a / (a + b)) * B ^ (a / (a + b))) := by
  have hab : 0 < a + b := by positivity
  have hθ0 : 0 < a / (a + b) := div_pos ha hab
  have hθ1 : 0 < 1 - a / (a + b) := by
    rw [sub_pos, div_lt_one hab]
    linarith
  obtain ⟨S, hS0, hS⟩ := sum_two_rpow_abs (lt_min ha hb)
  refine ⟨S, hS0, fun A B hA hB s => ?_⟩
  rcases hA.eq_or_lt with rfl | hA
  · rw [Real.zero_rpow hθ1.ne', zero_mul, mul_zero]
    refine Finset.sum_nonpos fun k _ => ?_
    rw [mul_zero]
    exact min_le_left _ _
  rcases hB.eq_or_lt with rfl | hB
  · rw [Real.zero_rpow hθ0.ne', mul_zero, mul_zero]
    refine Finset.sum_nonpos fun k _ => ?_
    rw [mul_zero]
    exact min_le_right _ _
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.logb 2 (A / B) / (a + b) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = A ^ (1 - a / (a + b)) * B ^ (a / (a + b)) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have h2 : (2 : ℝ) ^ (τ * (a + b)) = A / B := by
    rw [hτ, div_mul_cancel₀ _ hab.ne', Real.rpow_logb two_pos (by norm_num) (div_pos hA hB)]
  have h3 : (2 : ℝ) ^ (-(a * τ)) * A = M := by
    have e : -(a * τ) = τ * (a + b) * (-(a / (a + b))) := by field_simp
    rw [e, Real.rpow_mul two_pos.le, h2, Real.rpow_neg (div_pos hA hB).le,
      Real.div_rpow hA.le hB.le, hM, Real.rpow_sub hA, Real.rpow_one, inv_div]
    ring
  have h4 : (2 : ℝ) ^ (b * τ) * B = M := by
    have e : b * τ = τ * (a + b) * (1 - a / (a + b)) := by
      field_simp
      ring
    have hBθ : B ^ (a / (a + b)) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    have hAθ : A ^ (a / (a + b)) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
    rw [e, Real.rpow_mul two_pos.le, h2, Real.div_rpow hA.le hB.le, hM,
      Real.rpow_sub hB, Real.rpow_one]
    field_simp
  rw [← hM]
  calc ∑ k ∈ s, min ((2 : ℝ) ^ (-(a * k)) * A) ((2 : ℝ) ^ (b * k) * B)
      ≤ ∑ k ∈ s, (2 : ℝ) ^ (-(min a b * |(k : ℝ) - τ|)) * M := by
        refine Finset.sum_le_sum fun k _ => ?_
        have e1 : (2 : ℝ) ^ (-(a * k)) * A = (2 : ℝ) ^ (-(a * ((k : ℝ) - τ))) * M := by
          rw [← h3, ← mul_assoc, ← Real.rpow_add two_pos]
          congr 2
          ring
        have e2 : (2 : ℝ) ^ (b * k) * B = (2 : ℝ) ^ (b * ((k : ℝ) - τ)) * M := by
          rw [← h4, ← mul_assoc, ← Real.rpow_add two_pos]
          congr 2
          ring
        rw [e1, e2]
        rcases le_total τ k with h | h
        · refine (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hM0)
          rw [abs_of_nonneg (sub_nonneg.2 h)]
          exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.2 h))
        · refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) hM0)
          rw [abs_of_nonpos (sub_nonpos.2 h)]
          have := mul_le_mul_of_nonneg_right (min_le_right a b)
            (neg_nonneg.2 (sub_nonpos.2 h))
          linarith
    _ ≤ S * M := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hS τ s) hM0

/-! ## Interpolation between two pairs of exponents -/

/-- A form with weights `v` of `ℓ^s` norm at most `lam`: the estimate for admissible weights
scales linearly. -/
theorem form_scaled {d m J : ℕ} [NeZero m] {s Q lam : ℝ} (hlam : 0 < lam)
    (E : Finset (Fin d → ZMod m)) (N : (Fin d → ZMod m) → Fin (J + 1) → (Fin d → ZMod m))
    (hN : ∀ x, Monotone fun l => nu (N x l)) (v : (Fin d → ZMod m) → Fin J → ℂ)
    (f : (Fin d → ZMod m) → ℂ) (hv : ∀ x, ∑ l, ‖v x l‖ ^ s ≤ lam ^ s)
    (H : ∀ L : Lin d m J s, L.E = E → ‖form L Finset.univ f‖ ≤ Q) :
    ‖∑ x ∈ E, ∑ l : Fin J, v x l *
      (CP Finset.univ f (N x l.succ) x - CP Finset.univ f (N x l.castSucc) x)‖ ≤ lam * Q := by
  have hw : ∀ x, ∑ l, ‖v x l / (lam : ℂ)‖ ^ s ≤ 1 := by
    intro x
    have e : ∀ l, ‖v x l / (lam : ℂ)‖ ^ s = ‖v x l‖ ^ s / lam ^ s := fun l => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlam.le,
        Real.div_rpow (norm_nonneg _) hlam.le]
    simp only [e]
    rw [← Finset.sum_div, div_le_one (Real.rpow_pos_of_pos hlam s)]
    exact hv x
  have h := H ⟨E, N, fun x l => v x l / (lam : ℂ), hN, hw⟩ rfl
  have e : form (⟨E, N, fun x l => v x l / (lam : ℂ), hN, hw⟩ : Lin d m J s) Finset.univ f =
      (∑ x ∈ E, ∑ l : Fin J, v x l *
        (CP Finset.univ f (N x l.succ) x - CP Finset.univ f (N x l.castSucc) x)) / (lam : ℂ) := by
    unfold form
    simp only [Finset.sum_div, div_mul_eq_mul_div]
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hlam.le, div_le_iff₀ hlam,
    mul_comm] at h
  exact h

theorem rpow_interp {F e x y θ : ℝ} (hF : 0 ≤ F) (he : 0 ≤ e)
    (h1 : x * (1 - θ) + y * θ ≠ 0) (h2 : (1 - x) * (1 - θ) + (1 - y) * θ ≠ 0) :
    (F ^ x * e ^ (1 - x)) ^ (1 - θ) * (F ^ y * e ^ (1 - y)) ^ θ =
      F ^ (x * (1 - θ) + y * θ) * e ^ ((1 - x) * (1 - θ) + (1 - y) * θ) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hF _) (Real.rpow_nonneg he _),
    Real.mul_rpow (Real.rpow_nonneg hF _) (Real.rpow_nonneg he _),
    ← Real.rpow_mul hF, ← Real.rpow_mul hF, ← Real.rpow_mul he, ← Real.rpow_mul he,
    Real.rpow_add' hF h1, Real.rpow_add' he h2]
  ring

/-- Interpolation of `(p₁, r₁)` and `(p₂, R)`, `r₁ < r < R`, by splitting the weights into
levels. -/
theorem slaby_interp {p p₁ p₂ r r₁ R θ : ℝ} (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hr₁ : 1 < r₁)
    (h1 : r₁ < r) (h2 : r < R) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : 1 / p = (1 - θ) / p₁ + θ / p₂) (hr : 1 / r = (1 - θ) / r₁ + θ / R)
    (s₁ : Slaby p₁ r₁) (s₂ : Slaby p₂ R) : Slaby p r := by
  obtain ⟨C₁, hC₁, H₁⟩ := s₁
  obtain ⟨C₂, hC₂, H₂⟩ := s₂
  have hr1 : 1 < r := hr₁.trans h1
  have hR1 : 1 < R := hr1.trans h2
  obtain ⟨s, hs⟩ : ∃ s, s = r / (r - 1) := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = r₁ / (r₁ - 1) := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = R / (R - 1) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact div_pos (by linarith) (by linarith)
  have hs10 : 0 < s1 := by rw [hs1]; exact div_pos (by linarith) (by linarith)
  have hs20 : 0 < s2 := by rw [hs2]; exact div_pos (by linarith) (by linarith)
  have inv_conj : ∀ t : ℝ, 1 < t → (t / (t - 1))⁻¹ = 1 - t⁻¹ := by
    intro t ht
    have h0 : t ≠ 0 := by linarith
    rw [inv_div]
    field_simp
  have is : s⁻¹ = 1 - r⁻¹ := by rw [hs]; exact inv_conj r hr1
  have is1 : s1⁻¹ = 1 - r₁⁻¹ := by rw [hs1]; exact inv_conj r₁ hr₁
  have is2 : s2⁻¹ = 1 - R⁻¹ := by rw [hs2]; exact inv_conj R hR1
  have hss1 : s < s1 := by
    have : r⁻¹ < r₁⁻¹ := inv_strictAnti₀ (by linarith) h1
    exact (inv_lt_inv₀ hs10 hs0).1 (by rw [is, is1]; linarith)
  have hs2s : s2 < s := by
    have : R⁻¹ < r⁻¹ := inv_strictAnti₀ (by linarith) h2
    exact (inv_lt_inv₀ hs0 hs20).1 (by rw [is, is2]; linarith)
  obtain ⟨a, haa⟩ : ∃ a, a = 1 - s / s1 := ⟨_, rfl⟩
  obtain ⟨b, hbb⟩ : ∃ b, b = s / s2 - 1 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [haa, sub_pos, div_lt_one hs10]; exact hss1
  have hb : 0 < b := by rw [hbb, sub_pos, one_lt_div hs20]; exact hs2s
  have hθ : a / (a + b) = θ := by
    rw [div_eq_iff (by positivity)]
    have hr' : r⁻¹ = (1 - θ) * r₁⁻¹ + θ * R⁻¹ := by
      simpa only [one_div, div_eq_mul_inv, one_mul] using hr
    have e1 : a = s * (s⁻¹ - s1⁻¹) := by
      rw [haa, mul_sub, mul_inv_cancel₀ hs0.ne', div_eq_mul_inv]
    have e2 : a + b = s * (s2⁻¹ - s1⁻¹) := by
      rw [haa, hbb, mul_sub, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [e2, e1, is, is1, is2, hr']
    ring
  obtain ⟨S, hS0, hS⟩ := sum_min_two_rpow ha hb
  refine ⟨S * (((2 : ℝ) ^ a * C₁) ^ (1 - θ) * C₂ ^ θ), by positivity, ?_⟩
  intro d m J _ hm L Fs f hf
  obtain ⟨E, N, w, hN, hw⟩ := L
  dsimp only
  rw [← hs] at hw
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (Fs.card : ℝ) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (E.card : ℝ) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  rw [← hF, ← he]
  obtain ⟨X1, hX1⟩ : ∃ X, X = F ^ (1 / p₁) * e ^ (1 - 1 / p₁) := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X, X = F ^ (1 / p₂) * e ^ (1 - 1 / p₂) := ⟨_, rfl⟩
  have hX10 : 0 ≤ X1 := by rw [hX1]; positivity
  have hX20 : 0 ≤ X2 := by rw [hX2]; positivity
  obtain ⟨D, hD⟩ : ∃ D : (Fin d → ZMod m) → Fin J → ℂ, D = fun x l =>
      CP Finset.univ f (N x l.succ) x - CP Finset.univ f (N x l.castSucc) x := ⟨_, rfl⟩
  obtain ⟨lev, hlev⟩ : ∃ lev : (Fin d → ZMod m) → Fin J → ℤ,
      lev = fun x l => -Int.log 2 ‖w x l‖ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Finset ℤ, K = Finset.univ.image
      fun z : (Fin d → ZMod m) × Fin J => lev z.1 z.2 := ⟨_, rfl⟩
  have hsplit : form (⟨E, N, w, hN, by rwa [← hs]⟩ : Lin d m J (r / (r - 1))) Finset.univ f =
      ∑ k ∈ K, ∑ x ∈ E, ∑ l, (if lev x l = k then w x l else 0) * D x l := by
    unfold form
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hmem : lev x l ∈ K := by
      rw [hK]
      exact Finset.mem_image.2 ⟨(x, l), Finset.mem_univ _, rfl⟩
    rw [← Finset.sum_mul, Finset.sum_ite_eq, ite_eq_left hmem, hD]
  have hbound : ∀ k ∈ K, ‖∑ x ∈ E, ∑ l, (if lev x l = k then w x l else 0) * D x l‖ ≤
      min ((2 : ℝ) ^ (-(a * k)) * ((2 : ℝ) ^ a * C₁ * X1)) ((2 : ℝ) ^ (b * k) * (C₂ * X2)) := by
    intro k _
    have hlevel : ∀ x l, lev x l = k → w x l ≠ 0 →
        (2 : ℝ) ^ (-(k : ℝ)) ≤ ‖w x l‖ ∧ ‖w x l‖ ≤ (2 : ℝ) ^ (1 - (k : ℝ)) := by
      intro x l h h0
      have hpos : 0 < ‖w x l‖ := norm_pos_iff.2 h0
      have hk : Int.log 2 ‖w x l‖ = -k := by rw [hlev] at h; simp only at h; omega
      have h3 := Int.zpow_log_le_self (R := ℝ) (b := 2) one_lt_two hpos
      have h4 := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) one_lt_two ‖w x l‖
      rw [hk, ← Real.rpow_intCast] at h3 h4
      push_cast at h3 h4
      rw [neg_add_eq_sub] at h4
      exact ⟨h3, h4.le⟩
    refine le_min ?_ ?_
    · have hv : ∀ x, ∑ l, ‖if lev x l = k then w x l else 0‖ ^ s1 ≤
          ((2 : ℝ) ^ ((1 - (k : ℝ)) * a)) ^ s1 := by
        intro x
        have hlam : ((2 : ℝ) ^ ((1 - (k : ℝ)) * a)) ^ s1 =
            (2 : ℝ) ^ ((1 - (k : ℝ)) * (s1 - s)) := by
          rw [← Real.rpow_mul two_pos.le, mul_assoc]
          congr 2
          rw [haa, sub_mul, one_mul, div_mul_cancel₀ _ hs10.ne']
        rw [hlam]
        have hterm : ∀ l, ‖if lev x l = k then w x l else 0‖ ^ s1 ≤
            ‖w x l‖ ^ s * (2 : ℝ) ^ ((1 - (k : ℝ)) * (s1 - s)) := by
          intro l
          have hnn : 0 ≤ ‖w x l‖ ^ s * (2 : ℝ) ^ ((1 - (k : ℝ)) * (s1 - s)) := by positivity
          split_ifs with h
          · by_cases h0 : w x l = 0
            · rw [h0, norm_zero, Real.zero_rpow hs10.ne']
              positivity
            have hpos : 0 < ‖w x l‖ := norm_pos_iff.2 h0
            have e : ‖w x l‖ ^ s1 = ‖w x l‖ ^ s * ‖w x l‖ ^ (s1 - s) := by
              rw [← Real.rpow_add hpos, add_sub_cancel]
            rw [e, Real.rpow_mul two_pos.le]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hpos.le (hlevel x l h h0).2 (by linarith))
              (Real.rpow_nonneg hpos.le _)
          · rwa [norm_zero, Real.zero_rpow hs10.ne']
        refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (by positivity) (hw x)
      have h := form_scaled (s := s1) (Q := C₁ * X1) (lam := (2 : ℝ) ^ ((1 - (k : ℝ)) * a))
        (by positivity) E N hN (fun x l => if lev x l = k then w x l else 0) f hv (by
          rw [hs1]
          intro L hLE
          have h := H₁ d m J hm L Fs f hf
          rwa [hLE, ← hF, ← he, mul_assoc, ← hX1] at h)
      rw [hD]
      refine h.trans (le_of_eq ?_)
      have e : (2 : ℝ) ^ ((1 - (k : ℝ)) * a) = (2 : ℝ) ^ (-(a * k)) * (2 : ℝ) ^ a := by
        rw [← Real.rpow_add two_pos]
        congr 1
        ring
      rw [e]
      ring
    · have hv : ∀ x, ∑ l, ‖if lev x l = k then w x l else 0‖ ^ s2 ≤
          ((2 : ℝ) ^ (b * k)) ^ s2 := by
        intro x
        have hlam : ((2 : ℝ) ^ (b * k)) ^ s2 = (2 : ℝ) ^ ((-(k : ℝ)) * (s2 - s)) := by
          rw [← Real.rpow_mul two_pos.le]
          congr 1
          rw [hbb]
          field_simp
          ring
        rw [hlam]
        have hterm : ∀ l, ‖if lev x l = k then w x l else 0‖ ^ s2 ≤
            ‖w x l‖ ^ s * (2 : ℝ) ^ ((-(k : ℝ)) * (s2 - s)) := by
          intro l
          have hnn : 0 ≤ ‖w x l‖ ^ s * (2 : ℝ) ^ ((-(k : ℝ)) * (s2 - s)) := by positivity
          split_ifs with h
          · by_cases h0 : w x l = 0
            · rw [h0, norm_zero, Real.zero_rpow hs20.ne']
              positivity
            have hpos : 0 < ‖w x l‖ := norm_pos_iff.2 h0
            have e : ‖w x l‖ ^ s2 = ‖w x l‖ ^ s * ‖w x l‖ ^ (s2 - s) := by
              rw [← Real.rpow_add hpos, add_sub_cancel]
            rw [e, Real.rpow_mul two_pos.le]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) (hlevel x l h h0).1 (by linarith))
              (Real.rpow_nonneg hpos.le _)
          · rwa [norm_zero, Real.zero_rpow hs20.ne']
        refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (by positivity) (hw x)
      have h := form_scaled (s := s2) (Q := C₂ * X2) (lam := (2 : ℝ) ^ (b * k))
        (by positivity) E N hN (fun x l => if lev x l = k then w x l else 0) f hv (by
          rw [hs2]
          intro L hLE
          have h := H₂ d m J hm L Fs f hf
          rwa [hLE, ← hF, ← he, mul_assoc, ← hX2] at h)
      rw [hD]
      exact h
  rw [hsplit]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hbound).trans ?_)
  refine (hS _ _ (by positivity) (by positivity) K).trans (le_of_eq ?_)
  rw [hθ]
  have hx : 1 / p₁ * (1 - θ) + 1 / p₂ * θ = 1 / p := by
    rw [hp]
    ring
  have hy : (1 - 1 / p₁) * (1 - θ) + (1 - 1 / p₂) * θ = 1 - 1 / p := by
    rw [← hx]
    ring
  have hpos1 : 0 < 1 / p₁ * (1 - θ) + 1 / p₂ * θ := by
    have : 0 < 1 - θ := by linarith
    have : 0 < 1 / p₁ := one_div_pos.2 (by linarith)
    have : 0 < 1 / p₂ := one_div_pos.2 (by linarith)
    positivity
  have hpos2 : 0 < (1 - 1 / p₁) * (1 - θ) + (1 - 1 / p₂) * θ := by
    have : 0 < 1 - θ := by linarith
    have : 0 < 1 - 1 / p₁ := by
      rw [sub_pos, div_lt_one (by linarith)]
      exact hp₁
    have : 0 < 1 - 1 / p₂ := by
      rw [sub_pos, div_lt_one (by linarith)]
      exact hp₂
    positivity
  have key := rpow_interp (θ := θ) (x := 1 / p₁) (y := 1 / p₂) hF0 he0 hpos1.ne' hpos2.ne'
  rw [← hX1, ← hX2, hx, hy] at key
  have hA : 0 ≤ (2 : ℝ) ^ a * C₁ := by positivity
  rw [Real.mul_rpow hA hX10, Real.mul_rpow hC₂ hX20]
  linear_combination (S * ((2 : ℝ) ^ a * C₁) ^ (1 - θ) * C₂ ^ θ) * key

/-- Restricted weak type in the whole range `p > 1`, `r > max(2, p')`, from the ranges of
Propositions 6.2 and 6.3. -/
theorem slaby_all (h1 : ∀ p r : ℝ, 2 < p → 2 < r → Slaby p r)
    (h2 : ∀ p : ℝ, 1 < p → p < 2 → ∃ R : ℝ, ∀ r ≥ R, Slaby p r) {p r : ℝ} (hp : 1 < p)
    (hr : max 2 (p / (p - 1)) < r) : Slaby p r := by
  have hr2 : 2 < r := (le_max_left _ _).trans_lt hr
  have hrp : p / (p - 1) < r := (le_max_right _ _).trans_lt hr
  rcases lt_or_ge 2 p with h | h
  · exact h1 p r h hr2
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / p := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1 / r := ⟨_, rfl⟩
  have hu2 : 1 / 2 ≤ u := by rw [hu]; exact one_div_le_one_div_of_le hp0 h
  have hu1 : u < 1 := by rw [hu, div_lt_one hp0]; exact hp
  have hv0 : 0 < v := by rw [hv]; positivity
  have hv2 : v < 1 / 2 := by rw [hv]; exact one_div_lt_one_div_of_lt two_pos hr2
  have huv : u + v < 1 := by
    have h3 : p < r * (p - 1) := (div_lt_iff₀ (by linarith)).1 hrp
    have e : u + v = (r + p) / (p * r) := by
      rw [hu, hv]
      field_simp
    rw [e, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = u - v := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (u - (1 - θ) / 2) / θ := ⟨_, rfl⟩
  have hθL : θ * L = u - (1 - θ) / 2 := by rw [hL, mul_div_cancel₀ _ hθ0.ne']
  have hL1 : L < 1 := by rw [hL, div_lt_one hθ0]; linarith
  have hL2 : 1 / 2 ≤ L := by rw [hL, le_div_iff₀ hθ0]; linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (1 / 4) (θ * (1 - L) / 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (by norm_num) (by have := mul_pos hθ0 (sub_pos.2 hL1); linarith)
  have hε4 : ε ≤ 1 / 4 := by rw [hε]; exact min_le_left _ _
  have hεθ : ε ≤ θ * (1 - L) / 2 := by rw [hε]; exact min_le_right _ _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 - θ) * ε / θ := ⟨_, rfl⟩
  have hθt : θ * t = (1 - θ) * ε := by rw [ht, mul_div_cancel₀ _ hθ0.ne']
  have ht0 : 0 < t := by rw [ht]; exact div_pos (mul_pos h1θ hε0) hθ0
  have htL : t ≤ (1 - L) / 2 := by
    rw [ht, div_le_iff₀ hθ0]
    have h3 : (1 - θ) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (by linarith) hε0.le
    linarith
  obtain ⟨x₁, hx₁⟩ : ∃ x : ℝ, x = 1 / 2 - ε := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x : ℝ, x = L + t := ⟨_, rfl⟩
  have hx10 : 0 < x₁ := by linarith
  have hx12 : x₁ < 1 / 2 := by linarith
  have hx20 : 1 / 2 < x₂ := by linarith
  have hx21 : x₂ < 1 := by linarith
  have hp₁ : 2 < x₁⁻¹ := by
    rw [lt_inv_comm₀ two_pos hx10, ← one_div]
    exact hx12
  have hp₂ : 1 < x₂⁻¹ := (one_lt_inv₀ (by linarith)).2 hx21
  have hp₂' : x₂⁻¹ < 2 := by
    rw [inv_lt_comm₀ (by linarith) two_pos, ← one_div]
    exact hx20
  obtain ⟨R₀, hR₀⟩ := h2 x₂⁻¹ hp₂ hp₂'
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max R₀ (r + 1) := ⟨_, rfl⟩
  have hRr : r < R := by
    rw [hR]
    exact lt_of_lt_of_le (lt_add_one r) (le_max_right _ _)
  have hR0 : 0 < R := hr0.trans hRr
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (v - θ / R) / (1 - θ) := ⟨_, rfl⟩
  have hθy : (1 - θ) * y = v - θ / R := by rw [hy, mul_div_cancel₀ _ h1θ.ne']
  have hθR0 : 0 < θ / R := div_pos hθ0 hR0
  have hθR : θ / R < θ * v := by
    rw [hv, mul_one_div]
    exact div_lt_div_of_pos_left hθ0 hr0 hRr
  have hyv : v < y := by
    rw [hy, lt_div_iff₀ h1θ]
    linarith
  have hy2 : y < 1 / 2 := by
    rw [hy, div_lt_iff₀ h1θ]
    linarith
  have hy0 : 0 < y := hv0.trans hyv
  have hr₁ : 2 < y⁻¹ := by
    rw [lt_inv_comm₀ two_pos hy0, ← one_div]
    exact hy2
  have hr₁r : y⁻¹ < r := by
    rw [inv_lt_comm₀ hy0 hr0, ← one_div, ← hv]
    exact hyv
  refine slaby_interp (p₁ := x₁⁻¹) (p₂ := x₂⁻¹) (r₁ := y⁻¹) (R := R) (θ := θ)
    (by linarith) hp₂ (by linarith) hr₁r hRr hθ0 hθ1 ?_ ?_
    (h1 _ _ hp₁ hr₁) (hR₀ R (by rw [hR]; exact le_max_left _ _))
  · rw [div_inv_eq_mul, div_inv_eq_mul, ← hu, hx₁, hx₂]
    linear_combination -hθL - hθt
  · rw [div_inv_eq_mul, ← hv, hθy]
    ring

/-! ## The strong estimate (7.1) -/

theorem SumN_sum {d m : ℕ} [NeZero m] {ι : Type*} (t : Finset ι)
    (g : ι → (Fin d → ZMod m) → ℂ) (n : ℕ) (x : Fin d → ZMod m) :
    SumN (fun y => ∑ i ∈ t, g i y) n x = ∑ i ∈ t, SumN (g i) n x := by
  unfold SumN hatF
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

theorem SumN_const_mul {d m : ℕ} [NeZero m] (c : ℂ) (f : (Fin d → ZMod m) → ℂ) (n : ℕ)
    (x : Fin d → ZMod m) : SumN (fun y => c * f y) n x = c * SumN f n x := by
  unfold SumN
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have e : hatF (fun y => c * f y) γ = c * hatF f γ := by
    unfold hatF
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  rw [e, mul_assoc]

/-- The vector dual to `v` in the pair `ℓ^r`, `ℓ^{r'}`. -/
theorem exists_dual_vec {J : ℕ} {r : ℝ} (hr : 1 < r) (v : Fin J → ℂ) :
    ∃ w : Fin J → ℂ, ∑ l, ‖w l‖ ^ (r / (r - 1)) ≤ 1 ∧
      ∑ l, w l * v l = (((∑ l, ‖v l‖ ^ r) ^ (1 / r) : ℝ) : ℂ) := by
  have hr0 : 0 < r := by linarith
  have hr1 : r - 1 ≠ 0 := by
    intro h
    linarith
  have hs : 0 < r / (r - 1) := div_pos hr0 (by linarith)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ l, ‖v l‖ ^ r := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  rw [← hS]
  rcases hS0.eq_or_lt with h0 | h0
  · refine ⟨0, ?_, ?_⟩
    · simp [Real.zero_rpow hs.ne']
    · rw [← h0, Real.zero_rpow (one_div_pos.2 hr0).ne']
      simp
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = S ^ (1 - 1 / r) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; exact Real.rpow_pos_of_pos h0 _
  refine ⟨fun l => conj (v l) * ((‖v l‖ ^ (r - 2) / T : ℝ) : ℂ), ?_, ?_⟩
  · have e : ∀ l, ‖conj (v l) * ((‖v l‖ ^ (r - 2) / T : ℝ) : ℂ)‖ ^ (r / (r - 1)) =
        ‖v l‖ ^ r / S := by
      intro l
      rw [norm_mul, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hT0.le)]
      by_cases hv : v l = 0
      · rw [hv, norm_zero, zero_mul, Real.zero_rpow hs.ne', Real.zero_rpow hr0.ne', zero_div]
      have hpos : 0 < ‖v l‖ := norm_pos_iff.2 hv
      have e1 : ‖v l‖ * (‖v l‖ ^ (r - 2) / T) = ‖v l‖ ^ (r - 1) / T := by
        rw [← mul_div_assoc]
        congr 1
        have h := Real.rpow_add hpos 1 (r - 2)
        rw [Real.rpow_one] at h
        rw [← h]
        congr 1
        ring
      rw [e1, Real.div_rpow (Real.rpow_nonneg hpos.le _) hT0.le, ← Real.rpow_mul hpos.le,
        mul_div_cancel₀ _ hr1, hT, ← Real.rpow_mul h0.le]
      have e2 : (1 - 1 / r) * (r / (r - 1)) = 1 := by field_simp
      rw [e2, Real.rpow_one]
    simp only [e]
    rw [← Finset.sum_div, ← hS, div_self h0.ne']
  · have e : ∀ l, conj (v l) * ((‖v l‖ ^ (r - 2) / T : ℝ) : ℂ) * v l =
        ((‖v l‖ ^ r / T : ℝ) : ℂ) := by
      intro l
      have e1 : ‖v l‖ ^ 2 * (‖v l‖ ^ (r - 2) / T) = ‖v l‖ ^ r / T := by
        rw [← mul_div_assoc]
        congr 1
        by_cases hv : v l = 0
        · rw [hv, norm_zero, Real.zero_rpow hr0.ne']
          simp
        have hpos : 0 < ‖v l‖ := norm_pos_iff.2 hv
        rw [← Real.rpow_natCast ‖v l‖ 2, ← Real.rpow_add hpos]
        congr 1
        push_cast
        ring
      rw [mul_right_comm, Complex.conj_mul', ← e1]
      push_cast
      ring
    simp only [e]
    rw [← Complex.ofReal_sum, ← Finset.sum_div, ← hS]
    congr 1
    rw [hT, Real.rpow_sub h0, Real.rpow_one, div_div_cancel₀ h0.ne']

private theorem mul_mul_div_cancel_pair {P Q : ℝ} (a b A B : ℝ) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    a * b * (A * B) = P * A * (Q * B) * (a * b / (P * Q)) := by
  rw [mul_div_assoc', eq_div_iff (mul_ne_zero hP hQ)]
  ring

/-- The strong estimate `ℓ^p → L^p(ℓ^r)` from two restricted weak type estimates. -/
theorem mocny {p₀ p p₁ r : ℝ} (h0 : 1 < p₀) (h : p₀ < p) (h' : p < p₁) (hr : 1 < r)
    (a : Slaby p₀ r) (b : Slaby p₁ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d m J : ℕ) [NeZero m], 2 ≤ m →
      ∀ N : (Fin d → ZMod m) → Fin (J + 1) → (Fin d → ZMod m),
      (∀ x, Monotone fun l => nu (N x l)) → ∀ f : (Fin d → ZMod m) → ℂ,
      ∑ x, (∑ l : Fin J, ‖SumN f (nu (N x l.succ)) x - SumN f (nu (N x l.castSucc)) x‖ ^ r) ^
          (p / r) ≤ C * ∑ x, ‖f x‖ ^ p := by
  obtain ⟨C₀, hC₀, H₀⟩ := a
  obtain ⟨C₁, hC₁, H₁⟩ := b
  have hp1 : 1 < p := h0.trans h
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hpm : p - 1 ≠ 0 := by
    intro hc
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = p / (p - 1) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact div_pos hp0 (by linarith)
  have hpq : (p - 1) * q = p := by rw [hq, mul_div_cancel₀ _ hpm]
  have hu0 : 1 / p < 1 / p₀ := one_div_lt_one_div_of_lt (by linarith) h
  have hu1 : 1 / p₁ < 1 / p := one_div_lt_one_div_of_lt hp0 h'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (1 / p₀ - 1 / p) (1 / p - 1 / p₁) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact lt_min (by linarith) (by linarith)
  obtain ⟨S₁, hS₁, HS₁⟩ := sum_two_rpow_abs (mul_pos hc0 hq0)
  obtain ⟨S₂, hS₂, HS₂⟩ := sum_two_rpow_abs (mul_pos hc0 hp0)
  obtain ⟨Kc, hKc⟩ : ∃ K : ℝ, K = 4 * (C₀ + C₁) * (S₁ + S₂) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  refine ⟨Kc ^ p, Real.rpow_nonneg hKc0 _, ?_⟩
  intro d m J _ hm N hN f
  obtain ⟨D, hD⟩ : ∃ D : ((Fin d → ZMod m) → ℂ) → (Fin d → ZMod m) → Fin J → ℂ, D = fun f x l =>
      SumN f (nu (N x l.succ)) x - SumN f (nu (N x l.castSucc)) x := ⟨_, rfl⟩
  have hDf : ∀ (g : (Fin d → ZMod m) → ℂ) x l,
      SumN g (nu (N x l.succ)) x - SumN g (nu (N x l.castSucc)) x = D g x l := by
    intro g x l
    rw [hD]
  have hDmul : ∀ (z : ℂ) (g : (Fin d → ZMod m) → ℂ) x l,
      D (fun y => z * g y) x l = z * D g x l := by
    intro z g x l
    rw [← hDf, ← hDf, SumN_const_mul, SumN_const_mul, mul_sub]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ((Fin d → ZMod m) → ℂ) → (Fin d → ZMod m) → ℝ, Φ = fun f x =>
      (∑ l, ‖D f x l‖ ^ r) ^ (1 / r) := ⟨_, rfl⟩
  have hΦ0 : ∀ g x, 0 ≤ Φ g x := by
    intro g x
    rw [hΦ]
    positivity
  have hLHS : ∀ (g : (Fin d → ZMod m) → ℂ) x,
      (∑ l : Fin J, ‖SumN g (nu (N x l.succ)) x - SumN g (nu (N x l.castSucc)) x‖ ^ r) ^ (p / r) =
        Φ g x ^ p := by
    intro g x
    simp only [hDf]
    rw [hΦ]
    dsimp only
    rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  -- main step: normalized `f` and dual function `g`
  have para : ∀ (f : (Fin d → ZMod m) → ℂ), ∑ x, ‖f x‖ ^ p ≤ 1 →
      ∀ g : (Fin d → ZMod m) → ℝ, (∀ x, 0 ≤ g x) → ∑ x, g x ^ q ≤ 1 →
      ∑ x, g x * Φ f x ≤ Kc := by
    intro f hf g hg hgq
    have hdual : ∀ x, ∃ w : Fin J → ℂ, ∑ l, ‖w l‖ ^ (r / (r - 1)) ≤ 1 ∧
        ∑ l, w l * D f x l = ((Φ f x : ℝ) : ℂ) := by
      intro x
      rw [hΦ]
      exact exists_dual_vec hr (D f x)
    choose w hw hwD using hdual
    obtain ⟨F, hF⟩ : ∃ F : ℤ → Finset (Fin d → ZMod m), F = fun k =>
        (Finset.univ.filter fun x => f x ≠ 0).filter fun x => Int.log 2 ‖f x‖ = k := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℤ → Finset (Fin d → ZMod m), E = fun j =>
        (Finset.univ.filter fun x => g x ≠ 0).filter fun x => Int.log 2 (g x) = j := ⟨_, rfl⟩
    obtain ⟨Ks, hKs⟩ : ∃ K : Finset ℤ, K =
        (Finset.univ.filter fun x => f x ≠ 0).image fun x => Int.log 2 ‖f x‖ := ⟨_, rfl⟩
    obtain ⟨Js, hJs⟩ : ∃ K : Finset ℤ, K =
        (Finset.univ.filter fun x => g x ≠ 0).image fun x => Int.log 2 (g x) := ⟨_, rfl⟩
    have hmemF : ∀ k x, x ∈ F k ↔ f x ≠ 0 ∧ Int.log 2 ‖f x‖ = k := by
      intro k x
      rw [hF]
      simp
    have hmemE : ∀ j x, x ∈ E j ↔ g x ≠ 0 ∧ Int.log 2 (g x) = j := by
      intro j x
      rw [hE]
      simp
    have hlog : ∀ (t : ℝ), 0 < t → (2 : ℝ) ^ ((Int.log 2 t : ℤ) : ℝ) ≤ t ∧
        t < (2 : ℝ) ^ (((Int.log 2 t : ℤ) : ℝ) + 1) := by
      intro t ht
      have h3 := Int.zpow_log_le_self (R := ℝ) (b := 2) one_lt_two ht
      have h4 := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) one_lt_two t
      rw [← Real.rpow_intCast] at h3 h4
      push_cast at h3 h4
      exact ⟨h3, h4⟩
    obtain ⟨fk, hfk⟩ : ∃ fk : ℤ → (Fin d → ZMod m) → ℂ, fk = fun k x =>
        if x ∈ F k then f x else 0 := ⟨_, rfl⟩
    have hfsum : f = fun y => ∑ k ∈ Ks, fk k y := by
      funext y
      rw [hfk]
      dsimp only
      by_cases hy : f y = 0
      · simp [hy]
      have hmem : Int.log 2 ‖f y‖ ∈ Ks := by
        rw [hKs]
        exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, rfl⟩
      simp only [hmemF, ne_eq, hy, not_false_eq_true, true_and]
      rw [Finset.sum_ite_eq, ite_eq_left hmem]
    have hDsum : ∀ x l, D f x l = ∑ k ∈ Ks, D (fk k) x l := by
      intro x l
      conv_lhs => rw [hfsum]
      simp only [← hDf, SumN_sum, Finset.sum_sub_distrib]
    obtain ⟨w', hw'⟩ : ∃ w' : (Fin d → ZMod m) → Fin J → ℂ, w' = fun x l =>
        ((g x / (2 : ℝ) ^ (((Int.log 2 (g x) : ℤ) : ℝ) + 1) : ℝ) : ℂ) * w x l := ⟨_, rfl⟩
    have hw'1 : ∀ x, ∑ l, ‖w' x l‖ ^ (r / (r - 1)) ≤ 1 := by
      intro x
      have hs : 0 ≤ r / (r - 1) := div_nonneg hr0.le (by linarith)
      refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hw x)
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hs
      rw [hw']
      dsimp only
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (hg x) (by positivity))]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [div_le_one (by positivity)]
      rcases (hg x).eq_or_lt with h0 | h0
      · rw [← h0]
        positivity
      exact (hlog _ h0).2.le
    -- splitting into levels
    have hid : ∀ j, ∀ x ∈ E j, ((g x * Φ f x : ℝ) : ℂ) =
        ∑ k ∈ Ks, (((2 : ℝ) ^ ((j : ℝ) + 1) : ℝ) : ℂ) * ∑ l, w' x l * D (fk k) x l := by
      intro j x hx
      rw [hmemE] at hx
      have h2 : (((2 : ℝ) ^ ((j : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
        exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos two_pos _).ne'
      rw [← Finset.mul_sum, Finset.sum_comm]
      have e : ∀ l, ∑ k ∈ Ks, w' x l * D (fk k) x l = w' x l * D f x l := fun l => by
        rw [hDsum, Finset.mul_sum]
      simp only [e]
      rw [Complex.ofReal_mul, ← hwD x, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hw']
      dsimp only
      rw [hx.2, Complex.ofReal_div, ← mul_assoc (((2 : ℝ) ^ ((j : ℝ) + 1) : ℝ) : ℂ),
        ← mul_assoc (((2 : ℝ) ^ ((j : ℝ) + 1) : ℝ) : ℂ), mul_div_cancel₀ _ h2, mul_assoc]
    have htotal : ((∑ x, g x * Φ f x : ℝ) : ℂ) = ∑ j ∈ Js, ∑ k ∈ Ks,
        (((2 : ℝ) ^ ((j : ℝ) + 1) : ℝ) : ℂ) * ∑ x ∈ E j, ∑ l, w' x l * D (fk k) x l := by
      have e1 : ∑ x, g x * Φ f x = ∑ j ∈ Js, ∑ x ∈ E j, g x * Φ f x := by
        rw [hE]
        dsimp only
        rw [Finset.sum_fiberwise_of_maps_to (t := Js) (g := fun x => Int.log 2 (g x))
          (fun x hx => by rw [hJs]; exact Finset.mem_image_of_mem _ hx)]
        exact (Finset.sum_filter_of_ne fun x _ hx => left_ne_zero_of_mul hx).symm
      rw [e1, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_congr rfl (hid j), Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    obtain ⟨α, hα⟩ : ∃ α : ℤ → ℝ, α = fun k : ℤ => (2 : ℝ) ^ ((k : ℝ) * p) * (F k).card := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℤ → ℝ, β = fun j : ℤ => (2 : ℝ) ^ ((j : ℝ) * q) * (E j).card := ⟨_, rfl⟩
    have hα0 : ∀ k, 0 ≤ α k := fun k => by
      rw [hα]
      exact mul_nonneg (Real.rpow_nonneg two_pos.le _) (Nat.cast_nonneg _)
    have hβ0 : ∀ j, 0 ≤ β j := fun j => by
      rw [hβ]
      exact mul_nonneg (Real.rpow_nonneg two_pos.le _) (Nat.cast_nonneg _)
    have hαsum : ∑ k ∈ Ks, α k ≤ 1 := by
      have h1 : ∀ k ∈ Ks, α k ≤ ∑ x ∈ F k, ‖f x‖ ^ p := by
        intro k _
        have h2 : ∀ x ∈ F k, (2 : ℝ) ^ ((k : ℝ) * p) ≤ ‖f x‖ ^ p := by
          intro x hx
          rw [hmemF] at hx
          have h3 := (hlog ‖f x‖ (norm_pos_iff.2 hx.1)).1
          rw [hx.2] at h3
          rw [Real.rpow_mul two_pos.le]
          exact Real.rpow_le_rpow (by positivity) h3 hp0.le
        have h4 := Finset.card_nsmul_le_sum _ _ _ h2
        rw [nsmul_eq_mul, mul_comm] at h4
        rw [hα]
        exact h4
      refine (Finset.sum_le_sum h1).trans (le_trans ?_ hf)
      rw [hF]
      dsimp only
      rw [Finset.sum_fiberwise_of_maps_to (t := Ks) (g := fun x => Int.log 2 ‖f x‖)
        (fun x hx => by rw [hKs]; exact Finset.mem_image_of_mem _ hx)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x _ _ => Real.rpow_nonneg (norm_nonneg _) _
    have hβsum : ∑ j ∈ Js, β j ≤ 1 := by
      have h1 : ∀ j ∈ Js, β j ≤ ∑ x ∈ E j, g x ^ q := by
        intro j _
        have h2 : ∀ x ∈ E j, (2 : ℝ) ^ ((j : ℝ) * q) ≤ g x ^ q := by
          intro x hx
          rw [hmemE] at hx
          have h3 := (hlog (g x) ((hg x).lt_of_ne' hx.1)).1
          rw [hx.2] at h3
          rw [Real.rpow_mul two_pos.le]
          exact Real.rpow_le_rpow (by positivity) h3 hq0.le
        have h4 := Finset.card_nsmul_le_sum _ _ _ h2
        rw [nsmul_eq_mul, mul_comm] at h4
        rw [hβ]
        exact h4
      refine (Finset.sum_le_sum h1).trans (le_trans ?_ hgq)
      rw [hE]
      dsimp only
      rw [Finset.sum_fiberwise_of_maps_to (t := Js) (g := fun x => Int.log 2 (g x))
        (fun x hx => by rw [hJs]; exact Finset.mem_image_of_mem _ hx)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x _ _ => Real.rpow_nonneg (hg x) _
    -- estimate of a single term
    have hterm : ∀ j k : ℤ, (2 : ℝ) ^ ((j : ℝ) + 1) *
        ‖∑ x ∈ E j, ∑ l, w' x l * D (fk k) x l‖ ≤
        4 * (C₀ + C₁) * ((α k + β j) * (2 : ℝ) ^ (-(c * |(k : ℝ) * p - (j : ℝ) * q|))) := by
      intro j k
      have H : ∀ (p' C : ℝ), 0 ≤ C → (∀ (L : Lin d m J (r / (r - 1)))
            (Fs : Finset (Fin d → ZMod m)) (f : (Fin d → ZMod m) → ℂ),
            (∀ x, ‖f x‖ ≤ if x ∈ Fs then 1 else 0) →
            ‖form L Finset.univ f‖ ≤ C * (Fs.card : ℝ) ^ (1 / p') *
              (L.E.card : ℝ) ^ (1 - 1 / p')) →
          (2 : ℝ) ^ ((j : ℝ) + 1) * ‖∑ x ∈ E j, ∑ l, w' x l * D (fk k) x l‖ ≤
            4 * C * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (k : ℝ) *
              (((F k).card : ℝ) ^ (1 / p') * ((E j).card : ℝ) ^ (1 - 1 / p'))) := by
        intro p' C hC H
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 : ℝ) ^ ((k : ℝ) + 1) := ⟨_, rfl⟩
        have ht0 : 0 < t := by rw [ht]; positivity
        have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
        obtain ⟨h, hh⟩ : ∃ h : (Fin d → ZMod m) → ℂ, h = fun y => (t : ℂ)⁻¹ * fk k y := ⟨_, rfl⟩
        have hh1 : ∀ x, ‖h x‖ ≤ if x ∈ F k then 1 else 0 := by
          intro x
          rw [hh, hfk]
          dsimp only
          split_ifs with hx
          · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le,
              inv_mul_le_iff₀ ht0, mul_one]
            rw [hmemF] at hx
            have h3 := (hlog ‖f x‖ (norm_pos_iff.2 hx.1)).2
            rw [hx.2, ← ht] at h3
            exact h3.le
          · simp
        have h1 := H ⟨E j, N, w', hN, hw'1⟩ (F k) h hh1
        dsimp only at h1
        have e : form (⟨E j, N, w', hN, hw'1⟩ : Lin d m J (r / (r - 1))) Finset.univ h =
            (t : ℂ)⁻¹ * ∑ x ∈ E j, ∑ l, w' x l * D (fk k) x l := by
          rw [form_univ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp only
          rw [hDf, hh, hDmul]
          ring
        rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le,
          inv_mul_le_iff₀ ht0] at h1
        have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 : ℝ) ^ ((j : ℝ) + 1) by positivity)
        refine h4.trans (le_of_eq ?_)
        rw [ht, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
        ring
      have core : ∀ x C : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ C → C ≤ C₀ + C₁ →
          (1 / p - x) * ((k : ℝ) * p - (j : ℝ) * q) ≤ -(c * |(k : ℝ) * p - (j : ℝ) * q|) →
          4 * C * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (k : ℝ) *
              (((F k).card : ℝ) ^ x * ((E j).card : ℝ) ^ (1 - x))) ≤
            4 * (C₀ + C₁) * ((α k + β j) * (2 : ℝ) ^ (-(c * |(k : ℝ) * p - (j : ℝ) * q|))) := by
        intro x C hx0 hx1 hC hCC hexp
        have e : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (k : ℝ) *
              (((F k).card : ℝ) ^ x * ((E j).card : ℝ) ^ (1 - x)) =
            (α k ^ x * β j ^ (1 - x)) *
              (2 : ℝ) ^ ((1 / p - x) * ((k : ℝ) * p - (j : ℝ) * q)) := by
          have ex : (1 / p - x) * ((k : ℝ) * p - (j : ℝ) * q) =
              (j : ℝ) + (k : ℝ) - (k : ℝ) * p * x - (j : ℝ) * q * (1 - x) := by
            have e3 : (1 / p - x) * ((k : ℝ) * p - (j : ℝ) * q) =
                (k : ℝ) - (k : ℝ) * p * x - (j : ℝ) * (q / p) + (j : ℝ) * q * x := by
              have h5 : 1 / p * p = 1 := one_div_mul_cancel hp0.ne'
              linear_combination (k : ℝ) * h5
            have e4 : q / p = q - 1 := by
              rw [div_eq_iff hp0.ne']
              linear_combination -hpq
            rw [e3, e4]
            ring
          rw [hα, hβ, ex]
          dsimp only
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
            Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
            ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
            Real.rpow_sub two_pos, Real.rpow_sub two_pos, Real.rpow_add two_pos]
          have n1 : (2 : ℝ) ^ ((k : ℝ) * p * x) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
          have n2 : (2 : ℝ) ^ ((j : ℝ) * q * (1 - x)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
          rw [div_div]
          exact mul_mul_div_cancel_pair _ _ _ _ n1 n2
        have hy : α k ^ x * β j ^ (1 - x) ≤ α k + β j := by
          refine (Real.geom_mean_le_arith_mean2_weighted hx0 (by linarith) (hα0 k) (hβ0 j)
            (by ring)).trans ?_
          exact add_le_add (mul_le_of_le_one_left (hα0 k) hx1)
            (mul_le_of_le_one_left (hβ0 j) (by linarith))
        rw [e]
        refine mul_le_mul (by linarith) (mul_le_mul hy
          (Real.rpow_le_rpow_of_exponent_le one_le_two hexp) (by positivity)
          (add_nonneg (hα0 k) (hβ0 j))) ?_ (by positivity)
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hα0 k) _) (Real.rpow_nonneg (hβ0 j) _))
          (by positivity)
      have inv01 : ∀ t : ℝ, 1 < t → 0 ≤ 1 / t ∧ 1 / t ≤ 1 := by
        intro t ht
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by linarith)]
        exact ht.le
      rcases le_total 0 ((k : ℝ) * p - (j : ℝ) * q) with ht | ht
      · refine (H p₀ C₀ hC₀ fun L Fs f hf => H₀ d m J hm L Fs f hf).trans
          (core (1 / p₀) C₀ (inv01 p₀ h0).1 (inv01 p₀ h0).2 hC₀ (by linarith) ?_)
        rw [abs_of_nonneg ht, ← neg_mul]
        refine mul_le_mul_of_nonneg_right ?_ ht
        have : c ≤ 1 / p₀ - 1 / p := by rw [hc]; exact min_le_left _ _
        linarith
      · refine (H p₁ C₁ hC₁ fun L Fs f hf => H₁ d m J hm L Fs f hf).trans
          (core (1 / p₁) C₁ (inv01 p₁ (hp1.trans h')).1 (inv01 p₁ (hp1.trans h')).2 hC₁
            (by linarith) ?_)
        rw [abs_of_nonpos ht, mul_neg, neg_neg]
        refine mul_le_mul_of_nonpos_right ?_ ht
        have : c ≤ 1 / p - 1 / p₁ := by rw [hc]; exact min_le_right _ _
        linarith
    -- sum over the levels
    have hsumα : ∑ j ∈ Js, ∑ k ∈ Ks, α k * (2 : ℝ) ^ (-(c * |(k : ℝ) * p - (j : ℝ) * q|)) ≤
        S₁ := by
      rw [Finset.sum_comm]
      have h1 : ∀ k ∈ Ks, ∑ j ∈ Js, α k * (2 : ℝ) ^ (-(c * |(k : ℝ) * p - (j : ℝ) * q|)) ≤
          α k * S₁ := by
        intro k _
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (HS₁ ((k : ℝ) * p / q) Js))
          (hα0 k)
        refine Finset.sum_congr rfl fun j _ => ?_
        have e : (k : ℝ) * p - (j : ℝ) * q = -(q * ((j : ℝ) - (k : ℝ) * p / q)) := by
          rw [mul_sub, mul_div_cancel₀ _ hq0.ne', neg_sub, mul_comm q]
        rw [e, abs_neg, abs_mul, abs_of_pos hq0, mul_assoc]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hS₁ hαsum
    have hsumβ : ∑ j ∈ Js, ∑ k ∈ Ks, β j * (2 : ℝ) ^ (-(c * |(k : ℝ) * p - (j : ℝ) * q|)) ≤
        S₂ := by
      have h1 : ∀ j ∈ Js, ∑ k ∈ Ks, β j * (2 : ℝ) ^ (-(c * |(k : ℝ) * p - (j : ℝ) * q|)) ≤
          β j * S₂ := by
        intro j _
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (HS₂ ((j : ℝ) * q / p) Ks))
          (hβ0 j)
        refine Finset.sum_congr rfl fun k _ => ?_
        have e : (k : ℝ) * p - (j : ℝ) * q = p * ((k : ℝ) - (j : ℝ) * q / p) := by
          rw [mul_sub, mul_div_cancel₀ _ hp0.ne', mul_comm p]
        rw [e, abs_mul, abs_of_pos hp0, mul_assoc]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hS₂ hβsum
    have hsum0 : 0 ≤ ∑ x, g x * Φ f x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hg x) (hΦ0 f x)
    have hnorm : ∑ x, g x * Φ f x ≤ ∑ j ∈ Js, ∑ k ∈ Ks,
        4 * (C₀ + C₁) * ((α k + β j) * (2 : ℝ) ^ (-(c * |(k : ℝ) * p - (j : ℝ) * q|))) := by
      have h1 : ‖((∑ x, g x * Φ f x : ℝ) : ℂ)‖ = ∑ x, g x * Φ f x := by
        rw [Complex.norm_real, Real.norm_of_nonneg hsum0]
      rw [← h1, htotal]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hterm j k
    refine hnorm.trans ?_
    simp only [← Finset.mul_sum]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hKc]
    exact mul_le_mul_of_nonneg_left (add_le_add hsumα hsumβ) (by positivity)
  -- duality
  have unit : ∀ f : (Fin d → ZMod m) → ℂ, ∑ x, ‖f x‖ ^ p ≤ 1 → ∑ x, Φ f x ^ p ≤ Kc ^ p := by
    intro f hf
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ x, Φ f x ^ p := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hΦ0 f x) _
    rw [← hS]
    rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0]
      exact Real.rpow_nonneg hKc0 _
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = S ^ (1 / p) := ⟨_, rfl⟩
    have hB0 : 0 < B := by rw [hB]; exact Real.rpow_pos_of_pos h0 _
    have hBp : B ^ p = S := by
      rw [hB, ← Real.rpow_mul hS0, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hB1 : B ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hB0 _).ne'
    have h1 := para f hf (fun x => Φ f x ^ (p - 1) / B ^ (p - 1))
      (fun x => div_nonneg (Real.rpow_nonneg (hΦ0 f x) _) (Real.rpow_nonneg hB0.le _)) (by
        have e : ∀ x, (Φ f x ^ (p - 1) / B ^ (p - 1)) ^ q = Φ f x ^ p / S := by
          intro x
          rw [Real.div_rpow (Real.rpow_nonneg (hΦ0 f x) _) (Real.rpow_nonneg hB0.le _),
            ← Real.rpow_mul (hΦ0 f x), ← Real.rpow_mul hB0.le, hpq, hBp]
        simp only [e]
        rw [← Finset.sum_div, ← hS, div_self h0.ne'])
    have h2 : ∑ x, Φ f x ^ (p - 1) / B ^ (p - 1) * Φ f x = B := by
      have e : ∀ x, Φ f x ^ (p - 1) / B ^ (p - 1) * Φ f x = Φ f x ^ p / B ^ (p - 1) := by
        intro x
        have h3 := Real.rpow_add' (hΦ0 f x) (y := p - 1) (z := 1)
          (by rw [sub_add_cancel]; exact hp0.ne')
        rw [sub_add_cancel, Real.rpow_one] at h3
        rw [h3]
        ring
      simp only [e]
      rw [← Finset.sum_div, ← hS, ← hBp, Real.rpow_sub hB0, Real.rpow_one,
        div_div_cancel₀ (Real.rpow_pos_of_pos hB0 _).ne']
    rw [h2] at h1
    rw [← hBp]
    exact Real.rpow_le_rpow hB0.le h1 hp0.le
  -- rescaling
  simp only [hLHS]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ x, ‖f x‖ ^ p := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  rw [← hT]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = T ^ (1 / p) := ⟨_, rfl⟩
  have hAp : A ^ p = T := by
    rw [hA, ← Real.rpow_mul hT0, one_div_mul_cancel hp0.ne', Real.rpow_one]
  rcases hT0.eq_or_lt with h0 | h0
  · have hf0 : f = fun y => 0 * f y := by
      funext y
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
        Real.rpow_nonneg (norm_nonneg (f x)) p).1 (hT.symm.trans h0.symm) y (Finset.mem_univ _)
      rw [Real.rpow_eq_zero (norm_nonneg _) hp0.ne', norm_eq_zero] at h1
      rw [h1, mul_zero]
    have hz : ∀ x, Φ f x = 0 := by
      intro x
      have e : ∀ l, D f x l = 0 := fun l => by
        rw [hf0, hDmul, zero_mul]
      rw [hΦ]
      dsimp only
      simp only [e, norm_zero, Real.zero_rpow hr0.ne', Finset.sum_const_zero]
      exact Real.zero_rpow (one_div_pos.2 hr0).ne'
    simp only [hz, Real.zero_rpow hp0.ne', Finset.sum_const_zero]
    rw [← h0, mul_zero]
  have hA0 : 0 < A := by rw [hA]; exact Real.rpow_pos_of_pos h0 _
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : (Fin d → ZMod m) → ℂ, f₁ = fun y => (A : ℂ)⁻¹ * f y := ⟨_, rfl⟩
  have hf1 : ∑ x, ‖f₁ x‖ ^ p ≤ 1 := by
    have e : ∀ x, ‖f₁ x‖ ^ p = ‖f x‖ ^ p / T := by
      intro x
      rw [hf₁]
      dsimp only
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hA0.le,
        inv_mul_eq_div, Real.div_rpow (norm_nonneg _) hA0.le, hAp]
    simp only [e]
    rw [← Finset.sum_div, ← hT, div_self h0.ne']
  have hff : f = fun y => (A : ℂ) * f₁ y := by
    funext y
    have : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
    rw [hf₁]
    dsimp only
    rw [mul_inv_cancel_left₀ this]
  have hΦs : ∀ x, Φ f x = A * Φ f₁ x := by
    intro x
    have e : ∀ l, ‖D f x l‖ ^ r = A ^ r * ‖D f₁ x l‖ ^ r := fun l => by
      conv_lhs => rw [hff]
      rw [hDmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le,
        Real.mul_rpow hA0.le (norm_nonneg _)]
    rw [hΦ]
    dsimp only
    simp only [e]
    rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA0.le,
      mul_one_div_cancel hr0.ne', Real.rpow_one]
  have e : ∀ x, Φ f x ^ p = T * Φ f₁ x ^ p := fun x => by
    rw [hΦs, Real.mul_rpow hA0.le (hΦ0 _ _), hAp]
  simp only [e]
  rw [← Finset.mul_sum, mul_comm (Kc ^ p)]
  exact mul_le_mul_of_nonneg_left (unit f₁ hf1) hT0

end CompactVariation

#print axioms CompactVariation.slaby_all
#print axioms CompactVariation.mocny
