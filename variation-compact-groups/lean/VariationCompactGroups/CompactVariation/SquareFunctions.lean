import VariationCompactGroups.CompactVariation.Interface
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Positive part: square functions

Paper: `variation-compact-groups.tex`, Part I, §3, Lemma 3.1.

Model: `G = (ℤ/m)^d`, counting measure; `δ_j` depends only on the digits `k ≤ j`, and `W_j δ_j (x)`
is `W` applied to `t ↦ δ_j (update x j t)` at the point `x_j`. `W` and its properties are provided
by `CompactVariation.Maj`. Main theorem: `CompactVariation.kwadratowe`.
-/

open scoped ENNReal
open Function

noncomputable section

namespace CompactVariation

namespace Kwadratowe

/-- `Φ(a, t) = (a² + t²)^α - (a²)^α`, `α = q/2`. -/
def fi (α a t : ℝ) : ℝ := (a ^ 2 + t ^ 2) ^ α - (a ^ 2) ^ α

/-- The increment of the concave function `x ↦ x^α` decreases. -/
theorem przyrost {α X Y h : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hX : 0 ≤ X) (hXY : X ≤ Y) (hh : 0 ≤ h) :
    (Y + h) ^ α - Y ^ α ≤ (X + h) ^ α - X ^ α := by
  rcases hh.eq_or_lt with rfl | hh'
  · simp
  have hD : 0 < Y + h - X := by linarith
  set l : ℝ := h / (Y + h - X) with hl
  have hl0 : 0 ≤ l := div_nonneg hh hD.le
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one hD]
    linarith
  have hlD : l * (Y + h - X) = h := by
    rw [hl]
    exact div_mul_cancel₀ _ hD.ne'
  have hc := Real.concaveOn_rpow h0 h1
  have hA : X ∈ Set.Ici (0 : ℝ) := hX
  have hB : Y + h ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ Y + h
    linarith
  have e1 := hc.2 hA hB hl0 (sub_nonneg.2 hl1) (by ring)
  have e2 := hc.2 hA hB (sub_nonneg.2 hl1) hl0 (by ring)
  have c1 : l • X + (1 - l) • (Y + h) = Y := by
    simp only [smul_eq_mul]
    linear_combination (-1 : ℝ) * hlD
  have c2 : (1 - l) • X + l • (Y + h) = X + h := by
    simp only [smul_eq_mul]
    linear_combination hlD
  rw [c1] at e1
  rw [c2] at e2
  simp only [smul_eq_mul] at e1 e2
  linarith

theorem fi_anti {α a b t : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    fi α b t ≤ fi α a t :=
  przyrost h0 h1 (sq_nonneg a) (pow_le_pow_left₀ ha hab 2) (sq_nonneg t)

theorem fi_mono {α a s t : ℝ} (h0 : 0 ≤ α) (hs : 0 ≤ s) (hst : s ≤ t) : fi α a s ≤ fi α a t := by
  unfold fi
  refine sub_le_sub_right (Real.rpow_le_rpow (by positivity) ?_ h0) _
  exact add_le_add_right (pow_le_pow_left₀ hs hst 2) _

theorem fi_le_gora {α a t : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (ha : 0 < a) :
    fi α a t ≤ (a ^ 2) ^ (α - 1) * t ^ 2 := by
  have hA : 0 < a ^ 2 := by positivity
  have hs : -1 ≤ t ^ 2 / a ^ 2 := le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
  have hb := rpow_one_add_le_one_add_mul_self hs h0 h1
  have e : a ^ 2 + t ^ 2 = a ^ 2 * (1 + t ^ 2 / a ^ 2) := by
    field_simp
  have h2 : (a ^ 2 + t ^ 2) ^ α ≤ (a ^ 2) ^ α * (1 + α * (t ^ 2 / a ^ 2)) := by
    rw [e, Real.mul_rpow hA.le (by positivity)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have h3 : (a ^ 2) ^ α * (1 + α * (t ^ 2 / a ^ 2)) =
      (a ^ 2) ^ α + α * ((a ^ 2) ^ (α - 1) * t ^ 2) := by
    rw [Real.rpow_sub_one hA.ne']
    field_simp
  have h4 : α * ((a ^ 2) ^ (α - 1) * t ^ 2) ≤ (a ^ 2) ^ (α - 1) * t ^ 2 :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) (sq_nonneg _)) h1
  unfold fi
  linarith

theorem fi_le_pot {α a t : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : fi α a t ≤ (t ^ 2) ^ α := by
  have := Real.rpow_add_le_add_rpow (sq_nonneg a) (sq_nonneg t) h0 h1
  unfold fi
  linarith

theorem le_fi {α a t : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (ha : 0 < a) :
    α * ((a ^ 2 + t ^ 2) ^ (α - 1) * t ^ 2) ≤ fi α a t := by
  have hX : 0 < a ^ 2 + t ^ 2 := by positivity
  set X := a ^ 2 + t ^ 2 with hXdef
  have hs : -1 ≤ -(t ^ 2 / X) := by
    have : t ^ 2 / X ≤ 1 := by
      rw [div_le_one hX, hXdef]
      exact le_add_of_nonneg_left (sq_nonneg _)
    linarith
  have hb := rpow_one_add_le_one_add_mul_self hs h0 h1
  have e : a ^ 2 = X * (1 + -(t ^ 2 / X)) := by
    rw [mul_add, mul_neg, mul_div_cancel₀ _ hX.ne', hXdef]
    ring
  have h2 : (a ^ 2) ^ α ≤ X ^ α * (1 + α * -(t ^ 2 / X)) := by
    rw [e, Real.mul_rpow hX.le (by linarith)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have h3 : X ^ α * (1 + α * -(t ^ 2 / X)) = X ^ α - α * (X ^ (α - 1) * t ^ 2) := by
    rw [Real.rpow_sub_one hX.ne']
    field_simp
    ring
  unfold fi
  rw [← hXdef]
  linarith

/-- `min(a^{q-2} t², t^q) ≤ 4 Φ(a, t)`, written by cases. -/
theorem male_le_fi {α a t : ℝ} (h0 : 1 / 2 ≤ α) (h1 : α ≤ 1) (ha : 0 < a) (ht : 0 ≤ t) :
    (if t ≤ a then (a ^ 2) ^ (α - 1) * t ^ 2 else (t ^ 2) ^ α) ≤ 4 * fi α a t := by
  set M : ℝ := max (a ^ 2) (t ^ 2) with hM
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hval : (if t ≤ a then (a ^ 2) ^ (α - 1) * t ^ 2 else (t ^ 2) ^ α) =
      M ^ (α - 1) * t ^ 2 := by
    split_ifs with h
    · rw [hM, max_eq_left (pow_le_pow_left₀ ht h 2)]
    · have hat : a < t := lt_of_not_ge h
      have ht2 : 0 < t ^ 2 := by
        have : 0 < t := ha.trans hat
        positivity
      rw [hM, max_eq_right (pow_le_pow_left₀ ha.le hat.le 2), Real.rpow_sub_one ht2.ne',
        div_mul_cancel₀ _ ht2.ne']
  have hsum : a ^ 2 + t ^ 2 ≤ 2 * M := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have h2 : (2 * M) ^ (α - 1) ≤ (a ^ 2 + t ^ 2) ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hsum (by linarith)
  have h3 : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (α - 1) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4 : (2 : ℝ)⁻¹ * M ^ (α - 1) ≤ (a ^ 2 + t ^ 2) ^ (α - 1) := by
    refine le_trans ?_ h2
    rw [Real.mul_rpow (by norm_num) hM0.le]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 := le_fi (t := t) (by linarith : (0 : ℝ) ≤ α) h1 ha
  have h6 : (1 / 4 : ℝ) * (M ^ (α - 1) * t ^ 2) ≤ α * ((a ^ 2 + t ^ 2) ^ (α - 1) * t ^ 2) := by
    have h7 : (2 : ℝ)⁻¹ * M ^ (α - 1) * t ^ 2 ≤ (a ^ 2 + t ^ 2) ^ (α - 1) * t ^ 2 :=
      mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    have h8 : (0 : ℝ) ≤ M ^ (α - 1) * t ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have h9 := mul_le_mul h0 h7 (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (sq_nonneg _)) (by linarith : (0 : ℝ) ≤ α)
    nlinarith
  rw [hval]
  linarith

theorem fi_dodaj {α a s s' : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (ha : 0 < a) (hs : 0 ≤ s)
    (hs' : 0 ≤ s') :
    fi α a (s + s') ≤ 4 * ((a ^ 2) ^ (α - 1) * s ^ 2 + (s' ^ 2) ^ α) := by
  have hA : 0 ≤ (a ^ 2) ^ (α - 1) * s ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hB : 0 ≤ (s' ^ 2) ^ α := by positivity
  rcases le_total s' s with h | h
  · refine (fi_le_gora h0 h1 ha).trans ?_
    have h2 : (s + s') ^ 2 ≤ 4 * s ^ 2 := by
      have := pow_le_pow_left₀ (add_nonneg hs hs') (show s + s' ≤ 2 * s by linarith) 2
      nlinarith
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (a ^ 2) ^ (α - 1) by positivity)
    nlinarith
  · refine (fi_le_pot h0 h1).trans ?_
    have h2 : (s + s') ^ 2 ≤ 4 * s' ^ 2 := by
      have := pow_le_pow_left₀ (add_nonneg hs hs') (show s + s' ≤ 2 * s' by linarith) 2
      nlinarith
    have h3 := Real.rpow_le_rpow (sq_nonneg _) h2 h0
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _)] at h3
    have h4 : (4 : ℝ) ^ α ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num) h1
      rwa [Real.rpow_one] at this
    have h5 := mul_le_mul_of_nonneg_right h4 hB
    linarith

/-- The estimate on one fibre (one copy of `ℤ/m`). -/
theorem wlokno {m : ℕ} [NeZero m] {r q C : ℝ} {W : (ZMod m → ℂ) → ZMod m → ℝ}
    (hW : Maj m r q C W) (hq1 : 1 < q) (hq2 : q ≤ 2) (hC : 0 ≤ C) {a : ℝ} (ha : 0 < a)
    (δ : ZMod m → ℂ) :
    ∑ u, fi (q / 2) a (W δ u) ≤ 16 * C * ∑ u, fi (q / 2) a ‖δ u‖ := by
  set α := q / 2 with hα
  have hα0 : 1 / 2 ≤ α := by linarith
  have hα1 : α ≤ 1 := by linarith
  have hα00 : (0 : ℝ) ≤ α := by linarith
  set δ' : ZMod m → ℂ := fun u => if ‖δ u‖ ≤ a then δ u else 0 with hδ'
  set δ'' : ZMod m → ℂ := fun u => if ‖δ u‖ ≤ a then 0 else δ u with hδ''
  have hsplit : δ = δ' + δ'' := by
    funext u
    simp only [Pi.add_apply, hδ', hδ'']
    split_ifs <;> simp
  have hpow : ∀ w : ℝ, 0 ≤ w → (w ^ 2) ^ α = w ^ q := by
    intro w hw
    rw [← Real.rpow_natCast w 2, ← Real.rpow_mul hw]
    congr 1
    rw [hα]
    push_cast
    ring
  have hpt : ∀ u, fi α a (W δ u) ≤
      4 * ((a ^ 2) ^ (α - 1) * W δ' u ^ 2 + W δ'' u ^ q) := by
    intro u
    have h1 : W δ u ≤ W δ' u + W δ'' u := by
      conv_lhs => rw [hsplit]
      exact hW.add _ _ _
    refine (fi_mono hα00 (hW.nonneg _ _) h1).trans ?_
    rw [← hpow _ (hW.nonneg δ'' u)]
    exact fi_dodaj hα00 hα1 ha (hW.nonneg _ _) (hW.nonneg _ _)
  have hA : (0 : ℝ) ≤ (a ^ 2) ^ (α - 1) := by positivity
  have hsmall : ∀ u, (a ^ 2) ^ (α - 1) * ‖δ' u‖ ^ 2 + ‖δ'' u‖ ^ q ≤ 4 * fi α a ‖δ u‖ := by
    intro u
    refine le_trans (le_of_eq ?_) (male_le_fi hα0 hα1 ha (norm_nonneg (δ u)))
    simp only [hδ', hδ'']
    split_ifs with h
    · rw [norm_zero, Real.zero_rpow (by linarith : q ≠ 0), add_zero]
    · rw [norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, hpow _ (norm_nonneg _)]
  calc ∑ u, fi α a (W δ u)
      ≤ ∑ u, 4 * ((a ^ 2) ^ (α - 1) * W δ' u ^ 2 + W δ'' u ^ q) :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = 4 * ((a ^ 2) ^ (α - 1) * ∑ u, W δ' u ^ 2 + ∑ u, W δ'' u ^ q) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 4 * ((a ^ 2) ^ (α - 1) * (C * ∑ u, ‖δ' u‖ ^ 2) + C * ∑ u, ‖δ'' u‖ ^ q) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ (hW.bd δ'')) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hW.bd2 δ') hA
    _ = 4 * C * ∑ u, ((a ^ 2) ^ (α - 1) * ‖δ' u‖ ^ 2 + ‖δ'' u‖ ^ q) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ ≤ 4 * C * ∑ u, 4 * fi α a ‖δ u‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hsmall u) (by positivity)
    _ = 16 * C * ∑ u, fi α a ‖δ u‖ := by
        rw [← Finset.mul_sum]
        ring

theorem sum_wlokno {d m : ℕ} [NeZero m] (j : Fin d) (g : (Fin d → ZMod m) → ℝ) :
    ∑ x, ∑ u, g (update x j u) = (m : ℝ) * ∑ x, g x := by
  have hinv : Involutive fun p : (Fin d → ZMod m) × ZMod m => (update p.1 j p.2, p.1 j) := by
    intro p
    simp
  have h1 : ∑ p : (Fin d → ZMod m) × ZMod m, g (update p.1 j p.2) =
      ∑ p : (Fin d → ZMod m) × ZMod m, g p.1 :=
    Equiv.sum_comp (hinv.toPerm _) fun p => g p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ∑ _y : ZMod m, g x = (m : ℝ) * g x
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

theorem sum_le_of_wlokno {d m : ℕ} [NeZero m] (j : Fin d) (g h : (Fin d → ZMod m) → ℝ) (K : ℝ)
    (H : ∀ x, ∑ u, g (update x j u) ≤ K * ∑ u, h (update x j u)) :
    ∑ x, g x ≤ K * ∑ x, h x := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h1 : ∑ x, ∑ u, g (update x j u) ≤ K * ∑ x, ∑ u, h (update x j u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => H x
  rw [sum_wlokno, sum_wlokno, mul_left_comm] at h1
  exact le_of_mul_le_mul_left h1 hm

end Kwadratowe

open Kwadratowe

/-- **Lemma 3.1** (square functions). -/
theorem kwadratowe {r q C : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (hC : 0 ≤ C) : ∃ C', 0 ≤ C' ∧
    ∀ (d m : ℕ) [NeZero m] (W : (ZMod m → ℂ) → ZMod m → ℝ), Maj m r q C W →
    ∀ δ : Fin d → (Fin d → ZMod m) → ℂ,
      (∀ j x y, (∀ k ≤ j, x k = y k) → δ j x = δ j y) →
      ∑ x, (∑ j, W (fun t => δ j (update x j t)) (x j) ^ 2) ^ (q / 2) ≤
        C' * ∑ x, (∑ j, ‖δ j x‖ ^ 2) ^ (q / 2) := by
  refine ⟨1 + 16 * C, by positivity, fun d m _ W hW δ hδ => ?_⟩
  set α := q / 2 with hα
  have hα00 : (0 : ℝ) ≤ α := by linarith
  have hα1 : α ≤ 1 := by linarith
  have hα0 : 0 < α := by linarith
  set y : Fin d → (Fin d → ZMod m) → ℝ := fun j x =>
    W (fun t => δ j (update x j t)) (x j) with hy
  have hy0 : ∀ j x, 0 ≤ y j x := fun j x => hW.nonneg _ _
  -- `y_j` depends only on the digits `≤ j`
  have hym : ∀ j x x', (∀ k ≤ j, x k = x' k) → y j x = y j x' := by
    intro j x x' h
    have h1 : (fun t => δ j (update x j t)) = fun t => δ j (update x' j t) := by
      funext t
      refine hδ j _ _ fun k hk => ?_
      rcases hk.eq_or_lt with rfl | hk'
      · rw [update_self, update_self]
      · rw [update_of_ne hk'.ne, update_of_ne hk'.ne, h k hk]
    simp only [hy, h1, h j le_rfl]
  set N : ℝ := (Fintype.card (Fin d → ZMod m) : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  change ∑ x, (∑ j, y j x ^ 2) ^ α ≤ (1 + 16 * C) * ∑ x, (∑ j, ‖δ j x‖ ^ 2) ^ α
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε : ℝ := (η / N) ^ α⁻¹ with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (div_pos hη hN0) _
  have hεα : ε ^ α = η / N := by
    rw [hε, Real.rpow_inv_rpow (div_pos hη hN0).le hα0.ne']
  -- partial sums
  set S : ℕ → (Fin d → ZMod m) → ℝ := fun n x =>
    ε + ∑ i : Fin d, if (i : ℕ) < n then ‖δ i x‖ ^ 2 + y i x ^ 2 else 0 with hS
  set B : ℕ → (Fin d → ZMod m) → ℝ := fun n x =>
    ε + ∑ i : Fin d, if (i : ℕ) < n then ‖δ i x‖ ^ 2 else 0 with hB
  have hstep : ∀ (c : Fin d → ℝ) (j : Fin d),
      (∑ i : Fin d, if (i : ℕ) < (j : ℕ) + 1 then c i else 0) =
        (∑ i : Fin d, if (i : ℕ) < (j : ℕ) then c i else 0) + c j := by
    intro c j
    have h1 : c j = ∑ i : Fin d, if i = j then c i else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ j c, ite_eq_left (Finset.mem_univ _)]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · have : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      rw [ite_eq_right hij, add_zero]
      exact if_congr (by omega) rfl rfl
  have hSs : ∀ (j : Fin d) x, S ((j : ℕ) + 1) x = S j x + (‖δ j x‖ ^ 2 + y j x ^ 2) := by
    intro j x
    simp only [hS]
    rw [hstep (fun i => ‖δ i x‖ ^ 2 + y i x ^ 2) j, add_assoc]
  have hBs : ∀ (j : Fin d) x, B ((j : ℕ) + 1) x = B j x + ‖δ j x‖ ^ 2 := by
    intro j x
    simp only [hB]
    rw [hstep (fun i => ‖δ i x‖ ^ 2) j, add_assoc]
  have hBpos : ∀ n x, 0 < B n x := fun n x =>
    add_pos_of_pos_of_nonneg hε0 (Finset.sum_nonneg fun i _ => by
      split_ifs
      · positivity
      · exact le_rfl)
  have hBS : ∀ n x, B n x ≤ S n x := by
    intro n x
    simp only [hS, hB]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_rfl
  have hSpos : ∀ n x, 0 < S n x := fun n x => (hBpos n x).trans_le (hBS n x)
  have hsq : ∀ n x, Real.sqrt (S n x) ^ 2 = S n x := fun n x => Real.sq_sqrt (hSpos n x).le
  have hsqB : ∀ n x, Real.sqrt (B n x) ^ 2 = B n x := fun n x => Real.sq_sqrt (hBpos n x).le
  -- `S_j` depends only on the digits `< j`
  have hSm : ∀ (j : Fin d) x u, S j (update x j u) = S j x := by
    intro j x u
    simp only [hS]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · have h1 : ∀ k ≤ i, update x j u k = x k := fun k hk =>
        update_of_ne (ne_of_lt (lt_of_le_of_lt hk (Fin.lt_def.2 h))) _ _
      rw [hδ i _ _ h1, hym i _ _ h1]
    · rfl
  -- one level
  have hlevel : ∀ j : Fin d,
      ∑ x, (S ((j : ℕ) + 1) x ^ α - S j x ^ α) ≤
        (1 + 16 * C) * ∑ x, (B ((j : ℕ) + 1) x ^ α - B j x ^ α) := by
    intro j
    have h1 : ∀ x, S ((j : ℕ) + 1) x ^ α - S j x ^ α ≤
        fi α (Real.sqrt (S j x)) ‖δ j x‖ + fi α (Real.sqrt (S j x)) (y j x) := by
      intro x
      have h2 := przyrost (α := α) (X := S j x) (Y := S j x + ‖δ j x‖ ^ 2) (h := y j x ^ 2)
        hα00 hα1 (hSpos _ _).le (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
      unfold fi
      rw [hsq, hSs, ← add_assoc]
      linarith
    have h3 : ∑ x, fi α (Real.sqrt (S j x)) (y j x) ≤
        16 * C * ∑ x, fi α (Real.sqrt (S j x)) ‖δ j x‖ := by
      refine sum_le_of_wlokno j _ _ _ fun x => ?_
      have h4 : ∀ u, y j (update x j u) = W (fun t => δ j (update x j t)) u := by
        intro u
        simp only [hy, update_idem, update_self]
      simp only [hSm, h4]
      exact wlokno hW hq1 hq2 hC (Real.sqrt_pos.2 (hSpos _ _)) fun t => δ j (update x j t)
    have h5 : ∑ x, fi α (Real.sqrt (S j x)) ‖δ j x‖ ≤
        ∑ x, (B ((j : ℕ) + 1) x ^ α - B j x ^ α) := by
      refine Finset.sum_le_sum fun x _ => ?_
      refine (fi_anti hα00 hα1 (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hBS j x))).trans
        (le_of_eq ?_)
      unfold fi
      rw [hsqB, hBs]
    calc ∑ x, (S ((j : ℕ) + 1) x ^ α - S j x ^ α)
        ≤ ∑ x, (fi α (Real.sqrt (S j x)) ‖δ j x‖ + fi α (Real.sqrt (S j x)) (y j x)) :=
          Finset.sum_le_sum fun x _ => h1 x
      _ = ∑ x, fi α (Real.sqrt (S j x)) ‖δ j x‖ + ∑ x, fi α (Real.sqrt (S j x)) (y j x) :=
          Finset.sum_add_distrib
      _ ≤ (1 + 16 * C) * ∑ x, fi α (Real.sqrt (S j x)) ‖δ j x‖ := by
          rw [add_mul, one_mul]
          exact add_le_add le_rfl h3
      _ ≤ (1 + 16 * C) * ∑ x, (B ((j : ℕ) + 1) x ^ α - B j x ^ α) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
  -- telescoping sum
  have htel : ∀ f : ℕ → ℝ, ∑ j : Fin d, (f ((j : ℕ) + 1) - f j) = f d - f 0 := by
    intro f
    rw [Fin.sum_univ_eq_sum_range (fun n => f (n + 1) - f n), Finset.sum_range_sub]
  have hmain : ∑ x, (S d x ^ α - S 0 x ^ α) ≤ (1 + 16 * C) * ∑ x, (B d x ^ α - B 0 x ^ α) := by
    have e1 : ∑ x, (S d x ^ α - S 0 x ^ α) =
        ∑ j : Fin d, ∑ x, (S ((j : ℕ) + 1) x ^ α - S j x ^ α) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (htel fun n => S n x ^ α).symm
    have e2 : ∑ x, (B d x ^ α - B 0 x ^ α) =
        ∑ j : Fin d, ∑ x, (B ((j : ℕ) + 1) x ^ α - B j x ^ α) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (htel fun n => B n x ^ α).symm
    rw [e1, e2, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hlevel j
  have h0S : ∀ x, S 0 x = ε := fun x => by simp [hS]
  have h0B : ∀ x, B 0 x = ε := fun x => by simp [hB]
  have hdS : ∀ x, S d x = ε + ∑ i, (‖δ i x‖ ^ 2 + y i x ^ 2) := fun x => by
    simp only [hS]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ite_eq_left i.isLt
  have hdB : ∀ x, B d x = ε + ∑ i, ‖δ i x‖ ^ 2 := fun x => by
    simp only [hB]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ite_eq_left i.isLt
  have hlow : ∀ x, (∑ j, y j x ^ 2) ^ α ≤ (S d x ^ α - S 0 x ^ α) + η / N := by
    intro x
    rw [h0S, hεα, sub_add_cancel, hdS]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hα00
    refine le_add_of_nonneg_of_le hε0.le (Finset.sum_le_sum fun i _ => ?_)
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hup : ∀ x, B d x ^ α - B 0 x ^ α ≤ (∑ j, ‖δ j x‖ ^ 2) ^ α := by
    intro x
    rw [h0B, hdB]
    have := Real.rpow_add_le_add_rpow hε0.le
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖δ i x‖) hα00 hα1
    linarith
  calc ∑ x, (∑ j, y j x ^ 2) ^ α
      ≤ ∑ x, ((S d x ^ α - S 0 x ^ α) + η / N) := Finset.sum_le_sum fun x _ => hlow x
    _ = ∑ x, (S d x ^ α - S 0 x ^ α) + η := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN,
          mul_div_cancel₀ _ hN0.ne']
    _ ≤ (1 + 16 * C) * ∑ x, (∑ j, ‖δ j x‖ ^ 2) ^ α + η := by
        refine add_le_add (hmain.trans ?_) le_rfl
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hup x) (by positivity)

end CompactVariation

#print axioms CompactVariation.kwadratowe
