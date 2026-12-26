import VariationCompactGroups.CompactVariation.Kernels

/-!
# Positive part: modulation

Paper: `variation-compact-groups.tex`, Part I, §1, proof of Lemma 1.2, step (iii): (1.4), (1.5),
(1.6). UNCONDITIONAL.

* `CompactVariation.modulacja`: (1.4), multiplication by `e(Mh/m)`, `|h| ≤ 5R`, does not spoil the
  `r`-variation of a spectrum at distance more than `R/2` from zero;
* `CompactVariation.przesuniecie`: (1.6), passage from the point `v` to a point `u'`,
  `|u' - v| ≤ 5R`, with averages in `ℓ^s`, `s > r'`.
-/

open MeasureTheory Finset
open scoped ENNReal ComplexConjugate Real

noncomputable section

namespace CompactVariation

namespace Modulacja

open Jadra

variable {m : ℕ} [NeZero m]

/-! ## The Fejér kernel on `ℤ/m` -/

theorem sum_charZ (k : ZMod m) : ∑ x, GroupBasis.charZ m k x = if k = 0 then (m : ℂ) else 0 := by
  have e : ∀ x, GroupBasis.charZ m k x = ZMod.stdAddChar (x * k) := fun x => by
    rw [mul_comm]
    rfl
  simp_rw [e]
  rw [AddChar.sum_mulShift k (ZMod.isPrimitive_stdAddChar m), ZMod.card]
  split_ifs <;> simp

theorem conj_charZ (k x : ZMod m) : conj (GroupBasis.charZ m k x) = GroupBasis.charZ m (-k) x := by
  rw [GroupBasis.charZ, GroupBasis.charZ, neg_mul, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- `Φ(x) = |∑_{j<n} e(jx/m)|^2 / (mn)`. -/
def fej (n : ℕ) (x : ZMod m) : ℝ :=
  ‖∑ j ∈ range n, GroupBasis.charZ m (j : ZMod m) x‖ ^ 2 / (m * n)

theorem fej_nonneg (n : ℕ) (x : ZMod m) : 0 ≤ fej n x := by
  unfold fej
  positivity

theorem sum_fej_charZ (n : ℕ) (t : ZMod m) :
    ∑ x, (fej n x : ℂ) * GroupBasis.charZ m (-t) x =
      (∑ j ∈ range n, ∑ k ∈ range n,
        if (j : ZMod m) + -(k : ZMod m) + -t = 0 then (m : ℂ) else 0) / (m * n) := by
  have e : ∀ x : ZMod m, (fej n x : ℂ) * GroupBasis.charZ m (-t) x =
      (∑ j ∈ range n, ∑ k ∈ range n,
        GroupBasis.charZ m ((j : ZMod m) + -(k : ZMod m) + -t) x) / (m * n) := by
    intro x
    rw [fej, Complex.ofReal_div, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum,
      div_mul_eq_mul_div, sum_mul]
    push_cast
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [conj_charZ, ← charZ_add_left, ← charZ_add_left]
  rw [sum_congr rfl fun x _ => e x, ← sum_div, sum_comm]
  refine congrArg (· / _) (sum_congr rfl fun j _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_charZ _

theorem sum_fej {n : ℕ} (hn : 0 < n) (hnm : n ≤ m) : ∑ x : ZMod m, fej n x = 1 := by
  apply Complex.ofReal_injective
  have h := sum_fej_charZ (m := m) n 0
  have h0 : ∀ x : ZMod m, GroupBasis.charZ m (-0) x = 1 := fun x => by simp [GroupBasis.charZ]
  simp only [h0, mul_one] at h
  rw [Complex.ofReal_sum, h, Complex.ofReal_one]
  have e : ∀ j ∈ range n, (∑ k ∈ range n,
      if (j : ZMod m) + -(k : ZMod m) + -0 = 0 then (m : ℂ) else 0) = m := by
    intro j hj
    have e1 : ∀ k ∈ range n, (if (j : ZMod m) + -(k : ZMod m) + -0 = 0 then (m : ℂ) else 0) =
        if j = k then (m : ℂ) else 0 := by
      intro k hk
      refine if_congr ?_ rfl rfl
      rw [neg_zero, add_zero, ← sub_eq_add_neg, sub_eq_zero]
      constructor
      · intro h
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ((mem_range.1 hj).trans_le hnm),
          ZMod.val_natCast_of_lt ((mem_range.1 hk).trans_le hnm)] at this
      · rintro rfl
        rfl
    rw [sum_congr rfl e1, sum_ite_eq (range n) j, ite_eq_left hj]
  rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul, mul_comm (m : ℂ)]
  refine div_self (mul_ne_zero ?_ ?_)
  · exact_mod_cast hn.ne'
  · exact_mod_cast NeZero.ne m

theorem sum_fej_charZ_eq_zero {n : ℕ} {t : ZMod m} (ht : n ≤ absZ t) :
    ∑ x, (fej n x : ℂ) * GroupBasis.charZ m (-t) x = 0 := by
  rw [sum_fej_charZ]
  have e : ∀ j ∈ range n, ∀ k ∈ range n,
      (if (j : ZMod m) + -(k : ZMod m) + -t = 0 then (m : ℂ) else 0) = 0 := by
    intro j hj k hk
    refine ite_eq_right fun h => ?_
    have h1 : ((t.valMinAbs : ℤ) : ZMod m) = (((j : ℤ) - k : ℤ) : ZMod m) := by
      rw [ZMod.coe_valMinAbs]
      push_cast
      rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_zero] at h
      exact h.symm
    have h2 := ZMod.natAbs_min_of_le_div_two m _ _ h1 (ZMod.natAbs_valMinAbs_le t)
    rw [mem_range] at hj hk
    unfold absZ at ht
    omega
  rw [sum_eq_zero fun j hj => sum_eq_zero (e j hj), zero_div]

theorem fej_le {n : ℕ} (hn : 0 < n) {x : ZMod m} (hx : x ≠ 0) :
    fej n x ≤ m / (4 * n * (absZ x : ℝ) ^ 2) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hX := absZ_pos hx
  have hw : GroupBasis.charZ m x 1 ≠ 1 := sub_ne_zero.1 (charZ_one_ne_one hx)
  have e : ∑ j ∈ range n, GroupBasis.charZ m (j : ZMod m) x =
      (GroupBasis.charZ m x 1 ^ n - 1) / (GroupBasis.charZ m x 1 - 1) := by
    rw [← geom_sum_eq hw]
    exact sum_congr rfl fun j _ => by rw [charZ_comm, charZ_natCast]
  have h1 : ‖∑ j ∈ range n, GroupBasis.charZ m (j : ZMod m) x‖ ≤ m / (2 * absZ x) := by
    rw [e, norm_div]
    have h2 : ‖GroupBasis.charZ m x 1 ^ n - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_charZ, one_pow, norm_one]
      norm_num
    have h3 := le_norm_charZ_sub_one x
    refine (div_le_div₀ (by norm_num) h2 (by positivity) h3).trans_eq ?_
    field_simp
    ring
  unfold fej
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (by positivity)).trans_eq ?_
  field_simp
  ring

/-! ## Tools for `V^r` -/

theorem lp_sum_le {ι κ : Type*} (s : Finset ι) (B : Finset κ) (F : κ → ι → ℝ≥0∞) {r : ℝ}
    (hr : 1 ≤ r) :
    (∑ β ∈ s, (∑ x ∈ B, F x β) ^ r) ^ (1 / r) ≤
      ∑ x ∈ B, (∑ β ∈ s, F x β ^ r) ^ (1 / r) := by
  classical
  have hr0 : 0 < r := by linarith
  induction B using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hr0, hr0]
  | insert a B ha ih =>
    simp only [sum_insert ha]
    exact (ENNReal.Lp_add_le s _ _ hr).trans (add_le_add le_rfl ih)

theorem rVar_add_const {I : Type*} [LinearOrder I] (r : ℝ) (z : I → ℂ) (c : ℂ) :
    TorusVariation.rVar r (fun i => z i + c) = TorusVariation.rVar r z := by
  simp only [TorusVariation.rVar, add_sub_add_right_eq_sub]

/-- Three periods: `V^r(G; [0, 3m]) ≤ 3 V^r(G; [0, m])`. -/
theorem trzy_okresy (G : ZMod m → ℂ) {r : ℝ} (hr : 1 ≤ r) :
    TorusVariation.rVar r (fun i : Fin (3 * m + 1) => G ((i : ℕ) : ZMod m)) ≤
      3 * TorusVariation.rVar r (fun M : Fin (m + 1) => G ((M : ℕ) : ZMod m)) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Fin (3 * m + 1) → Fin (m + 1),
      c = fun k i => ⟨min (i.val - k * m) m, by omega⟩ := ⟨_, rfl⟩
  have hmono : ∀ k, Monotone (c k) := by
    intro k i j hij
    have : i.val ≤ j.val := hij
    rw [hc, Fin.mk_le_mk]
    omega
  have hsub : ∀ a : ℕ, m ≤ a → ((a - m : ℕ) : ZMod m) = (a : ZMod m) := fun a ha => by
    rw [Nat.cast_sub ha, ZMod.natCast_self, sub_zero]
  have e : (fun i : Fin (3 * m + 1) => G ((i : ℕ) : ZMod m)) = fun i =>
      (G (((c 0 i : Fin (m + 1)) : ℕ) : ZMod m) + G (((c 1 i : Fin (m + 1)) : ℕ) : ZMod m) +
        G (((c 2 i : Fin (m + 1)) : ℕ) : ZMod m)) + -(G 0 + G 0) := by
    funext i
    have hi := i.isLt
    have e0 : ((c 0 i : Fin (m + 1)) : ℕ) = min (i.val - 0 * m) m := by rw [hc]
    have e1 : ((c 1 i : Fin (m + 1)) : ℕ) = min (i.val - 1 * m) m := by rw [hc]
    have e2 : ((c 2 i : Fin (m + 1)) : ℕ) = min (i.val - 2 * m) m := by rw [hc]
    rw [e0, e1, e2]
    rcases le_or_gt i.val m with h | h
    · rw [show min (i.val - 0 * m) m = i.val by omega, show min (i.val - 1 * m) m = 0 by omega,
        show min (i.val - 2 * m) m = 0 by omega, Nat.cast_zero]
      ring
    rcases le_or_gt i.val (2 * m) with h' | h'
    · rw [show min (i.val - 0 * m) m = m by omega,
        show min (i.val - 1 * m) m = i.val - m by omega,
        show min (i.val - 2 * m) m = 0 by omega, Nat.cast_zero, ZMod.natCast_self,
        hsub _ h.le]
      ring
    · rw [show min (i.val - 0 * m) m = m by omega, show min (i.val - 1 * m) m = m by omega,
        show min (i.val - 2 * m) m = i.val - m - m by omega, ZMod.natCast_self,
        hsub _ (by omega), hsub _ h.le]
      ring
  rw [e, rVar_add_const]
  have hk : ∀ k, TorusVariation.rVar r (fun i => G (((c k i : Fin (m + 1)) : ℕ) : ZMod m)) ≤
      TorusVariation.rVar r (fun M : Fin (m + 1) => G ((M : ℕ) : ZMod m)) := fun k =>
    TorusVariation.rVar_comp_le hr0 (hmono k) fun M : Fin (m + 1) => G ((M : ℕ) : ZMod m)
  refine (TorusVariation.rVar_add_le hr _ _).trans ?_
  refine (add_le_add (TorusVariation.rVar_add_le hr _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (hk 0) (hk 1)) (hk 2)).trans_eq ?_
  ring

/-- Increments `G(M_β) - G(M_β - x)` for `M_β` from consecutive blocks of length `lam`: splitting
into `ν = |x| / lam + 3` classes of disjoint intervals. -/
theorem suma_klas (G : ZMod m → ℂ) {r : ℝ} (hr : 1 ≤ r) (x : ZMod m) {lam : ℕ} (hlam : 0 < lam)
    (B : ℕ) (Mb : ℕ → ℕ)
    (hMb : ∀ β < B, β * lam ≤ Mb β ∧ Mb β < β * lam + lam ∧ Mb β ≤ m) :
    (∑ β ∈ range B, ‖G (Mb β : ZMod m) - G ((Mb β : ZMod m) - x)‖ₑ ^ r) ^ (1 / r) ≤
      ((absZ x / lam + 3 : ℕ) : ℝ≥0∞) ^ (1 / r) *
        (3 * TorusVariation.rVar r (fun M : Fin (m + 1) => G ((M : ℕ) : ZMod m))) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨V, hV⟩ : ∃ V, V = TorusVariation.rVar r (fun M : Fin (m + 1) => G ((M : ℕ) : ZMod m)) := ⟨_, rfl⟩
  rw [← hV]
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = absZ x / lam + 3 := ⟨_, rfl⟩
  rw [← hν]
  have hν0 : 0 < ν := by
    rw [hν]
    exact Nat.succ_pos _
  have hνlam : absZ x + lam ≤ ν * lam := by
    have h1 := Nat.lt_div_mul_add (a := absZ x) hlam
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = absZ x / lam := ⟨_, rfl⟩
    rw [← hq] at h1 hν
    rw [hν, add_mul]
    omega
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = x.valMinAbs := ⟨_, rfl⟩
  have hax : (a : ZMod m) = x := by rw [ha, ZMod.coe_valMinAbs]
  have habs : a.toNat + (-a).toNat = absZ x := by
    rw [absZ, ← ha]
    omega
  have h2x : 2 * absZ x ≤ m := two_mul_absZ_le x
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Fin (3 * m + 1), f = fun n => ⟨min n (3 * m), by omega⟩ :=
    ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin (3 * m + 1) → ℂ, z = fun i : Fin (3 * m + 1) => G ((i : ℕ) : ZMod m) :=
    ⟨_, rfl⟩
  have hzf : ∀ n, n ≤ 3 * m → z (f n) = G (n : ZMod m) := by
    intro n hn
    rw [hz, hf]
    dsimp only
    rw [min_eq_left hn]
  have hz3 : TorusVariation.rVar r z ≤ 3 * V := by
    rw [hz, hV]
    exact trzy_okresy G hr
  have hclass : ∀ j, ∑ β ∈ (range B).filter (fun β => β % ν = j),
      ‖G (Mb β : ZMod m) - G ((Mb β : ZMod m) - x)‖ₑ ^ r ≤ (3 * V) ^ r := by
    intro j
    obtain ⟨s, hs⟩ : ∃ s : ℕ → Fin (3 * m + 1), s = fun i =>
        if j + i * ν < B then f (Mb (j + i * ν) + m - a.toNat) else f (3 * m) := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : ℕ → Fin (3 * m + 1), e = fun i =>
        if j + i * ν < B then f (Mb (j + i * ν) + m + (-a).toNat) else f (3 * m) := ⟨_, rfl⟩
    have hfm : Monotone f := by
      intro p q hpq
      rw [hf, Fin.mk_le_mk]
      omega
    have hbound : ∀ β < B, Mb β + m + (-a).toNat ≤ 3 * m := by
      intro β hβ
      have := (hMb β hβ).2.2
      omega
    have h1 : ∀ i, s i ≤ e i := by
      intro i
      rw [hs, he]
      dsimp only
      split_ifs
      · exact hfm (by omega)
      · exact le_rfl
    have h2 : ∀ i, e i ≤ s (i + 1) := by
      intro i
      have hstep : j + (i + 1) * ν = j + i * ν + ν := by ring
      rw [hs, he]
      dsimp only
      by_cases c1 : j + (i + 1) * ν < B
      · have c0 : j + i * ν < B := by omega
        rw [ite_eq_left c0, ite_eq_left c1]
        refine hfm ?_
        have h3 := (hMb _ c0).2.1
        have h4 := (hMb _ c1).1
        have e3 : (j + (i + 1) * ν) * lam = (j + i * ν) * lam + ν * lam := by
          rw [hstep, add_mul]
        have h5 := (hMb _ c1).2.2
        omega
      · rw [ite_eq_right c1]
        split_ifs with c0
        · exact hfm (hbound _ c0)
        · exact le_rfl
    have h3 := (TorusVariation.disjoint_le hr0 z h1 h2 B).trans hz3
    have h4 : ∑ i ∈ range B, ‖z (e i) - z (s i)‖ₑ ^ r ≤ (3 * V) ^ r := by
      have := ENNReal.rpow_le_rpow h3 hr0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at this
    refine le_trans ?_ h4
    have hback : ∀ β ∈ (range B).filter (fun β => β % ν = j), j + β / ν * ν = β := by
      intro β hβ
      rw [← (mem_filter.1 hβ).2]
      exact Nat.mod_add_div' β ν
    have hterm : ∀ β ∈ (range B).filter (fun β => β % ν = j),
        ‖G (Mb β : ZMod m) - G ((Mb β : ZMod m) - x)‖ₑ ^ r =
          ‖z (e (β / ν)) - z (s (β / ν))‖ₑ ^ r := by
      intro β hβ
      have hβB : β < B := mem_range.1 (mem_filter.1 hβ).1
      have c0 : j + β / ν * ν < B := by rwa [hback β hβ]
      have hb := hbound β hβB
      have es : s (β / ν) = f (Mb β + m - a.toNat) := by
        rw [hs]
        dsimp only
        rw [ite_eq_left c0, hback β hβ]
      have ee : e (β / ν) = f (Mb β + m + (-a).toNat) := by
        rw [he]
        dsimp only
        rw [ite_eq_left c0, hback β hβ]
      rw [es, ee, hzf _ hb, hzf _ (by omega)]
      congr 1
      rcases le_or_gt 0 a with hpos | hneg
      · have hn0 : (-a).toNat = 0 := by omega
        have ea : ((a.toNat : ℕ) : ZMod m) = x := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos, hax]
        rw [hn0, add_zero, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ea]
      · have hn0 : a.toNat = 0 := by omega
        have ea : (((-a).toNat : ℕ) : ZMod m) = -x := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg, hax]
        rw [hn0, Nat.sub_zero, Nat.cast_add (Mb β + m), ea, Nat.cast_add, ZMod.natCast_self,
          add_zero, ← sub_eq_add_neg]
        exact enorm_sub_rev _ _
    rw [sum_congr rfl hterm]
    have hinj : ∀ p ∈ (range B).filter (fun β => β % ν = j),
        ∀ q ∈ (range B).filter (fun β => β % ν = j), p / ν = q / ν → p = q := by
      intro p hp q hq h
      rw [← hback p hp, ← hback q hq, h]
    rw [← sum_image (f := fun i => ‖z (e i) - z (s i)‖ₑ ^ r) hinj]
    refine sum_le_sum_of_subset fun i hi => ?_
    obtain ⟨β, hβ, rfl⟩ := mem_image.1 hi
    exact mem_range.2 (lt_of_le_of_lt (Nat.div_le_self _ _) (mem_range.1 (mem_filter.1 hβ).1))
  have htot : ∑ β ∈ range B, ‖G (Mb β : ZMod m) - G ((Mb β : ZMod m) - x)‖ₑ ^ r ≤
      (ν : ℝ≥0∞) * (3 * V) ^ r := by
    rw [← sum_fiberwise_of_maps_to (g := fun β => β % ν) (t := range ν)
      (fun β _ => mem_range.2 (Nat.mod_lt _ hν0))]
    refine (sum_le_sum fun j _ => hclass j).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  refine (ENNReal.rpow_le_rpow htot (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-! ## The sum of the weights `Φ(x) ν(x)^{1/r}` -/

theorem sum_Ioc_le {K N : ℕ} (hK : 0 < K) (hKN : K ≤ N) :
    ∑ k ∈ Finset.Ioc K N, 1 / ((k : ℝ) * √k) ≤ 2 * (1 / √K - 1 / √N) := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ioc_succ_top hN]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le hK hN
    have key : 1 / (((N + 1 : ℕ) : ℝ) * √((N + 1 : ℕ) : ℝ)) ≤
        2 * (1 / √(N : ℝ) - 1 / √((N + 1 : ℕ) : ℝ)) := by
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = √(N : ℝ) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : ℝ, b = √((N + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
      have ha0 : 0 < a := by
        rw [ha]
        exact Real.sqrt_pos.2 hN0
      have hb0 : 0 < b := by
        rw [hb]
        exact Real.sqrt_pos.2 (by positivity)
      have ha2 : a ^ 2 = N := by
        rw [ha]
        exact Real.sq_sqrt hN0.le
      have hb2 : b ^ 2 = ((N + 1 : ℕ) : ℝ) := by
        rw [hb]
        exact Real.sq_sqrt (by positivity)
      have hab : b ^ 2 - a ^ 2 = 1 := by
        rw [ha2, hb2]
        push_cast
        ring
      have hle : a ≤ b := by nlinarith
      rw [← ha, ← hb, ← hb2]
      have e : 2 * (1 / a - 1 / b) = 2 / (a * b * (a + b)) := by
        have h1 : b - a = 1 / (a + b) := by
          rw [eq_div_iff (by positivity)]
          nlinarith
        rw [div_sub_div _ _ ha0.ne' hb0.ne', one_mul, mul_one, h1]
        field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h3 : a * b * (a + b) ≤ b * b * (b + b) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hle hb0.le) (by linarith) (by positivity)
          (by positivity)
      nlinarith
    linarith

theorem waga {n : ℕ} (hn : 0 < n) (hn2 : 2 * n ≤ m) {r : ℝ} (hr : 2 < r) (ν : ZMod m → ℝ)
    (h1 : ∀ x, 1 ≤ ν x) (h2 : ∀ x, ν x ≤ 3 + n * absZ x / m) :
    ∑ x, fej n x * ν x ^ (1 / r) ≤ 5 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm : n ≤ m := by omega
  have hsum := sum_fej (m := m) hn hnm
  have hstep : ∀ x, fej n x * ν x ^ (1 / r) ≤
      2 * fej n x + fej n x * √(n * absZ x / m) := by
    intro x
    have h3 : ν x ^ (1 / r) ≤ 2 + √(n * absZ x / m) := by
      have h4 : ν x ^ (1 / r) ≤ √(ν x) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (h1 x)
          (one_div_le_one_div_of_le (by norm_num) hr.le)
      refine h4.trans ?_
      have hy : (0 : ℝ) ≤ n * absZ x / m := by positivity
      rw [Real.sqrt_le_left (by positivity)]
      have h5 := Real.sq_sqrt hy
      nlinarith [h2 x, Real.sqrt_nonneg ((n : ℝ) * absZ x / m)]
    refine (mul_le_mul_of_nonneg_left h3 (fej_nonneg n x)).trans_eq ?_
    ring
  refine (sum_le_sum fun x _ => hstep x).trans ?_
  rw [sum_add_distrib, ← mul_sum, hsum]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = m / n := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by
    rw [hK]
    exact (Nat.le_div_iff_mul_le hn).2 hn2
  have hK0 : 0 < K := by omega
  have hKm : K ≤ m := by
    rw [hK]
    exact Nat.div_le_self _ _
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = √((m : ℝ) / n) := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    exact Real.sqrt_pos.2 (div_pos hm hn')
  have hp2 : p ^ 2 = (m : ℝ) / n := by
    rw [hp]
    exact Real.sq_sqrt (div_pos hm hn').le
  have hnear : ∑ x ∈ univ.filter (fun x : ZMod m => absZ x ≤ K),
      fej n x * √(n * absZ x / m) ≤ 1 := by
    have h3 : ∀ x ∈ univ.filter (fun x : ZMod m => absZ x ≤ K),
        fej n x * √(n * absZ x / m) ≤ fej n x := by
      intro x hx
      have h4 : n * absZ x ≤ m := by
        refine (Nat.mul_le_mul_left n (mem_filter.1 hx).2).trans ?_
        rw [hK]
        exact Nat.mul_div_le m n
      have h5 : √((n : ℝ) * absZ x / m) ≤ 1 := by
        rw [Real.sqrt_le_one, div_le_one hm]
        exact_mod_cast h4
      exact mul_le_of_le_one_right (fej_nonneg n x) h5
    refine (sum_le_sum h3).trans ?_
    rw [← hsum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => fej_nonneg n x
  have hfar : ∑ x ∈ univ.filter (fun x : ZMod m => ¬absZ x ≤ K),
      fej n x * √(n * absZ x / m) ≤ 2 := by
    have h3 : ∀ x ∈ univ.filter (fun x : ZMod m => ¬absZ x ≤ K),
        fej n x * √(n * absZ x / m) ≤ p / 4 * (1 / ((absZ x : ℝ) * √(absZ x))) := by
      intro x hx
      have hxK : K < absZ x := not_le.1 (mem_filter.1 hx).2
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [absZ_zero] at hxK
        omega
      have hX := absZ_pos hx0
      obtain ⟨q, hq⟩ : ∃ q : ℝ, q = √(absZ x : ℝ) := ⟨_, rfl⟩
      have hq0 : 0 < q := by
        rw [hq]
        exact Real.sqrt_pos.2 hX
      have hq2 : q ^ 2 = (absZ x : ℝ) := by
        rw [hq]
        exact Real.sq_sqrt hX.le
      have h4 : √((n : ℝ) * absZ x / m) = q / p := by
        have e : (n : ℝ) * absZ x / m = (q / p) ^ 2 := by
          rw [div_pow, hq2, hp2]
          field_simp
        rw [e]
        exact Real.sqrt_sq (div_pos hq0 hp0).le
      rw [h4, ← hq]
      refine (mul_le_mul_of_nonneg_right (fej_le hn hx0) (div_pos hq0 hp0).le).trans_eq ?_
      have em : (m : ℝ) = p ^ 2 * n := by
        rw [hp2]
        field_simp
      rw [← hq2, em]
      field_simp
    refine (sum_le_sum h3).trans ?_
    rw [← mul_sum]
    have hmaps : ∀ x ∈ univ.filter (fun x : ZMod m => ¬absZ x ≤ K),
        absZ x ∈ Finset.Ioc K m := by
      intro x hx
      have := two_mul_absZ_le x
      exact Finset.mem_Ioc.2 ⟨not_le.1 (mem_filter.1 hx).2, by omega⟩
    have h4 : ∑ x ∈ univ.filter (fun x : ZMod m => ¬absZ x ≤ K),
        1 / ((absZ x : ℝ) * √(absZ x)) ≤ 2 * ∑ k ∈ Finset.Ioc K m, 1 / ((k : ℝ) * √k) := by
      rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
      refine sum_le_sum fun k _ => ?_
      have h5 : ((univ.filter fun x : ZMod m => ¬absZ x ≤ K).filter fun x => absZ x = k) ⊆
          {(k : ZMod m), -(k : ZMod m)} := by
        intro x hx
        have h6 : x.valMinAbs.natAbs = k := (mem_filter.1 hx).2
        rw [mem_insert, mem_singleton]
        rcases Int.natAbs_eq x.valMinAbs with h | h <;> rw [h6] at h
        · left
          rw [← ZMod.coe_valMinAbs x, h, Int.cast_natCast]
        · right
          rw [← ZMod.coe_valMinAbs x, h, Int.cast_neg, Int.cast_natCast]
      have h7 := (card_le_card h5).trans Finset.card_le_two
      have h8 : ∑ x ∈ (univ.filter fun x : ZMod m => ¬absZ x ≤ K).filter (fun x => absZ x = k),
          1 / ((absZ x : ℝ) * √(absZ x)) =
          ∑ x ∈ (univ.filter fun x : ZMod m => ¬absZ x ≤ K).filter (fun x => absZ x = k),
            1 / ((k : ℝ) * √k) :=
        sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
      rw [h8, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h7) (by positivity)
    have h9 : ∑ k ∈ Finset.Ioc K m, 1 / ((k : ℝ) * √k) ≤ 2 * (1 / √K) := by
      refine (sum_Ioc_le hK0 hKm).trans ?_
      have : (0 : ℝ) ≤ 1 / √m := by positivity
      linarith
    have hpK : p ≤ 2 * √K := by
      have h10 : m < n * (K + 1) := by
        rw [hK]
        exact Nat.lt_mul_div_succ m hn
      have h11 : (m : ℝ) / n ≤ 4 * K := by
        rw [div_le_iff₀ hn']
        have h12 : m ≤ 4 * K * n := by
          have : n * (K + 1) ≤ 4 * K * n := by
            rw [mul_comm n]
            exact Nat.mul_le_mul_right n (by omega)
          omega
        exact_mod_cast h12
      rw [hp]
      refine (Real.sqrt_le_sqrt h11).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hK0)
    refine (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h9 zero_le_two))
      (by positivity)).trans ?_
    have e : p / 4 * (2 * (2 * (1 / √K))) = p / √K := by
      field_simp
      ring
    rw [e, div_le_iff₀ hsK]
    exact hpK
  have hsplit := sum_filter_add_sum_filter_not univ (fun x : ZMod m => absZ x ≤ K)
    (fun x => fej n x * √(n * absZ x / m))
  linarith

end Modulacja

open Jadra Modulacja

/-- **(1.4)**: for a spectrum at distance more than `R/2` from zero and `|h| ≤ 5R`,
multiplication by `e(Mh/m)` enlarges the `r`-variation by at most a constant factor. -/
theorem modulacja {r : ℝ} (hr : 2 < r) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ (m : ℕ) [NeZero m] (R : ℝ) (h : ℤ) (g : ZMod m → ℂ), 16 < m → 1 / 2 ≤ R → R ≤ m / 2 →
      |(h : ℝ)| ≤ 5 * R → (∀ t, (absZ t : ℝ) ≤ R / 2 → g t = 0) →
      TorusVariation.rVar r (fun M : Fin (m + 1) => GroupBasis.charZ m (h : ZMod m) ((M : ℕ) : ZMod m) *
          ∑ t, g t * GroupBasis.charZ m t ((M : ℕ) : ZMod m)) ≤
        C * TorusVariation.rVar r fun M : Fin (m + 1) => ∑ t, g t * GroupBasis.charZ m t ((M : ℕ) : ZMod m) := by
  refine ⟨1216, ENNReal.ofNat_ne_top, ?_⟩
  intro m _ R h g hm16 hR hRm hh hg
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  obtain ⟨G, hG⟩ : ∃ G : ZMod m → ℂ, G = fun y => ∑ t, g t * GroupBasis.charZ m t y := ⟨_, rfl⟩
  have eG : ∀ y, ∑ t, g t * GroupBasis.charZ m t y = G y := fun y => by rw [hG]
  simp_rw [eG]
  obtain ⟨V, hV⟩ : ∃ V, V = TorusVariation.rVar r (fun M : Fin (m + 1) => G ((M : ℕ) : ZMod m)) := ⟨_, rfl⟩
  rw [← hV]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊R / 2⌋₊ + 1 := ⟨_, rfl⟩
  have hn0 : 0 < n := by omega
  have hRn : R < 2 * n := by
    have := Nat.lt_floor_add_one (R / 2)
    rw [hn]
    push_cast
    linarith
  have hn2 : 2 * n ≤ m := by
    have h1 := Nat.floor_le (show 0 ≤ R / 2 by linarith)
    have h2 : (17 : ℝ) ≤ m := by exact_mod_cast hm16
    have h3 : (2 : ℝ) * n ≤ m := by
      rw [hn]
      push_cast
      linarith
    exact_mod_cast h3
  have hnm : n ≤ m := by omega
  have hspec : ∀ t, g t ≠ 0 → n ≤ absZ t := by
    intro t ht
    have h1 : R / 2 < absZ t := not_le.1 fun h => ht (hg t h)
    have h2 : ⌊R / 2⌋₊ < absZ t := (Nat.floor_lt (by linarith)).2 h1
    omega
  have h15 : ∀ M : ZMod m, ∑ x, (fej n x : ℂ) * G (M - x) = 0 := by
    intro M
    have e : ∀ x, (fej n x : ℂ) * G (M - x) =
        ∑ t, g t * GroupBasis.charZ m t M * ((fej n x : ℂ) * GroupBasis.charZ m (-t) x) := by
      intro x
      rw [← eG, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      have e1 : GroupBasis.charZ m t (-x) = GroupBasis.charZ m (-t) x := by
        simp only [GroupBasis.charZ, mul_neg, neg_mul]
      rw [sub_eq_add_neg, charZ_add_right, e1]
      ring
    rw [sum_congr rfl fun x _ => e x, sum_comm]
    refine sum_eq_zero fun t _ => ?_
    by_cases ht : g t = 0
    · simp [ht]
    rw [← mul_sum, sum_fej_charZ_eq_zero (hspec t ht), mul_zero]
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ, lam = (m + n - 1) / n := ⟨_, rfl⟩
  have hlamn : m ≤ lam * n ∧ lam * n ≤ m + n - 1 := by
    have h1 := Nat.div_add_mod (m + n - 1) n
    have h2 := Nat.mod_lt (m + n - 1) hn0
    rw [← hlam, mul_comm] at h1
    omega
  have hlam0 : 0 < lam := by
    rcases Nat.eq_zero_or_pos lam with h | h
    · have := hlamn.1
      rw [h, zero_mul] at this
      omega
    · exact h
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = m / lam + 1 := ⟨_, rfl⟩
  have hchoose : ∀ β : ℕ, ∃ M : ℕ, β < B → β * lam ≤ M ∧ M < β * lam + lam ∧ M ≤ m ∧
      ∀ M' : ℕ, β * lam ≤ M' → M' < β * lam + lam → M' ≤ m →
        ‖G (M' : ZMod m)‖ₑ ≤ ‖G (M : ZMod m)‖ₑ := by
    intro β
    by_cases hβ : β < B
    · have h1 : β * lam ≤ m := by
        rw [hB] at hβ
        exact (Nat.le_div_iff_mul_le hlam0).1 (Nat.lt_succ_iff.1 hβ)
      have hne : (Finset.Icc (β * lam) (min (β * lam + lam - 1) m)).Nonempty :=
        ⟨β * lam, Finset.mem_Icc.2 ⟨le_rfl, le_min (by omega) h1⟩⟩
      obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image _ (fun M : ℕ => ‖G (M : ZMod m)‖ₑ) hne
      rw [Finset.mem_Icc] at hM
      refine ⟨M, fun _ => ⟨hM.1, by omega, by omega, fun M' h2 h3 h4 => ?_⟩⟩
      exact hmax M' (Finset.mem_Icc.2 ⟨h2, le_min (by omega) h4⟩)
    · exact ⟨0, fun h => absurd h hβ⟩
  choose Mb hMb using hchoose
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ≥0∞, b = fun β => ‖G (Mb β : ZMod m)‖ₑ := ⟨_, rfl⟩
  have key1 : (∑ β ∈ range B, b β ^ r) ^ (1 / r) ≤ 15 * V := by
    have h1 : ∀ β, b β ≤ ∑ x, ENNReal.ofReal (fej n x) *
        ‖G (Mb β : ZMod m) - G ((Mb β : ZMod m) - x)‖ₑ := by
      intro β
      have e : G (Mb β : ZMod m) =
          ∑ x, (fej n x : ℂ) * (G (Mb β : ZMod m) - G ((Mb β : ZMod m) - x)) := by
        simp_rw [mul_sub]
        rw [sum_sub_distrib, h15, sub_zero, ← sum_mul, ← Complex.ofReal_sum, sum_fej hn0 hnm,
          Complex.ofReal_one, one_mul]
      rw [hb]
      dsimp only
      conv_lhs => rw [e]
      refine (enorm_sum_le _ _).trans_eq (sum_congr rfl fun x _ => ?_)
      rw [enorm_mul, ← ofReal_norm ((fej n x : ℂ)), Complex.norm_real,
        Real.norm_of_nonneg (fej_nonneg n x)]
    have h2 : (∑ β ∈ range B, b β ^ r) ^ (1 / r) ≤
        (∑ β ∈ range B, (∑ x, ENNReal.ofReal (fej n x) *
          ‖G (Mb β : ZMod m) - G ((Mb β : ZMod m) - x)‖ₑ) ^ r) ^ (1 / r) :=
      ENNReal.rpow_le_rpow (sum_le_sum fun β _ => ENNReal.rpow_le_rpow (h1 β) hr0.le)
        (by positivity)
    refine (h2.trans (lp_sum_le _ _ _ hr1)).trans ?_
    obtain ⟨ν, hν⟩ : ∃ ν : ZMod m → ℝ, ν = fun x => ((absZ x / lam + 3 : ℕ) : ℝ) := ⟨_, rfl⟩
    have hν1 : ∀ x, 1 ≤ ν x := fun x => by
      rw [hν]
      dsimp only
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 3) (Nat.le_add_left 3 (absZ x / lam)))
    have hν2 : ∀ x, ν x ≤ 3 + n * absZ x / m := by
      intro x
      have h3 : ((absZ x / lam : ℕ) : ℝ) ≤ (absZ x : ℝ) / lam := Nat.cast_div_le
      have h4 : (absZ x : ℝ) / lam ≤ n * absZ x / m := by
        have hl : (0 : ℝ) < lam := by exact_mod_cast hlam0
        rw [div_le_div_iff₀ hl hm]
        have h5 : (m : ℝ) ≤ lam * n := by exact_mod_cast hlamn.1
        have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (absZ x))
        linarith
      rw [hν]
      dsimp only
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith
    have h3 : ∀ x, (∑ β ∈ range B, (ENNReal.ofReal (fej n x) *
          ‖G (Mb β : ZMod m) - G ((Mb β : ZMod m) - x)‖ₑ) ^ r) ^ (1 / r) ≤
        ENNReal.ofReal (fej n x * ν x ^ (1 / r)) * (3 * V) := by
      intro x
      have h4 := suma_klas G hr1 x hlam0 B Mb
        (fun β hβ => ⟨(hMb β hβ).1, (hMb β hβ).2.1, (hMb β hβ).2.2.1⟩)
      rw [← hV] at h4
      have e1 : (∑ β ∈ range B, (ENNReal.ofReal (fej n x) *
            ‖G (Mb β : ZMod m) - G ((Mb β : ZMod m) - x)‖ₑ) ^ r) ^ (1 / r) =
          ENNReal.ofReal (fej n x) *
            (∑ β ∈ range B, ‖G (Mb β : ZMod m) - G ((Mb β : ZMod m) - x)‖ₑ ^ r) ^ (1 / r) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
        rw [← mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
      have e2 : ((absZ x / lam + 3 : ℕ) : ℝ≥0∞) ^ (1 / r) = ENNReal.ofReal (ν x ^ (1 / r)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (le_trans zero_le_one (hν1 x)) (by positivity), hν]
        dsimp only
        rw [ENNReal.ofReal_natCast]
      rw [e1, ENNReal.ofReal_mul (fej_nonneg n x), ← e2, mul_assoc]
      exact mul_le_mul_right h4 _
    refine (sum_le_sum fun x _ => h3 x).trans ?_
    rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (fej_nonneg n x)
      (Real.rpow_nonneg (le_trans zero_le_one (hν1 x)) _)]
    have h5 := ENNReal.ofReal_le_ofReal (waga (m := m) hn0 hn2 hr ν hν1 hν2)
    rw [ENNReal.ofReal_ofNat] at h5
    refine (mul_le_mul_left h5 _).trans_eq ?_
    rw [← mul_assoc]
    norm_num
  have hXr : 2 * π * lam * |(h : ℝ)| / m ≤ 79 := by
    have hl : (lam : ℝ) * n ≤ m + n := by
      have : lam * n ≤ m + n := le_trans hlamn.2 (Nat.sub_le _ _)
      exact_mod_cast this
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h1 : (lam : ℝ) * |(h : ℝ)| ≤ 25 / 2 * m := by
      have h2 : (lam : ℝ) * |(h : ℝ)| * n ≤ (m + n) * (5 * R) := by
        rw [mul_right_comm]
        exact mul_le_mul hl hh (abs_nonneg _) (by positivity)
      have h3 : (m + n) * (5 * R) ≤ 25 / 2 * m * n := by
        have h4 := mul_le_mul_of_nonneg_left hRn.le hm.le
        have h5 := mul_le_mul_of_nonneg_left hRm hn'.le
        nlinarith
      exact le_of_mul_le_mul_right (h2.trans h3) hn'
    rw [div_le_iff₀ hm]
    have h6 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * π by positivity)
    have h7 : π * m ≤ 3.15 * m := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hm.le
    nlinarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ≥0∞, X = ENNReal.ofReal (2 * π * lam * |(h : ℝ)| / m) + 2 := ⟨_, rfl⟩
  have hX81 : X ≤ 81 := by
    have h1 := ENNReal.ofReal_le_ofReal hXr
    rw [ENNReal.ofReal_ofNat] at h1
    rw [hX]
    refine (add_le_add h1 le_rfl).trans (le_of_eq ?_)
    norm_num
  refine TorusVariation.rVar_le_of fun u hu N => ?_
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℕ, v = fun i => (u i : ℕ) := ⟨_, rfl⟩
  have eu : ∀ i, (u i : ℕ) = v i := fun i => by rw [hv]
  simp_rw [eu]
  have hvm : Monotone v := by
    intro i j hij
    rw [hv]
    exact hu hij
  have hvle : ∀ i, v i ≤ m := fun i => by
    rw [← eu]
    exact Nat.lt_succ_iff.1 (u i).isLt
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ≥0∞, c = fun i => if v i / lam = v (i + 1) / lam then
      ENNReal.ofReal (2 * π * |(h : ℝ)| / m * ((v (i + 1) - v i : ℕ) : ℝ)) else 2 := ⟨_, rfl⟩
  have hpt : ∀ i, ‖GroupBasis.charZ m (h : ZMod m) (v (i + 1) : ZMod m) * G (v (i + 1) : ZMod m) -
        GroupBasis.charZ m (h : ZMod m) (v i : ZMod m) * G (v i : ZMod m)‖ₑ ≤
      ‖G (v (i + 1) : ZMod m) - G (v i : ZMod m)‖ₑ + c i * b (v i / lam) := by
    intro i
    have hle : v i ≤ v (i + 1) := hvm (Nat.le_succ i)
    obtain ⟨d, hd⟩ : ∃ d : ℕ, d = v (i + 1) - v i := ⟨_, rfl⟩
    have esplit : GroupBasis.charZ m (h : ZMod m) (v (i + 1) : ZMod m) =
        GroupBasis.charZ m (h : ZMod m) (v i : ZMod m) * GroupBasis.charZ m (h : ZMod m) (d : ZMod m) := by
      rw [← charZ_add_right, ← Nat.cast_add]
      congr 2
      omega
    have e : GroupBasis.charZ m (h : ZMod m) (v (i + 1) : ZMod m) * G (v (i + 1) : ZMod m) -
          GroupBasis.charZ m (h : ZMod m) (v i : ZMod m) * G (v i : ZMod m) =
        GroupBasis.charZ m (h : ZMod m) (v (i + 1) : ZMod m) *
            (G (v (i + 1) : ZMod m) - G (v i : ZMod m)) +
          GroupBasis.charZ m (h : ZMod m) (v i : ZMod m) *
            ((GroupBasis.charZ m (h : ZMod m) (d : ZMod m) - 1) * G (v i : ZMod m)) := by
      rw [esplit]
      ring
    have h1 : ∀ y : ZMod m, ‖GroupBasis.charZ m (h : ZMod m) y‖ₑ = 1 := fun y => by
      rw [← ofReal_norm, norm_charZ, ENNReal.ofReal_one]
    rw [e]
    refine (enorm_add_le _ _).trans ?_
    simp only [enorm_mul, h1, one_mul]
    refine add_le_add le_rfl (mul_le_mul' ?_ ?_)
    · rw [hc]
      dsimp only
      rw [← hd, ← ofReal_norm]
      split_ifs
      · refine ENNReal.ofReal_le_ofReal ?_
        have h2 := norm_charZ_sub_one_le (m := m) h d
        rw [Int.cast_natCast, Int.cast_natCast, Nat.abs_cast] at h2
        refine h2.trans_eq ?_
        ring
      · have h2 : ‖GroupBasis.charZ m (h : ZMod m) (d : ZMod m) - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_charZ, norm_one]
          norm_num
        refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
        exact ENNReal.ofReal_ofNat 2
    · have hβ : v i / lam < B := by
        rw [hB]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (hvle i))
      rw [hb]
      exact (hMb _ hβ).2.2.2 (v i) (Nat.div_mul_le_self _ _) (Nat.lt_div_mul_add hlam0) (hvle i)
  have hfib : ∀ β, ∑ i ∈ (range N).filter (fun i => v i / lam = β), c i ^ r ≤ X ^ r := by
    intro β
    rw [← sum_filter_add_sum_filter_not _ (fun i => v i / lam = v (i + 1) / lam)]
    have hsame : ∑ i ∈ ((range N).filter (fun i => v i / lam = β)).filter
          (fun i => v i / lam = v (i + 1) / lam), c i ^ r ≤
        ENNReal.ofReal (2 * π * lam * |(h : ℝ)| / m) ^ r := by
      obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = ((range N).filter (fun i => v i / lam = β)).filter
          (fun i => v i / lam = v (i + 1) / lam) := ⟨_, rfl⟩
      rw [← hS]
      have hmem : ∀ i ∈ S, i < N ∧ v i / lam = β ∧ v (i + 1) / lam = β := by
        intro i hi
        rw [hS, mem_filter, mem_filter, mem_range] at hi
        exact ⟨hi.1.1, hi.1.2, hi.2.symm.trans hi.1.2⟩
      have hin : ∀ y : ℕ, y / lam = β → β * lam ≤ y ∧ y < β * lam + lam := by
        intro y hy
        rw [← hy]
        exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hlam0⟩
      obtain ⟨cl, hcl⟩ : ∃ cl : ℕ → ℕ,
          cl = fun i => max (β * lam) (min (v i) (β * lam + lam)) := ⟨_, rfl⟩
      have hclm : Monotone cl := by
        intro i j hij
        have := hvm hij
        rw [hcl]
        dsimp only
        omega
      have hd : ∑ i ∈ S, (v (i + 1) - v i) ≤ lam := by
        have h1 : ∀ i ∈ S, v (i + 1) - v i = cl (i + 1) - cl i := by
          intro i hi
          have h2 := hin _ (hmem i hi).2.1
          have h3 := hin _ (hmem i hi).2.2
          rw [hcl]
          dsimp only
          omega
        rw [sum_congr rfl h1]
        have h4 : S ⊆ range N := fun i hi => mem_range.2 (hmem i hi).1
        refine (sum_le_sum_of_subset h4).trans ?_
        rw [sum_range_tsub hclm, hcl]
        dsimp only
        omega
      have hc' : ∀ i ∈ S, c i =
          ENNReal.ofReal (2 * π * |(h : ℝ)| / m * ((v (i + 1) - v i : ℕ) : ℝ)) := by
        intro i hi
        rw [hc]
        exact ite_eq_left ((hmem i hi).2.1.trans (hmem i hi).2.2.symm)
      refine (ENNReal.sum_rpow_le_rpow_sum S c hr1).trans (ENNReal.rpow_le_rpow ?_ hr0.le)
      rw [sum_congr rfl hc', ← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← mul_sum,
        ← Nat.cast_sum]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : ((∑ i ∈ S, (v (i + 1) - v i) : ℕ) : ℝ) ≤ lam := by exact_mod_cast hd
      refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
      ring
    have hexit : ∑ i ∈ ((range N).filter (fun i => v i / lam = β)).filter
          (fun i => ¬v i / lam = v (i + 1) / lam), c i ^ r ≤ 2 ^ r := by
      obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = ((range N).filter (fun i => v i / lam = β)).filter
          (fun i => ¬v i / lam = v (i + 1) / lam) := ⟨_, rfl⟩
      rw [← hS]
      have hmem : ∀ i ∈ S, v i / lam = β ∧ β < v (i + 1) / lam := by
        intro i hi
        rw [hS, mem_filter, mem_filter] at hi
        have h1 : v i / lam ≤ v (i + 1) / lam := Nat.div_le_div_right (hvm (Nat.le_succ i))
        exact ⟨hi.1.2, by omega⟩
      have hlt : ∀ i ∈ S, ∀ j ∈ S, ¬i < j := by
        intro i hi j hj hij
        have h1 : v (i + 1) / lam ≤ v j / lam := Nat.div_le_div_right (hvm hij)
        have h2 := (hmem i hi).2
        have h3 := (hmem j hj).1
        omega
      have hcard : S.card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
        le_antisymm (not_lt.1 (hlt j hj i hi)) (not_lt.1 (hlt i hi j hj))
      have hc' : ∀ i ∈ S, c i ^ r = 2 ^ r := by
        intro i hi
        rw [hS, mem_filter] at hi
        rw [hc]
        exact congrArg (· ^ r) (ite_eq_right hi.2)
      rw [sum_congr rfl hc', sum_const, nsmul_eq_mul]
      exact (mul_le_mul_left (by exact_mod_cast hcard) _).trans_eq (one_mul _)
    refine (add_le_add hsame hexit).trans ?_
    rw [hX]
    exact ENNReal.add_rpow_le_rpow_add _ _ hr1
  have hγ : (∑ i ∈ range N, (c i * b (v i / lam)) ^ r) ^ (1 / r) ≤
      X * (∑ β ∈ range B, b β ^ r) ^ (1 / r) := by
    have h1 : ∑ i ∈ range N, (c i * b (v i / lam)) ^ r ≤ X ^ r * ∑ β ∈ range B, b β ^ r := by
      have hmaps : ∀ i ∈ range N, v i / lam ∈ range B := fun i _ => by
        rw [mem_range, hB]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (hvle i))
      rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
      refine sum_le_sum fun β _ => ?_
      have e : ∑ i ∈ (range N).filter (fun i => v i / lam = β), (c i * b (v i / lam)) ^ r =
          (∑ i ∈ (range N).filter (fun i => v i / lam = β), c i ^ r) * b β ^ r := by
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [(mem_filter.1 hi).2, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
      rw [e]
      exact mul_le_mul_left (hfib β) _
    refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  have hα : (∑ i ∈ range N, ‖G (v (i + 1) : ZMod m) - G (v i : ZMod m)‖ₑ ^ r) ^ (1 / r) ≤ V := by
    have := TorusVariation.sum_le_rVar hr0 (fun M : Fin (m + 1) => G ((M : ℕ) : ZMod m)) hu N
    simp only [eu] at this
    rwa [hV]
  calc _ ≤ (∑ i ∈ range N, (‖G (v (i + 1) : ZMod m) - G (v i : ZMod m)‖ₑ +
          c i * b (v i / lam)) ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow (sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hpt i) hr0.le)
          (by positivity)
    _ ≤ (∑ i ∈ range N, ‖G (v (i + 1) : ZMod m) - G (v i : ZMod m)‖ₑ ^ r) ^ (1 / r) +
          (∑ i ∈ range N, (c i * b (v i / lam)) ^ r) ^ (1 / r) := ENNReal.Lp_add_le _ _ _ hr1
    _ ≤ V + X * (∑ β ∈ range B, b β ^ r) ^ (1 / r) := add_le_add hα hγ
    _ ≤ V + 81 * (15 * V) := add_le_add le_rfl (mul_le_mul' hX81 key1)
    _ = 1216 * V := by ring

/-- **(1.6)**: passage from the point `v` to a point `u'`, `|u' - v| ≤ 5R`, `R = m 2^{-b}`. -/
theorem przesuniecie {r s : ℝ} (hr : 2 < r) (hs : r / (r - 1) < s) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ (m : ℕ) [NeZero m] (b : ℕ) (A : ℝ) (u' v : ZMod m) (a : ZMod m → ℂ), 16 < m →
      2 ^ b ≤ 2 * m → 0 ≤ A → (absZ (u' - v) : ℝ) ≤ 5 * (m / 2 ^ b) →
      SredniaLe s A (m / 2 ^ b) v a →
      TorusVariation.rVar r (fun M : Fin (m + 1) => opE b M a u') ≤
        C * (TorusVariation.rVar r (fun M : Fin (m + 1) => opE b M a v) + ENNReal.ofReal A) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  obtain ⟨C3, hC3, H3⟩ := zanikajace hr hs
  obtain ⟨C4, hC4, H4⟩ := modulacja hr
  refine ⟨C4 + ENNReal.ofReal (C3 * 256), ENNReal.add_ne_top.2 ⟨hC4, ENNReal.ofReal_ne_top⟩, ?_⟩
  intro m _ b A u' v a hm16 hb hA hh hav
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · refine le_trans (b := 0) ?_ zero_le
    refine TorusVariation.rVar_le_of fun u _ n => ?_
    simp [opE_zero, ENNReal.zero_rpow_of_pos hr0, hr0]
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = m / 2 ^ b := ⟨_, rfl⟩
  rw [← hR] at hh hav
  have hR0 : 0 < R := by
    rw [hR]
    positivity
  have hRhalf : 1 / 2 ≤ R := by
    have h1 : ((2 : ℝ) ^ b) ≤ 2 * m := by exact_mod_cast hb
    rw [hR, le_div_iff₀ h2b]
    linarith
  have hRm : R ≤ m / 2 := by
    rw [hR]
    exact div_le_div_of_nonneg_left hm.le two_pos (le_self_pow₀ one_le_two hb0.ne')
  obtain ⟨h, hh'⟩ : ∃ h : ZMod m, h = u' - v := ⟨_, rfl⟩
  rw [← hh'] at hh
  obtain ⟨Gw, hGw⟩ : ∃ Gw : ZMod m → ZMod m → ℂ, Gw = fun w M =>
      ∑ y, kapB b (w - y) * GroupBasis.charZ m (w - y) M * a y := ⟨_, rfl⟩
  have hE : ∀ w, TorusVariation.rVar r (fun M : Fin (m + 1) => opE b M a w) =
      TorusVariation.rVar r (fun M : Fin (m + 1) => Gw w ((M : ℕ) : ZMod m)) := by
    intro w
    have e : (fun M : Fin (m + 1) => opE b M a w) = fun M : Fin (m + 1) =>
        Gw w ((M : ℕ) : ZMod m) + -∑ y, kapB b (w - y) * a y := by
      funext M
      rw [opE_eq (Nat.lt_succ_iff.1 M.isLt), hGw]
      dsimp only
      rw [← sub_eq_add_neg, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [e, rVar_add_const]
  rw [hE, hE]
  obtain ⟨k, hk⟩ : ∃ k : ZMod m → ℂ, k = fun t => kapB b (t + h) - kapB b t := ⟨_, rfl⟩
  have hsplit : (fun M : Fin (m + 1) => Gw u' ((M : ℕ) : ZMod m)) = fun M : Fin (m + 1) =>
      (∑ y, k (v - y) * GroupBasis.charZ m (u' - y) ((M : ℕ) : ZMod m) * a y) +
        GroupBasis.charZ m h ((M : ℕ) : ZMod m) * Gw v ((M : ℕ) : ZMod m) := by
    funext M
    rw [hGw, hk]
    dsimp only
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    have e1 : v - y + h = u' - y := by
      rw [hh']
      abel
    have e2 : u' - y = h + (v - y) := by
      rw [hh']
      abel
    have e3 : GroupBasis.charZ m (u' - y) ((M : ℕ) : ZMod m) =
        GroupBasis.charZ m h ((M : ℕ) : ZMod m) * GroupBasis.charZ m (v - y) ((M : ℕ) : ZMod m) := by
      rw [e2, charZ_add_left]
    rw [e1, e3]
    ring
  have h1 : TorusVariation.rVar r (fun M : Fin (m + 1) =>
      ∑ y, k (v - y) * GroupBasis.charZ m (u' - y) ((M : ℕ) : ZMod m) * a y) ≤
      ENNReal.ofReal (C3 * 256 * A) := by
    refine H3 m R 256 A v u' k a hRhalf (by norm_num) hA (fun t => ?_) ?_ hav
    · rw [hk, hR]
      exact roznica_jadra m b t h (by rw [← hR]; linarith)
    · have e : v - u' = -h := by
        rw [hh']
        abel
      rw [e, absZ_neg]
      linarith
  have h2 : TorusVariation.rVar r (fun M : Fin (m + 1) =>
      GroupBasis.charZ m h ((M : ℕ) : ZMod m) * Gw v ((M : ℕ) : ZMod m)) ≤
      C4 * TorusVariation.rVar r (fun M : Fin (m + 1) => Gw v ((M : ℕ) : ZMod m)) := by
    obtain ⟨g, hg⟩ : ∃ g : ZMod m → ℂ, g = fun t => kapB b t * a (v - t) := ⟨_, rfl⟩
    have eg : ∀ M : ZMod m, Gw v M = ∑ t, g t * GroupBasis.charZ m t M := by
      intro M
      rw [hGw, hg]
      symm
      refine Fintype.sum_equiv (Equiv.subLeft v) _ _ fun t => ?_
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
      ring
    have hgz : ∀ t, (absZ t : ℝ) ≤ R / 2 → g t = 0 := by
      intro t ht
      have h3 : 2 ^ (b + 1) * absZ t ≤ m := by
        rw [ciecie_iff, ← hR]
        linarith
      rw [hg]
      dsimp only
      rw [kapB, ite_eq_left h3, zero_mul]
    have h4 := H4 m R h.valMinAbs g hm16 hRhalf hRm (by rw [abs_valMinAbs]; exact hh) hgz
    simp only [ZMod.coe_valMinAbs] at h4
    simp_rw [eg]
    exact h4
  rw [hsplit]
  refine (TorusVariation.rVar_add_le hr1 _ _).trans ?_
  refine (add_le_add h1 h2).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hC3 (by norm_num)), add_mul, mul_add, mul_add,
    add_comm (ENNReal.ofReal (C3 * 256) * _)]
  exact add_le_add le_self_add le_add_self

end CompactVariation

#print axioms CompactVariation.modulacja
#print axioms CompactVariation.przesuniecie
