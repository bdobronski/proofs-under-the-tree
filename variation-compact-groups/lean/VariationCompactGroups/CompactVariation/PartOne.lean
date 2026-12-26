import VariationCompactGroups.CompactVariation.Interpolation

/-!
# Positive part: end of the proof of Theorem 1 of Part I

Paper: `variation-compact-groups.tex`, Part I, §7.

`czescI_of` derives `CompactVariation.CzescI` from two weak type estimates (Propositions 6.2 and
6.3), taken here as hypotheses `h1`, `h2`.

In `CzescI` the most significant digit is the FIRST one (`codeF`), in `nu` it is the LAST one,
whence the reversal `y ↦ y ∘ Fin.rev`. The variation in `CzescI` also includes the full sum
(`N = m^d`), which `mocny` does not see (`nu γ < m^d`); it is added separately, whence the
constant `3 C^{1/p} + 2`.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CompactVariation

variable {d m : ℕ} [NeZero m]

/-! ## `nu` numbers `Γ` by `0, …, m^d - 1` -/

theorem nu_lt_pow (γ : Fin d → ZMod m) : nu γ < m ^ d := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact (finFunctionFinEquiv (m := k + 1) (n := d) γ).isLt

theorem exists_nu_equiv : ∃ e : (Fin d → ZMod m) ≃ Fin (m ^ d), ∀ i, nu (e.symm i) = (i : ℕ) := by
  have hb : Function.Bijective
      (fun γ : Fin d → ZMod m => (⟨nu γ, nu_lt_pow γ⟩ : Fin (m ^ d))) := by
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun γ δ h => nu_injective (congrArg Fin.val h), ?_⟩
    simp [ZMod.card]
  refine ⟨Equiv.ofBijective _ hb, fun i => ?_⟩
  exact congrArg Fin.val (Equiv.apply_symm_apply (Equiv.ofBijective _ hb) i)

/-! ## Reversing the order of the digits -/

/-- The digits in reverse order. -/
def odwr (d m : ℕ) : (Fin d → ZMod m) ≃ (Fin d → ZMod m) :=
  Function.Involutive.toPerm (fun y i => y i.rev) fun y => by
    funext i
    simp only [Fin.rev_rev]

omit [NeZero m] in
theorem odwr_apply (y : Fin d → ZMod m) (i : Fin d) : odwr d m y i = y i.rev := rfl

omit [NeZero m] in
theorem odwr_odwr (y : Fin d → ZMod m) : odwr d m (odwr d m y) = y := by
  funext i
  simp only [odwr_apply, Fin.rev_rev]

theorem chF_odwr (y u : Fin d → ZMod m) :
    chF d m (odwr d m y) u = chF d m y (odwr d m u) := by
  unfold chF GroupBasis.charF
  refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
  simp only [Fin.revPerm_apply, odwr_apply, Fin.rev_rev]

theorem codeF_lt_iff (y z : Fin d → ZMod m) :
    codeF y < codeF z ↔ nu (odwr d m y) < nu (odwr d m z) := by
  change (∃ i, (∀ j, j < i → ((y j).val : ℤ) = (z j).val) ∧ ((y i).val : ℤ) < (z i).val) ↔ _
  rw [nu_lt_iff]
  constructor
  · rintro ⟨i, h1, h2⟩
    refine ⟨i.rev, fun k hk => ?_, ?_⟩
    · have h3 := h1 k.rev (Fin.rev_lt_iff.1 hk)
      exact ZMod.val_injective m (by exact_mod_cast h3)
    · simp only [odwr_apply, Fin.rev_rev]
      exact_mod_cast h2
  · rintro ⟨j, h1, h2⟩
    refine ⟨j.rev, fun k hk => ?_, ?_⟩
    · have h3 := h1 k.rev (Fin.lt_rev_iff.1 hk)
      rw [odwr_apply, odwr_apply, Fin.rev_rev] at h3
      rw [h3]
    · exact_mod_cast h2

theorem codeF_le_iff (y z : Fin d → ZMod m) :
    codeF y ≤ codeF z ↔ nu (odwr d m y) + 1 ≤ nu (odwr d m z) + 1 := by
  rw [← not_lt, codeF_lt_iff, not_lt, Nat.add_le_add_iff_right]

/-! ## Partial sums in the two orders -/

theorem hatF_odwr (a : (Fin d → ZMod m) → ℂ) (γ : Fin d → ZMod m) :
    hatF (fun u => ∑ y, a y * chF d m y (odwr d m u)) γ = a (odwr d m γ) := by
  have e : ∀ u : Fin d → ZMod m, ∑ y, a y * chF d m y (odwr d m u) =
      ∑ φ, a (odwr d m φ) * chF d m φ u := by
    intro u
    refine (Fintype.sum_equiv (odwr d m) _ _ fun φ => ?_).symm
    rw [chF_odwr, odwr_odwr]
  have horth : ∀ φ : Fin d → ZMod m, ∑ u, chF d m φ u * conj (chF d m γ u) =
      if φ = γ then (m : ℂ) ^ d else 0 := by
    intro φ
    have h := GroupBasis.charF_orth (mm := fun _ : Fin d => m) φ γ
    have hc : ((Fintype.card (Fin d → ZMod m) : ℕ) : ℂ) = (m : ℂ) ^ d := by
      simp [ZMod.card]
    rw [hc] at h
    exact h
  have hsum : ∑ u, (∑ y, a y * chF d m y (odwr d m u)) * conj (chF d m γ u) =
      a (odwr d m γ) * (m : ℂ) ^ d := by
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, horth, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have hm : (m : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne m))
  unfold hatF
  rw [hsum, mul_comm (a _), inv_mul_cancel_left₀ hm]

theorem pol_eq_SumN (a : (Fin d → ZMod m) → ℂ) (N : ℕ) (x : Fin d → ZMod m) :
    pol (chF d m) Finset.univ a {y | nu (odwr d m y) + 1 ≤ N} x =
      SumN (fun u => ∑ y, a y * chF d m y (odwr d m u)) N (odwr d m x) := by
  classical
  unfold pol SumN
  rw [Finset.sum_filter]
  refine Fintype.sum_equiv (odwr d m) _ _ fun y => ?_
  rw [hatF_odwr, odwr_odwr, chF_odwr, odwr_odwr, Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, Nat.add_one_le_iff, ite_mul, zero_mul]

/-- The full sum: for `N ≥ m^d` the partial sum is the function itself. -/
theorem SumN_full (a : (Fin d → ZMod m) → ℂ) {N : ℕ} (hN : m ^ d ≤ N) (u : Fin d → ZMod m) :
    SumN (fun u => ∑ y, a y * chF d m y (odwr d m u)) N u = ∑ y, a y * chF d m y (odwr d m u) := by
  have h := pol_eq_SumN a N (odwr d m u)
  rw [odwr_odwr] at h
  rw [← h]
  have e : pol (chF d m) Finset.univ a {y | nu (odwr d m y) + 1 ≤ N} (odwr d m u) =
      pol (chF d m) Finset.univ a Set.univ (odwr d m u) :=
    pol_congr _ _ _ (fun y _ => by
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Nat.succ_le_of_lt ((nu_lt_pow _).trans_le hN)) _
  rw [e, pol_univ]

omit [NeZero m] in
theorem SumN_zero [NeZero m] (f : (Fin d → ZMod m) → ℂ) (u : Fin d → ZMod m) : SumN f 0 u = 0 := by
  unfold SumN
  rw [Finset.filter_eq_empty_iff.2 fun _ _ => Nat.not_lt_zero _, Finset.sum_empty]

/-! ## Variation of a sequence with the last term appended -/

/-- A sequence `z` constant from `M` on: the variation over `ℕ` in terms of the variation over
`{0, …, M-1}` and the last term. -/
theorem rVar_le_fin {r : ℝ} (hr : 1 ≤ r) {M : ℕ} (hM : 0 < M) (z : ℕ → ℂ) (F : ℂ)
    (h0 : z 0 = 0) (hF : ∀ N, M ≤ N → z N = F) :
    TorusVariation.rVar r z ≤ 3 * TorusVariation.rVar r (fun i : Fin M => z i) + 2 * ‖F‖ₑ := by
  have hr0 : 0 < r := by linarith
  set V := TorusVariation.rVar r (fun i : Fin M => z i) with hV
  set c : ℂ := F - z (M - 1) with hc
  have e : z = fun N => z (min N (M - 1)) + (if M ≤ N then c else 0) := by
    funext N
    by_cases h : M ≤ N
    · rw [ite_eq_left h, min_eq_right (by omega), hF N h, hc]
      ring
    · rw [ite_eq_right h, min_eq_left (by omega), add_zero]
  have h1 : TorusVariation.rVar r (fun N => z (min N (M - 1))) ≤ V := by
    have hmono : Monotone fun N : ℕ => (⟨min N (M - 1), by omega⟩ : Fin M) := by
      intro a b hab
      exact Fin.mk_le_mk.2 (min_le_min_right _ hab)
    exact TorusVariation.rVar_comp_le hr0 hmono fun i : Fin M => z i
  have h2 : TorusVariation.rVar r (fun N => if M ≤ N then c else 0) ≤ 2 * ‖c‖ₑ := by
    have hmono : Monotone fun N : ℕ => (if M ≤ N then 1 else 0 : Fin 2) := by
      intro a b hab
      dsimp only
      split_ifs with ha hb
      · exact le_rfl
      · exact absurd (ha.trans hab) hb
      · exact Fin.zero_le _
      · exact le_rfl
    have e2 : (fun N => if M ≤ N then c else 0) =
        fun N : ℕ => (![0, c] : Fin 2 → ℂ) (if M ≤ N then 1 else 0) := by
      funext N
      split_ifs <;> simp
    rw [e2]
    refine (TorusVariation.rVar_comp_le hr0 hmono (![0, c] : Fin 2 → ℂ)).trans
      ((TorusVariation.rVar_le_two_mul hr _).trans (le_of_eq ?_))
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      eNorm_zero, ENNReal.zero_rpow_of_pos hr0, zero_add, ← ENNReal.rpow_mul,
      mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  have h3 : ‖c‖ₑ ≤ ‖F‖ₑ + V := by
    have h4 : ‖z (M - 1)‖ₑ ≤ V := by
      have h5 := TorusVariation.enorm_sub_le_rVar hr0 (fun i : Fin M => z i)
        (i := ⟨0, hM⟩) (j := ⟨M - 1, by omega⟩) (Fin.mk_le_mk.2 (Nat.zero_le _))
      simpa only [h0, sub_zero] using h5
    exact eNorm_sub_le.trans (add_le_add le_rfl h4)
  calc TorusVariation.rVar r z
      ≤ TorusVariation.rVar r (fun N => z (min N (M - 1))) + TorusVariation.rVar r (fun N => if M ≤ N then c else 0) := by
        conv_lhs => rw [e]
        exact TorusVariation.rVar_add_le hr _ _
    _ ≤ V + 2 * (‖F‖ₑ + V) := add_le_add h1 (h2.trans (mul_le_mul_right h3 _))
    _ = 3 * V + 2 * ‖F‖ₑ := by ring

/-- On `{0, …, M-1}` the variation is attained on a single nondecreasing sequence of length
`M + 1`. -/
theorem exists_max_path {r : ℝ} (hr : 0 < r) {M : ℕ} (hM : 0 < M) (z : Fin M → ℂ) :
    ∃ g : Fin (M + 1) → Fin M, Monotone g ∧
      TorusVariation.rVar r z ≤
        ENNReal.ofReal ((∑ l : Fin M, ‖z (g l.succ) - z (g l.castSucc)‖ ^ r) ^ (1 / r)) := by
  classical
  set Φ : (Fin (M + 1) → Fin M) → ℝ :=
    fun g => ∑ l : Fin M, ‖z (g l.succ) - z (g l.castSucc)‖ ^ r with hΦ
  have hne : (Finset.univ.filter fun g : Fin (M + 1) → Fin M => Monotone g).Nonempty :=
    ⟨fun _ => ⟨0, hM⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, monotone_const⟩⟩
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image _ Φ hne
  refine ⟨g, (Finset.mem_filter.1 hg).2, ?_⟩
  refine iSup_le fun J => iSup_le fun t => iSup_le fun ht => ?_
  have hJ : J + 1 ≤ M := by
    have h := Fintype.card_le_of_injective t ht.injective
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  set g' : Fin (M + 1) → Fin M := fun l => t ⟨min (l : ℕ) J, by omega⟩ with hg'
  have hg'm : Monotone g' := fun a b hab =>
    ht.monotone (Fin.mk_le_mk.2 (min_le_min_right _ hab))
  have h1 : ∑ j : Fin J, ‖z (t j.succ) - z (t j.castSucc)‖ ^ r ≤ Φ g' := by
    have hJM : J ≤ M := by omega
    have e : ∀ j : Fin J, ‖z (t j.succ) - z (t j.castSucc)‖ ^ r =
        ‖z (g' (Fin.castLE hJM j).succ) - z (g' (Fin.castLE hJM j).castSucc)‖ ^ r := by
      intro j
      have hj := j.isLt
      have e1 : g' (Fin.castLE hJM j).succ = t j.succ := by
        refine congrArg t (Fin.ext ?_)
        simp only [Fin.val_succ, Fin.val_castLE]
        omega
      have e2 : g' (Fin.castLE hJM j).castSucc = t j.castSucc := by
        refine congrArg t (Fin.ext ?_)
        simp only [Fin.val_castSucc, Fin.val_castLE]
        omega
      rw [e1, e2]
    simp only [e, hΦ]
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun l : Fin M => ‖z (g' l.succ) - z (g' l.castSucc)‖ ^ r)
      (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hJM)))
      fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [Finset.sum_map] at h
    exact h
  have h2 : ∑ j : Fin J, ‖z (t j.succ) - z (t j.castSucc)‖ ^ r ≤ Φ g :=
    h1.trans (hmax g' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg'm⟩))
  have e3 : ∑ j : Fin J, ‖z (t j.succ) - z (t j.castSucc)‖ₑ ^ r =
      ENNReal.ofReal (∑ j : Fin J, ‖z (t j.succ) - z (t j.castSucc)‖ ^ r) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  have h0 : 0 ≤ ∑ j : Fin J, ‖z (t j.succ) - z (t j.castSucc)‖ ^ r :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [e3, ENNReal.ofReal_rpow_of_nonneg h0 (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow h0 h2 (by positivity))

/-! ## The integral with respect to `unF` -/

theorem lintegral_unF (G : (Fin d → ZMod m) → ℝ≥0∞) :
    ∫⁻ x, G x ∂unF d m = (∑ x, G x) * ((m : ℝ≥0∞)⁻¹) ^ d := by
  have h1 : ∀ x : Fin d → ZMod m, unF d m {x} = ((m : ℝ≥0∞)⁻¹) ^ d := by
    intro x
    unfold unF GroupBasis.unifPi
    rw [Measure.pi_singleton]
    have h2 : ∀ a : ZMod m, GroupBasis.unif m {a} = (m : ℝ≥0∞)⁻¹ := by
      intro a
      unfold GroupBasis.unif
      rw [smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
    simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [lintegral_fintype, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [h1]

/-! ## End of the proof -/

/-- **Part I, Theorem 1** from two weak type estimates (Propositions 6.2 and 6.3). -/
theorem czescI_of (h1 : ∀ p r : ℝ, 2 < p → 2 < r → Slaby p r)
    (h2 : ∀ p : ℝ, 1 < p → p < 2 → ∃ R : ℝ, ∀ r ≥ R, Slaby p r) : CzescI := by
  intro p r ⟨hp1, hp, hr⟩
  unfold TorusVariation.conjExp at hr
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = p.toReal := ⟨_, rfl⟩
  rw [← hP] at hr ⊢
  have hP1 : 1 < P := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.ne).2 hp1
    rwa [ENNReal.toReal_one, ← hP] at h
  have hP0 : 0 < P := by linarith
  have hr2 : 2 < r := (le_max_left _ _).trans_lt hr
  have hr0 : 0 < r := by linarith
  have hrP : P / (P - 1) < r := (le_max_right _ _).trans_lt hr
  have hrP' : P < r * (P - 1) := (div_lt_iff₀ (by linarith)).1 hrP
  -- two exponents on both sides of `P`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = r / (r - 1) := ⟨_, rfl⟩
  have hs1 : 1 < s := by
    rw [hs, one_lt_div (by linarith)]
    linarith
  have hsP : s < P := by
    rw [hs, div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨p₀, hp₀⟩ : ∃ q : ℝ, q = (P + s) / 2 := ⟨_, rfl⟩
  have hp₀1 : 1 < p₀ := by linarith
  have hp₀P : p₀ < P := by linarith
  have hsp₀ : r / (r - 1) < p₀ := by
    rw [← hs]
    linarith
  have hp₀r : p₀ / (p₀ - 1) < r := by
    have h := (div_lt_iff₀ (by linarith : (0 : ℝ) < r - 1)).1 hsp₀
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hp₁r : (P + 1) / (P + 1 - 1) < r := by
    rw [add_sub_cancel_right, div_lt_iff₀ hP0]
    nlinarith
  have s0 : Slaby p₀ r := slaby_all h1 h2 hp₀1 (max_lt hr2 hp₀r)
  have s1 : Slaby (P + 1) r := slaby_all h1 h2 (by linarith) (max_lt hr2 hp₁r)
  obtain ⟨C, hC0, H⟩ := mocny (p := P) hp₀1 hp₀P (lt_add_one P) (by linarith) s0 s1
  have hCtop : ENNReal.ofReal C ^ (1 / P) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ⟨3 * ENNReal.ofReal C ^ (1 / P) + 2,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hCtop, by simp⟩, ?_⟩
  intro d m _ _ hm a
  obtain ⟨F, hF⟩ : ∃ F : (Fin d → ZMod m) → ℂ,
      F = fun x => pol (chF d m) Finset.univ a Set.univ x := ⟨_, rfl⟩
  have hFx : ∀ x, pol (chF d m) Finset.univ a Set.univ x = F x := fun x => by rw [hF]
  simp only [hFx]
  obtain ⟨f, hf⟩ : ∃ f : (Fin d → ZMod m) → ℂ,
      f = fun u => ∑ y, a y * chF d m y (odwr d m u) := ⟨_, rfl⟩
  have hfF : ∀ x, f (odwr d m x) = F x := by
    intro x
    rw [hf, hF]
    simp only [odwr_odwr, pol_univ]
  have hM : 0 < m ^ d := pow_pos (NeZero.pos m) d
  -- sequences attaining the variation, and linearisation
  have hg : ∀ u : Fin d → ZMod m, ∃ g : Fin (m ^ d + 1) → Fin (m ^ d), Monotone g ∧
      TorusVariation.rVar r (fun i : Fin (m ^ d) => SumN f i u) ≤ ENNReal.ofReal
        ((∑ l : Fin (m ^ d), ‖SumN f (g l.succ) u - SumN f (g l.castSucc) u‖ ^ r) ^ (1 / r)) :=
    fun u => exists_max_path hr0 hM fun i : Fin (m ^ d) => SumN f i u
  choose g hgm hgV using hg
  obtain ⟨e, he⟩ := exists_nu_equiv (d := d) (m := m)
  obtain ⟨N, hN⟩ : ∃ N : (Fin d → ZMod m) → Fin (m ^ d + 1) → (Fin d → ZMod m),
      N = fun u l => e.symm (g u l) := ⟨_, rfl⟩
  have hNnu : ∀ u l, nu (N u l) = (g u l : ℕ) := fun u l => by
    rw [hN]
    exact he _
  have hNm : ∀ u, Monotone fun l => nu (N u l) := by
    intro u a b hab
    simp only [hNnu]
    exact hgm u hab
  have key := H d m (m ^ d) hm N hNm f
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin d → ZMod m) → ℝ, Φ = fun u =>
      ∑ l : Fin (m ^ d), ‖SumN f (nu (N u l.succ)) u - SumN f (nu (N u l.castSucc)) u‖ ^ r :=
    ⟨_, rfl⟩
  have hΦ0 : ∀ u, 0 ≤ Φ u := fun u => by
    rw [hΦ]
    exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have keyΦ : ∑ u, Φ u ^ (P / r) ≤ C * ∑ u, ‖f u‖ ^ P := by
    rw [hΦ]
    exact key
  obtain ⟨W, hW⟩ : ∃ W : (Fin d → ZMod m) → ℝ≥0∞,
      W = fun u => ENNReal.ofReal (Φ u ^ (1 / r)) := ⟨_, rfl⟩
  -- pointwise estimate
  have hpt : ∀ x : Fin d → ZMod m, (TorusVariation.rVar r fun V : Lex (Fin d → ℤ) =>
      pol (chF d m) Finset.univ a {y | codeF y ≤ V} x) ≤ 3 * W (odwr d m x) + 2 * ‖F x‖ₑ := by
    intro x
    have step1 := rVar_key_le (r := r) hr0 (chF d m) Finset.univ a codeF
      (fun y => nu (odwr d m y) + 1) (fun y _ z _ => codeF_le_iff y z) 0
      (fun y _ => Nat.succ_pos _) x
    have e1 : (fun V : ℕ => pol (chF d m) Finset.univ a {y | nu (odwr d m y) + 1 ≤ V} x) =
        fun V : ℕ => SumN f V (odwr d m x) := by
      funext V
      rw [hf]
      exact pol_eq_SumN a V x
    rw [e1] at step1
    have step2 := rVar_le_fin (r := r) (by linarith) hM (fun V => SumN f V (odwr d m x))
      (f (odwr d m x)) (SumN_zero _ _) (fun V hV => by
        rw [hf]
        exact SumN_full a hV _)
    have step3 : TorusVariation.rVar r (fun i : Fin (m ^ d) => SumN f i (odwr d m x)) ≤ W (odwr d m x) := by
      refine (hgV (odwr d m x)).trans_eq ?_
      rw [hW, hΦ]
      simp only [hNnu]
    rw [← hfF x]
    exact step1.trans (step2.trans (add_le_add (mul_le_mul_right step3 _) le_rfl))
  -- norm of `W`
  have hmeas : ∀ G : (Fin d → ZMod m) → ℝ≥0∞, AEMeasurable G (unF d m) := fun G =>
    (measurable_of_finite G).aemeasurable
  have hWP : ∫⁻ x, W (odwr d m x) ^ P ∂unF d m ≤ ENNReal.ofReal C * ∫⁻ x, ‖F x‖ₑ ^ P ∂unF d m := by
    have e1 : ∑ x, W (odwr d m x) ^ P = ENNReal.ofReal (∑ u, Φ u ^ (P / r)) := by
      rw [Equiv.sum_comp (odwr d m) fun u => W u ^ P,
        ENNReal.ofReal_sum_of_nonneg fun u _ => Real.rpow_nonneg (hΦ0 u) _]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hW]
      dsimp only
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hΦ0 u) _) hP0.le,
        ← Real.rpow_mul (hΦ0 u), one_div_mul_eq_div]
    have e2 : ∑ x, ‖F x‖ₑ ^ P = ENNReal.ofReal (∑ u, ‖f u‖ ^ P) := by
      rw [← Equiv.sum_comp (odwr d m) fun u => ‖f u‖ ^ P,
        ENNReal.ofReal_sum_of_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hfF, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP0.le]
    rw [lintegral_unF, lintegral_unF, e1, e2, ← mul_assoc, ← ENNReal.ofReal_mul hC0]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal keyΦ) _
  have hWn : TorusMaximal.nrm P (unF d m) (fun x => W (odwr d m x)) ≤
      ENNReal.ofReal C ^ (1 / P) * TorusMaximal.nrm P (unF d m) fun x => ‖F x‖ₑ := by
    unfold TorusMaximal.nrm
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / P)]
    exact ENNReal.rpow_le_rpow hWP (by positivity)
  calc TorusMaximal.nrm P (unF d m) (fun x => TorusVariation.rVar r fun V : Lex (Fin d → ℤ) =>
        pol (chF d m) Finset.univ a {y | codeF y ≤ V} x)
      ≤ TorusMaximal.nrm P (unF d m) (fun x => 3 * W (odwr d m x) + 2 * ‖F x‖ₑ) :=
        TorusMaximal.nrm_mono hP0.le (ae_of_all _ hpt)
    _ ≤ TorusMaximal.nrm P (unF d m) (fun x => 3 * W (odwr d m x)) +
          TorusMaximal.nrm P (unF d m) (fun x => 2 * ‖F x‖ₑ) :=
        TorusMaximal.nrm_add_le hP1.le (hmeas _) (hmeas _)
    _ = 3 * TorusMaximal.nrm P (unF d m) (fun x => W (odwr d m x)) +
          2 * TorusMaximal.nrm P (unF d m) (fun x => ‖F x‖ₑ) := by
        rw [TorusMaximal.nrm_const_mul hP0 3 (hmeas _), TorusMaximal.nrm_const_mul hP0 2 (hmeas _)]
    _ ≤ 3 * (ENNReal.ofReal C ^ (1 / P) * TorusMaximal.nrm P (unF d m) fun x => ‖F x‖ₑ) +
          2 * TorusMaximal.nrm P (unF d m) (fun x => ‖F x‖ₑ) :=
        add_le_add (mul_le_mul_right hWn _) le_rfl
    _ = (3 * ENNReal.ofReal C ^ (1 / P) + 2) * TorusMaximal.nrm P (unF d m) fun x => ‖F x‖ₑ := by ring

end CompactVariation

#print axioms CompactVariation.czescI_of
