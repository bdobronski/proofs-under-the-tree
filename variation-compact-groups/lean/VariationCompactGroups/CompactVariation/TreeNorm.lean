import VariationCompactGroups.CompactVariation.TreePointwise
import VariationCompactGroups.TorusVariation.Lepingle
import VariationCompactGroups.GroupBasis.Finite

/-!
# Positive part: Lemma 4.1, the norm of the majorant and the end of the proof

Paper: `variation-compact-groups.tex`, Part I, §4,
step 5 (formula (4.6)) and the conclusion.

* `mart_war`: variation of a martingale with increments `D_j` in terms of sums (Lépingle and the
  square function);
* `norma_WT`: (4.6);
* `drzewo`: Lemma 4.1.

Two results of other modules are hypotheses of the theorem `drzewo`: the existence of the majorant
(`majoranta`) and its square function inequality (`kwadratowe`).
-/

open scoped ENNReal ComplexConjugate
open MeasureTheory

noncomputable section

namespace CompactVariation

namespace Drz

open TorusVariation Function

/-! ## Variation of a martingale in terms of sums -/

/-- **Lépingle and the square function in terms of sums.** `D j` depends on the digits `≤ j` and
has mean zero in the digit `j`; the constant does not depend on the number of digits or on `m`. -/
theorem mart_war {r q : ℝ} (hr : 2 < r) (hq : 1 < q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d m : ℕ) [NeZero m] (D : Fin d → (Fin d → ZMod m) → ℂ),
      (∀ j x y, (∀ k, k ≤ j → x k = y k) → D j x = D j y) →
      (∀ j x, ∑ u : ZMod m, D j (update x j u) = 0) →
      ∑ x, (Vm r D x) ^ q ≤ K * ∑ x, (∑ j, ‖D j x‖ ^ 2) ^ (q / 2) := by
  have hq0 : 0 < q := by linarith
  set p : ℝ≥0∞ := ENNReal.ofReal q with hp
  have hp1 : 1 < p := by
    rw [hp, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hq0).2 hq
  have hpt : p < ∞ := ENNReal.ofReal_lt_top
  have hpr : p.toReal = q := ENNReal.toReal_ofReal hq0.le
  obtain ⟨C, hC, hL⟩ := TorusVariation.lepingle_aux hp1 hpt hr
  obtain ⟨b, hb, hS⟩ := TorusMaximal.exists_sqBound hp1 hpt
  have hb0 : 0 ≤ b := by linarith
  refine ⟨(C.toReal * b) ^ q, by positivity, ?_⟩
  intro d m _ D hdep hmean
  set mm : Fin d → ℕ := fun _ => m with hmm
  haveI : ∀ j, NeZero (mm j) := fun _ => inferInstanceAs (NeZero m)
  set μ : Measure (Fin d → ZMod m) := GroupBasis.unifPi mm with hμ
  haveI : IsProbabilityMeasure μ := by
    rw [hμ]
    exact inferInstanceAs (IsProbabilityMeasure (GroupBasis.unifPi mm))
  set ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin d → ZMod m)) :=
    GroupBasis.coordFiltration mm with hℱ
  set X : ℕ → (Fin d → ZMod m) → ℂ := fun k x => Msum D k x with hX
  -- weights of the atoms
  set w : ℝ≥0∞ := ENNReal.ofReal (∏ j, (mm j : ℝ)⁻¹) with hw
  have hw0 : w ≠ 0 := by
    rw [hw, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact GroupBasis.prod_inv_pos mm
  have hwt : w ≠ ∞ := ENNReal.ofReal_ne_top
  have hsing : ∀ x : Fin d → ZMod m, μ {x} = w := fun x => GroupBasis.unifPi_singleton mm x
  have hlint : ∀ g : (Fin d → ZMod m) → ℝ≥0∞, ∫⁻ x, g x ∂μ = (∑ x, g x) * w := by
    intro g
    rw [lintegral_fintype, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [hsing]
  -- adaptedness
  have hXdep : ∀ k x y, (∀ i : Fin d, (i : ℕ) < k → x i = y i) → X k x = X k y := by
    intro k x y h
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · exact hdep j x y fun i hi => h i (lt_of_le_of_lt (Fin.le_def.1 hi) hj)
    · rfl
  have hadp : StronglyAdapted ℱ X := by
    intro k
    have hmeas : Measurable[ℱ k] (X k) := by
      intro t _ x y h
      change X k x ∈ t ↔ X k y ∈ t
      rw [hXdep k x y h]
    exact hmeas.stronglyMeasurable
  have hint : ∀ k, Integrable (X k) μ := fun k => Integrable.of_finite
  have hmart : Martingale X ℱ μ := by
    refine martingale_nat hadp hint fun k => ?_
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) (hint (k + 1))
      (fun s _ _ => (hint k).integrableOn) (fun s hs _ => ?_) (hadp k).aestronglyMeasurable
    by_cases hk : k < d
    swap
    · have e : X (k + 1) = X k := by
        funext x
        refine Finset.sum_congr rfl fun j _ => ?_
        have := j.isLt
        rw [ite_eq_left (show (j : ℕ) < k + 1 by omega), ite_eq_left (show (j : ℕ) < k by omega)]
      rw [e]
    set kk : Fin d := ⟨k, hk⟩ with hkk
    have e : X (k + 1) = fun x => X k x + D kk x := funext fun x => Msum_succ D kk x
    have hsinv : ∀ x u, update x kk u ∈ s ↔ x ∈ s := by
      intro x u
      refine hs _ _ fun l hl => update_of_ne (fun c => ?_) _ _
      rw [c] at hl
      exact lt_irrefl k hl
    have hzero : ∫ x in s, D kk x ∂μ = 0 := by
      classical
      rw [← integral_indicator (MeasurableSet.of_discrete), integral_fintype Integrable.of_finite]
      have hreal : ∀ x : Fin d → ZMod m, μ.real {x} = w.toReal := fun x => by
        rw [measureReal_def, hsing]
      simp only [hreal]
      rw [← Finset.smul_sum]
      suffices h : ∑ x, s.indicator (D kk) x = 0 by rw [h, smul_zero]
      -- sum over the fibres of the digit `k`
      have hinv : Involutive fun z : (Fin d → ZMod m) × ZMod m =>
          (update z.1 kk z.2, z.1 kk) := by
        intro z
        simp only [update_self, update_idem, update_eq_self]
      have h1 : ∑ z : (Fin d → ZMod m) × ZMod m, s.indicator (D kk) (update z.1 kk z.2) =
          ∑ z : (Fin d → ZMod m) × ZMod m, s.indicator (D kk) z.1 :=
        Equiv.sum_comp (hinv.toPerm _) fun z => s.indicator (D kk) z.1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
      have h2 : ∀ x, ∑ u : ZMod m, s.indicator (D kk) (update x kk u) = 0 := by
        intro x
        by_cases hx : x ∈ s
        · rw [← hmean kk x]
          exact Finset.sum_congr rfl fun u _ => Set.indicator_of_mem ((hsinv x u).2 hx) _
        · exact Finset.sum_eq_zero fun u _ =>
            Set.indicator_of_notMem (fun c => hx ((hsinv x u).1 c)) _
      simp only [h2, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, ZMod.card] at h1
      rw [← Finset.smul_sum] at h1
      exact (smul_eq_zero.1 h1.symm).resolve_left (NeZero.ne m)
    rw [e]
    rw [integral_add (hint k).integrableOn Integrable.of_finite, hzero, add_zero]
  have hmem : ∀ j, MemLp (X j) p μ := fun j => MemLp.of_discrete
  -- Lépingle and the square function
  have h1 := hL (Fin d → ZMod m) μ ℱ X hmart hmem d
  have h2 := (hS (Fin d → ZMod m) μ ℱ X hmart hmem d).1
  set Q : (Fin d → ZMod m) → ℝ := fun x => √(∑ j, ‖D j x‖ ^ 2) with hQ
  have hsq : (fun x => √(∑ j ∈ Finset.range (d + 1), ‖TorusBasis.mdiff X j x‖ ^ 2)) = Q := by
    funext x
    simp only [hQ]
    congr 1
    rw [Finset.sum_range_succ']
    have h0 : TorusBasis.mdiff X 0 x = 0 := by
      change Msum D 0 x = 0
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (Nat.not_lt_zero _)
    rw [h0, norm_zero, zero_pow two_ne_zero, add_zero]
    rw [← Fin.sum_univ_eq_sum_range fun j => ‖TorusBasis.mdiff X (j + 1) x‖ ^ 2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : TorusBasis.mdiff X ((j : ℕ) + 1) x = D j x := by
      change Msum D ((j : ℕ) + 1) x - Msum D j x = D j x
      rw [Msum_succ]
      ring
    rw [e]
  rw [hsq] at h2
  rw [TorusMaximal.eLpNorm_eq_nrm (zero_lt_one.trans hp1).ne' hpt.ne (hint d).aestronglyMeasurable,
    TorusMaximal.eLpNorm_eq_nrm (zero_lt_one.trans hp1).ne' hpt.ne
      (StronglyMeasurable.of_discrete.aestronglyMeasurable (f := Q)), hpr] at h2
  rw [hpr] at h1
  have h3 := h1.trans (mul_le_mul' le_rfl h2)
  have h4 := ENNReal.rpow_le_rpow h3 hq0.le
  rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, TorusMaximal.nrm_rpow hq0, TorusMaximal.nrm_rpow hq0,
    hlint, hlint, ← mul_assoc] at h4
  have h5 := (ENNReal.mul_le_mul_iff_left hw0 hwt).1 h4
  have hr1 : 1 ≤ r := by linarith
  have eL : ∀ x, (rVar r fun j : Fin (d + 1) => X j x) ^ q =
      ENNReal.ofReal ((Vm r D x) ^ q) := by
    intro x
    have hne : (rVar r fun j : Fin (d + 1) => X j x) ≠ ∞ := rVar_ne_top_fin hr1 _
    rw [← ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ Vm r D x from ENNReal.toReal_nonneg) hq0.le]
    exact congrArg (· ^ q) (ENNReal.ofReal_toReal hne).symm
  have eR : ∀ x, ‖Q x‖ₑ ^ q = ENNReal.ofReal ((∑ j, ‖D j x‖ ^ 2) ^ (q / 2)) := by
    intro x
    have hs : (0 : ℝ) ≤ ∑ j, ‖D j x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hq0.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hs]
    congr 2
    ring
  have eC : (C * ENNReal.ofReal b) ^ q = ENNReal.ofReal ((C.toReal * b) ^ q) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
  simp only [eL, eR, eC] at h5
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ =>
      Real.rpow_nonneg (show 0 ≤ Vm r D x from ENNReal.toReal_nonneg) _,
    ← ENNReal.ofReal_sum_of_nonneg fun x _ =>
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _,
    ← ENNReal.ofReal_mul (by positivity)] at h5
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ =>
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _))).1 h5

/-! ## The norm of the majorant, (4.6) -/

variable {d m : ℕ} [NeZero m] {r q Cm σ : ℝ} {W : (ZMod m → ℂ) → ZMod m → ℝ}
  {f : (Fin d → ZMod m) → ℂ} {Tr : Finset (Kafel d m)} {pT : Kafel d m} {ξ : Fin d → ZMod m}

theorem mem_maks {p : Kafel d m} : p ∈ maks Tr ↔ p ∈ Tr ∧ ∀ u ∈ Tr, p ≤ u → u = p := by
  unfold maks
  rw [Finset.mem_filter]

/-- The norm of the first term. -/
theorem norma_A (hq : 0 < q) (hC : 0 ≤ Cm) (hW : Maj m r q Cm W) (hσ : 0 ≤ σ)
    (hT : CompactVariation.Drzewo Tr pT ξ) (hS : SizeLE q Tr f σ) :
    ∑ y, (Aw W f Tr y) ^ q ≤ 7 * Cm * σ ^ q * pT.S.card := by
  have hdisj : ∀ (y : Fin d → ZMod m), ∀ p ∈ maks Tr, ∀ p' ∈ maks Tr, y ∈ p.S → y ∈ p'.S →
      p = p' := by
    intro y p hp p' hp' hy hy'
    rw [mem_maks] at hp hp'
    rcases porown hT hp.1 hp'.1 hy hy' with h | h
    · exact (hp.2 p' hp'.1 h).symm
    · exact hp'.2 p hp.1 h
  have h1 : ∀ y, (Aw W f Tr y) ^ q =
      ∑ p ∈ maks Tr, if y ∈ p.S then W (obc f p) (y p.j) ^ q else 0 := by
    intro y
    unfold Aw
    by_cases h : ∃ p ∈ maks Tr, y ∈ p.S
    · obtain ⟨p, hp, hy⟩ := h
      rw [Finset.sum_eq_single_of_mem p hp, Finset.sum_eq_single_of_mem p hp, ite_eq_left hy,
        ite_eq_left hy]
      · intro p' hp' hne
        exact ite_eq_right fun hy' => hne (hdisj y p' hp' p hp hy' hy)
      · intro p' hp' hne
        exact ite_eq_right fun hy' => hne (hdisj y p' hp' p hp hy' hy)
    · push Not at h
      rw [Finset.sum_eq_zero fun p hp => ite_eq_right (h p hp),
        Finset.sum_eq_zero fun p hp => ite_eq_right (h p hp), Real.zero_rpow hq.ne']
  have h2 : ∀ p ∈ maks Tr, ∑ y ∈ p.S, W (obc f p) (y p.j) ^ q ≤ 7 * Cm * σ ^ q * p.S.card := by
    intro p hp
    have hpT := (mem_maks.1 hp).1
    have hK : ∑ y ∈ p.S, W (obc f p) (y p.j) ^ q ≤ ∑ y ∈ p.K, W (obc f p) (y p.j) ^ q :=
      Finset.sum_le_sum_of_subset_of_nonneg p.S_subset_K fun _ _ _ =>
        Real.rpow_nonneg (hW.nonneg _ _) _
    have hbd : ∑ y ∈ p.K, W (obc f p) (y p.j) ^ q ≤
        Cm * ∑ y ∈ p.K, ‖obc f p (y p.j)‖ ^ q := by
      rw [suma_warstwy p fun u => W (obc f p) u ^ q, suma_warstwy p fun u => ‖obc f p u‖ ^ q]
      calc (wl p : ℝ) * ∑ u, W (obc f p) u ^ q
          ≤ (wl p : ℝ) * (Cm * ∑ u, ‖obc f p u‖ ^ q) :=
            mul_le_mul_of_nonneg_left (hW.bd _) (Nat.cast_nonneg _)
        _ = _ := by ring
    have hst : ∑ y ∈ p.K, ‖obc f p (y p.j)‖ ^ q = ∑ y ∈ p.Sst, ‖locf f p y‖ ^ q := by
      rw [Sst_eq_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y hy => ?_
      unfold obc
      split_ifs with h
      · rw [locf_eq f p hy, norm_mul, norm_chF, one_mul]
      · rw [norm_zero, Real.zero_rpow hq.ne']
    have h7 : (p.Sst.card : ℝ) ≤ 7 * p.S.card := by exact_mod_cast p.card_Sst_le
    calc ∑ y ∈ p.S, W (obc f p) (y p.j) ^ q
        ≤ Cm * ∑ y ∈ p.Sst, ‖locf f p y‖ ^ q := by rw [← hst]; exact hK.trans hbd
      _ ≤ Cm * (σ ^ q * (7 * p.S.card)) :=
          mul_le_mul_of_nonneg_left ((hS.1 p hpT).trans
            (mul_le_mul_of_nonneg_left h7 (Real.rpow_nonneg hσ _))) hC
      _ = 7 * Cm * σ ^ q * p.S.card := by ring
  have h3 : ∑ p ∈ maks Tr, (p.S.card : ℝ) ≤ pT.S.card := by
    have hpd : (↑(maks Tr) : Set (Kafel d m)).PairwiseDisjoint fun p => p.S := by
      intro p hp p' hp' hne
      refine Finset.disjoint_left.2 fun y hy hy' => hne (hdisj y p hp p' hp' hy hy')
    have hsub : (maks Tr).biUnion (fun p => p.S) ⊆ pT.S := by
      intro y hy
      obtain ⟨p, hp, hy⟩ := Finset.mem_biUnion.1 hy
      exact (hT.2.1 p (mem_maks.1 hp).1).1 hy
    have := Finset.card_le_card hsub
    rw [Finset.card_biUnion hpd] at this
    exact_mod_cast this
  calc ∑ y, (Aw W f Tr y) ^ q
      = ∑ p ∈ maks Tr, ∑ y ∈ p.S, W (obc f p) (y p.j) ^ q := by
        simp only [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ p ∈ maks Tr, 7 * Cm * σ ^ q * p.S.card := Finset.sum_le_sum h2
    _ = 7 * Cm * σ ^ q * ∑ p ∈ maks Tr, (p.S.card : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 7 * Cm * σ ^ q * pT.S.card :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity) (Real.rpow_nonneg hσ _))

open Classical in
/-- The increments `a_j^♭` at the levels in `I_j`. -/
def delta (hm : 2 ≤ m) (f : (Fin d → ZMod m) → ℂ) (Tr : Finset (Kafel d m)) (ξ : Fin d → ZMod m)
    (j : Fin d) (y : Fin d → ZMod m) : ℂ :=
  if Ij hm Tr ξ j y then aflat f ξ j y (y j) else 0

theorem delta_dep (hm : 2 ≤ m) (j : Fin d) (x y : Fin d → ZMod m) (h : ∀ k, k ≤ j → x k = y k) :
    delta hm f Tr ξ j x = delta hm f Tr ξ j y := by
  classical
  unfold delta
  refine if_congr (Ij_congr hm fun k hk => h k hk.le) ?_ rfl
  rw [aflat_congr f ξ (fun k hk => h k hk.le), h j le_rfl]

theorem W_zero {r q Cm : ℝ} {W : (ZMod m → ℂ) → ZMod m → ℝ} (hW : Maj m r q Cm W)
    (u : ZMod m) : W (fun _ => 0) u = 0 := by
  have h := hW.smul 0 (fun _ => 0) u
  rw [zero_smul, norm_zero, zero_mul] at h
  exact h

open Classical in
theorem norm_delta_le (hm : 2 ≤ m) (j : Fin d) (y : Fin d → ZMod m) :
    ‖delta hm f Tr ξ j y‖ ≤
      if Ij hm Tr ξ j y then ‖Dminus f ξ j y‖ + ‖Dplus f ξ j y‖ else 0 := by
  unfold delta
  by_cases h : Ij hm Tr ξ j y
  · rw [ite_eq_left h, ite_eq_left h, norm_aflat f ξ hm]
    exact norm_add_le _ _
  · rw [ite_eq_right h, ite_eq_right h, norm_zero]

open Classical in
/-- Square functions from the size. -/
theorem norma_kw (hq : 0 < q) (hq2 : q ≤ 2) (hσ : 0 ≤ σ) (hm : 2 ≤ m) (hT : CompactVariation.Drzewo Tr pT ξ)
    (hS : SizeLE q Tr f σ) (D : Fin d → (Fin d → ZMod m) → ℂ)
    (hD : ∀ j y, ‖D j y‖ ≤
      if Ij hm Tr ξ j y then ‖Dminus f ξ j y‖ + ‖Dplus f ξ j y‖ else 0) :
    ∑ y, (∑ j, ‖D j y‖ ^ 2) ^ (q / 2) ≤ 4 * σ ^ q * pT.S.card := by
  classical
  have hq20 : 0 < q / 2 := by linarith
  have hq21 : q / 2 ≤ 1 := by linarith
  set Gm : (Fin d → ZMod m) → ℝ := fun y => ∑ j ∈ poziomy Tr pT ξ y, ‖Dminus f ξ j y‖ ^ 2 with hGm
  set Gp : (Fin d → ZMod m) → ℝ := fun y => ∑ j ∈ poziomy Tr pT ξ y, ‖Dplus f ξ j y‖ ^ 2 with hGp
  have hGm0 : ∀ y, 0 ≤ Gm y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGp0 : ∀ y, 0 ≤ Gp y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hIj : ∀ j y, Ij hm Tr ξ j y → j ∈ poziomy Tr pT ξ y ∧ y ∈ pT.S := by
    intro j y h
    have h1 := h.2
    have h2 := hT.2.1 _ h1
    exact ⟨(mem_poziomy hm).2 ⟨h1, h2⟩, h2.1 (mem_pelny_S.2 fun _ _ => rfl)⟩
  have h0 : ∀ j y, ¬ Ij hm Tr ξ j y → ‖D j y‖ = 0 := by
    intro j y h
    exact le_antisymm ((hD j y).trans_eq (ite_eq_right h)) (norm_nonneg _)
  have hle : ∀ y ∈ pT.S, ∑ j, ‖D j y‖ ^ 2 ≤ 2 * (Gm y + Gp y) := by
    intro y _
    have h1 : ∑ j, ‖D j y‖ ^ 2 ≤
        ∑ j ∈ poziomy Tr pT ξ y, 2 * (‖Dminus f ξ j y‖ ^ 2 + ‖Dplus f ξ j y‖ ^ 2) := by
      have e : ∑ j ∈ poziomy Tr pT ξ y, ‖D j y‖ ^ 2 = ∑ j, ‖D j y‖ ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        rw [h0 j y fun c => hj (hIj j y c).1, zero_pow two_ne_zero]
      rw [← e]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 : ‖D j y‖ ≤ ‖Dminus f ξ j y‖ + ‖Dplus f ξ j y‖ := by
        refine (hD j y).trans ?_
        split_ifs
        · exact le_rfl
        · positivity
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖Dminus f ξ j y‖ - ‖Dplus f ξ j y‖)]
    refine h1.trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hpt : ∀ y ∈ pT.S, (∑ j, ‖D j y‖ ^ 2) ^ (q / 2) ≤
      2 * (Gm y ^ (q / 2) + Gp y ^ (q / 2)) := by
    intro y hy
    have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hle y hy) hq20.le
    have h2 : (2 : ℝ) ^ (q / 2) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq21
      rwa [Real.rpow_one] at this
    rw [Real.mul_rpow (by norm_num) (add_nonneg (hGm0 y) (hGp0 y))] at h1
    refine h1.trans (mul_le_mul h2 (Real.rpow_add_le_add_rpow (hGm0 y) (hGp0 y) hq20.le hq21)
      (Real.rpow_nonneg (add_nonneg (hGm0 y) (hGp0 y)) _) (by norm_num))
  have hsupp : ∑ y, (∑ j, ‖D j y‖ ^ 2) ^ (q / 2) = ∑ y ∈ pT.S, (∑ j, ‖D j y‖ ^ 2) ^ (q / 2) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    rw [Finset.sum_eq_zero fun j _ => by
      rw [h0 j y fun c => hy (hIj j y c).2, zero_pow two_ne_zero], Real.zero_rpow hq20.ne']
  rw [hsupp]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 := hS.2.1 pT ξ hT.2.2
  have h2 := hS.2.2 pT ξ hT.2.2
  have e : 4 * σ ^ q * (pT.S.card : ℝ) = 2 * (σ ^ q * pT.S.card + σ ^ q * pT.S.card) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)

theorem cztery {a b c e q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hq : 0 ≤ q) :
    (a + b + c + e) ^ q ≤ 4 ^ q * (a ^ q + b ^ q + c ^ q + e ^ q) := by
  set M := max (max a b) (max c e) with hM
  have hM0 : 0 ≤ M := le_trans ha ((le_max_left _ _).trans (le_max_left _ _))
  have h1 : a + b + c + e ≤ 4 * M := by
    have h1 : a ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : b ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have h3 : c ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have h4 : e ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hsum : M ^ q ≤ a ^ q + b ^ q + c ^ q + e ^ q := by
    have ha' := Real.rpow_nonneg ha q
    have hb' := Real.rpow_nonneg hb q
    have hc' := Real.rpow_nonneg hc q
    have he' := Real.rpow_nonneg he q
    rcases max_choice (max a b) (max c e) with h | h
    · rcases max_choice a b with h' | h'
      · rw [hM, h, h']
        linarith
      · rw [hM, h, h']
        linarith
    · rcases max_choice c e with h' | h'
      · rw [hM, h, h']
        linarith
      · rw [hM, h, h']
        linarith
  refine (Real.rpow_le_rpow (by positivity) h1 hq).trans ?_
  rw [Real.mul_rpow (by norm_num) hM0]
  exact mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num) _)

/-- **(4.6).** `C'` is the constant of the square function inequality, `K` the constant from
`mart_war`. -/
theorem norma_WT {C' K : ℝ} (hq : 0 < q) (hq2 : q ≤ 2) (hC : 0 ≤ Cm) (hW : Maj m r q Cm W)
    (hσ : 0 ≤ σ) (hm : 2 ≤ m) (hT : CompactVariation.Drzewo Tr pT ξ) (hS : SizeLE q Tr f σ) (hC' : 0 ≤ C')
    (hkw : ∀ δ : Fin d → (Fin d → ZMod m) → ℂ,
      (∀ j x y, (∀ k ≤ j, x k = y k) → δ j x = δ j y) →
      ∑ x, (∑ j, W (fun t => δ j (Function.update x j t)) (x j) ^ 2) ^ (q / 2) ≤
        C' * ∑ x, (∑ j, ‖δ j x‖ ^ 2) ^ (q / 2))
    (hK : 0 ≤ K)
    (hmart : ∀ D : Fin d → (Fin d → ZMod m) → ℂ,
      (∀ j x y, (∀ k, k ≤ j → x k = y k) → D j x = D j y) →
      (∀ j x, ∑ u : ZMod m, D j (update x j u) = 0) →
      ∑ x, (Vm r D x) ^ q ≤ K * ∑ x, (∑ j, ‖D j x‖ ^ 2) ^ (q / 2)) :
    ∑ y ∈ pT.S, (WT r hm W f Tr ξ y) ^ q ≤
      4 ^ q * (7 * Cm + 4 * C' + 8 * K) * σ ^ q * pT.S.card := by
  classical
  set N : ℝ := σ ^ q * pT.S.card with hN
  have hN0 : 0 ≤ N := mul_nonneg (Real.rpow_nonneg hσ _) (Nat.cast_nonneg _)
  -- term A
  have hA : ∑ y ∈ pT.S, (Aw W f Tr y) ^ q ≤ 7 * Cm * N := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
      Real.rpow_nonneg (Aw_nonneg hW f Tr y) _).trans ((norma_A hq hC hW hσ hT hS).trans_eq ?_)
    rw [hN]
    ring
  -- term B
  have hdel : ∑ y, (∑ j, ‖delta hm f Tr ξ j y‖ ^ 2) ^ (q / 2) ≤ 4 * N := by
    have := norma_kw hq hq2 hσ hm hT hS (delta hm f Tr ξ) fun j y => norm_delta_le hm j y
    rw [hN]
    linarith
  have hB : ∑ y ∈ pT.S, (Bw hm W f Tr ξ y) ^ q ≤ C' * (4 * N) := by
    have h0 : ∀ y, 0 ≤ Bw hm W f Tr ξ y := fun y => Real.sqrt_nonneg _
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
      Real.rpow_nonneg (h0 y) _).trans ?_
    have e : ∀ y, (Bw hm W f Tr ξ y) ^ q =
        (∑ j, W (fun t => delta hm f Tr ξ j (update y j t)) (y j) ^ 2) ^ (q / 2) := by
      intro y
      have h1 : ∀ j : Fin d, W (fun t => delta hm f Tr ξ j (update y j t)) (y j) ^ 2 =
          if Ij hm Tr ξ j y then W (aflat f ξ j y) (y j) ^ 2 else 0 := by
        intro j
        have hag : ∀ t : ZMod m, ∀ k, k < j → update y j t k = y k := fun t k hk =>
          update_of_ne hk.ne _ _
        by_cases hI : Ij hm Tr ξ j y
        · have e : (fun t => delta hm f Tr ξ j (update y j t)) = aflat f ξ j y := by
            funext t
            unfold delta
            rw [ite_eq_left ((Ij_congr hm (hag t)).2 hI), aflat_congr f ξ (hag t), update_self]
          rw [e, ite_eq_left hI]
        · have e : (fun t => delta hm f Tr ξ j (update y j t)) = fun _ => 0 := by
            funext t
            unfold delta
            exact ite_eq_right fun c => hI ((Ij_congr hm (hag t)).1 c)
          rw [e, ite_eq_right hI, W_zero hW, zero_pow two_ne_zero]
      simp only [h1]
      have h2 : (0 : ℝ) ≤ ∑ j, (if Ij hm Tr ξ j y then W (aflat f ξ j y) (y j) ^ 2 else 0) :=
        Finset.sum_nonneg fun j _ => by
          split_ifs
          · positivity
          · exact le_rfl
      unfold Bw
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h2]
      congr 1
      ring
    simp only [e]
    exact (hkw (delta hm f Tr ξ) fun j x y h => delta_dep hm j x y h).trans
      (mul_le_mul_of_nonneg_left hdel hC')
  -- martingale terms
  have hmean : ∀ (j : Fin d) (x : Fin d → ZMod m) (γ : Fin d → ZMod m), γ j ≠ ξ j →
      ∑ u : ZMod m, chF d m (γ - ξ) (update x j u) = 0 := by
    intro j x γ hne
    have e : ∀ u : ZMod m, chF d m (γ - ξ) (update x j u) =
        chF d m (γ - ξ) (update x j 0) * GroupBasis.charZ m ((γ - ξ) j) u := by
      intro u
      have h1 : update x j u = update x j 0 + Pi.single j u := by
        funext k
        by_cases hk : k = j
        · subst hk
          rw [update_self, Pi.add_apply, update_self, Pi.single_eq_same, zero_add]
        · rw [update_of_ne hk, Pi.add_apply, update_of_ne hk, Pi.single_eq_of_ne hk, add_zero]
      rw [h1]
      unfold chF
      rw [GroupBasis.charF_add_right, GroupBasis.charF_single]
    rw [Finset.sum_congr rfl fun u _ => e u, ← Finset.mul_sum, GroupBasis.sum_charZ, ite_eq_right, mul_zero]
    rw [Pi.sub_apply, sub_eq_zero]
    exact hne
  have hsum0 : ∀ (j : Fin d) (x : Fin d → ZMod m) (s : Finset (Fin d → ZMod m)),
      (∀ γ ∈ s, γ j ≠ ξ j) →
      ∑ u : ZMod m, conj (chF d m ξ (update x j u)) *
        ∑ γ ∈ s, hatF f γ * chF d m γ (update x j u) = 0 := by
    intro j x s hs
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have e : ∀ u : ZMod m, conj (chF d m ξ (update x j u)) *
        (hatF f γ * chF d m γ (update x j u)) =
        hatF f γ * chF d m (γ - ξ) (update x j u) := by
      intro u
      rw [mul_left_comm, conj_mul_chF]
    simp only [e]
    rw [← Finset.mul_sum, hmean j x γ (hs γ hγ), mul_zero]
  have hIu : ∀ (j : Fin d) (x : Fin d → ZMod m) (u : ZMod m),
      Ij hm Tr ξ j (update x j u) ↔ Ij hm Tr ξ j x := fun j x u =>
    Ij_congr hm fun k hk => update_of_ne hk.ne _ _
  have hne_m : ∀ (j : Fin d), ∀ γ ∈ (Finset.univ.filter fun γ : Fin d → ZMod m =>
      (∀ k, j < k → γ k = ξ k) ∧ (γ j).val < (ξ j).val), γ j ≠ ξ j := by
    intro j γ hγ e
    exact (Finset.mem_filter.1 hγ).2.2.ne (congrArg ZMod.val e)
  have hne_p : ∀ (j : Fin d), ∀ γ ∈ (Finset.univ.filter fun γ : Fin d → ZMod m =>
      (∀ k, j < k → γ k = ξ k) ∧ (ξ j).val < (γ j).val), γ j ≠ ξ j := by
    intro j γ hγ e
    exact (Finset.mem_filter.1 hγ).2.2.ne' (congrArg ZMod.val e)
  have hmM : ∀ j x, ∑ u : ZMod m, DM hm f Tr ξ j (update x j u) = 0 := by
    intro j x
    unfold DM
    by_cases hI : Ij hm Tr ξ j x
    · simp only [ite_eq_left ((hIu j x _).2 hI)]
      exact hsum0 j x _ (hne_m j)
    · exact Finset.sum_eq_zero fun u _ => ite_eq_right fun c => hI ((hIu j x u).1 c)
  have hmP : ∀ j x, ∑ u : ZMod m, DP hm f Tr ξ j (update x j u) = 0 := by
    intro j x
    unfold DP
    by_cases hI : Ij hm Tr ξ j x
    · simp only [ite_eq_left ((hIu j x _).2 hI), mul_add]
      rw [Finset.sum_add_distrib]
      unfold Dminus Dplus
      rw [hsum0 j x _ (hne_m j), hsum0 j x _ (hne_p j), add_zero]
    · exact Finset.sum_eq_zero fun u _ => ite_eq_right fun c => hI ((hIu j x u).1 c)
  have hnP : ∀ j y, ‖DP hm f Tr ξ j y‖ ≤
      if Ij hm Tr ξ j y then ‖Dminus f ξ j y‖ + ‖Dplus f ξ j y‖ else 0 := by
    intro j y
    unfold DP
    by_cases h : Ij hm Tr ξ j y
    · rw [ite_eq_left h, ite_eq_left h, norm_mul, RCLike.norm_conj, norm_chF, one_mul]
      exact norm_add_le _ _
    · rw [ite_eq_right h, ite_eq_right h, norm_zero]
  have hnM : ∀ j y, ‖DM hm f Tr ξ j y‖ ≤
      if Ij hm Tr ξ j y then ‖Dminus f ξ j y‖ + ‖Dplus f ξ j y‖ else 0 := by
    intro j y
    unfold DM
    by_cases h : Ij hm Tr ξ j y
    · rw [ite_eq_left h, ite_eq_left h, norm_mul, RCLike.norm_conj, norm_chF, one_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [ite_eq_right h, ite_eq_right h, norm_zero]
  have hmar : ∀ D : Fin d → (Fin d → ZMod m) → ℂ,
      (∀ j x y, (∀ k, k ≤ j → x k = y k) → D j x = D j y) →
      (∀ j x, ∑ u : ZMod m, D j (update x j u) = 0) →
      (∀ j y, ‖D j y‖ ≤
        if Ij hm Tr ξ j y then ‖Dminus f ξ j y‖ + ‖Dplus f ξ j y‖ else 0) →
      ∑ y ∈ pT.S, (Vm r D y) ^ q ≤ K * (4 * N) := by
    intro D h1 h2 h3
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
      Real.rpow_nonneg ENNReal.toReal_nonneg _).trans ((hmart D h1 h2).trans
      (mul_le_mul_of_nonneg_left ?_ hK))
    have := norma_kw hq hq2 hσ hm hT hS D h3
    rw [hN]
    linarith
  have hP := hmar (DP hm f Tr ξ) (fun j x y h => DP_congr f ξ hm Tr h) hmP hnP
  have hM := hmar (DM hm f Tr ξ) (fun j x y h => DM_congr f ξ hm Tr h) hmM hnM
  have hsum : ∑ y ∈ pT.S, (WT r hm W f Tr ξ y) ^ q ≤
      4 ^ q * (∑ y ∈ pT.S, (Aw W f Tr y) ^ q + ∑ y ∈ pT.S, (Bw hm W f Tr ξ y) ^ q +
        ∑ y ∈ pT.S, (Vm r (DP hm f Tr ξ) y) ^ q + ∑ y ∈ pT.S, (Vm r (DM hm f Tr ξ) y) ^ q) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    exact cztery (Aw_nonneg hW f Tr y) (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg hq.le
  refine hsum.trans ?_
  have e : 4 ^ q * (7 * Cm + 4 * C' + 8 * K) * σ ^ q * (pT.S.card : ℝ) =
      4 ^ q * (7 * Cm * N + C' * (4 * N) + K * (4 * N) + K * (4 * N)) := by
    rw [hN]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hA hB) hP) hM)
    (Real.rpow_nonneg (by norm_num) _)

end Drz

open Drz Function in
set_option maxHeartbeats 1000000 in
/-- **Lemma 4.1 (tree).** Hypotheses: `hmaj` is the existence of the majorant, `hkw` is its square
function inequality (`kwadratowe`). -/
theorem drzewo {r q : ℝ} (hr : 2 < r) (hq : r / (r - 1) < q) (hq2 : q ≤ 2)
    (hmaj : ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (m : ℕ) [NeZero m], ∃ W, Maj m r q Cm W)
    (hkw : ∀ Cm : ℝ, 0 ≤ Cm → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d m : ℕ) [NeZero m]
      (W : (ZMod m → ℂ) → ZMod m → ℝ), Maj m r q Cm W →
      ∀ δ : Fin d → (Fin d → ZMod m) → ℂ, (∀ j x y, (∀ k ≤ j, x k = y k) → δ j x = δ j y) →
      ∑ x, (∑ j, W (fun t => δ j (Function.update x j t)) (x j) ^ 2) ^ (q / 2) ≤
        C' * ∑ x, (∑ j, ‖δ j x‖ ^ 2) ^ (q / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d m J : ℕ) [NeZero m], 2 ≤ m → ∀ (L : Lin d m J (r / (r - 1)))
      (f : (Fin d → ZMod m) → ℂ) (Tr : Finset (Kafel d m)) (pT : Kafel d m)
      (ξ : Fin d → ZMod m), Drzewo Tr pT ξ →
      ∀ η δ σ : ℝ, 0 < η → η ≤ 1 → 0 ≤ δ → 0 ≤ σ →
      (∀ p ∈ Tr, ((p.S ∩ L.E).card : ℝ) ≤ η * p.S.card) →
      (∀ p ∈ Tr, DensLE L p δ) → SizeLE q Tr f σ →
      ‖form L Tr f‖ ≤ C * η ^ (1 / r) * δ * σ * pT.S.card := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 < r := by linarith
  have hrs : r.HolderConjugate (r / (r - 1)) := Real.HolderConjugate.conjExponent hr1
  have hs1 : 1 < r / (r - 1) := hrs.symm.lt
  have hq1 : 1 < q := hs1.trans hq
  have hq0 : 0 < q := by linarith
  obtain ⟨Cm, hCm, hM⟩ := hmaj
  obtain ⟨C', hC', hK2⟩ := hkw Cm hCm
  obtain ⟨K, hK, hmart⟩ := mart_war hr hq1
  set Cw : ℝ := 4 ^ q * (7 * Cm + 4 * C' + 8 * K) with hCw
  set Kp : ℝ := 70 * Cm + 40 with hKp
  have hCw0 : 0 ≤ Cw := by positivity
  have hKp0 : 0 ≤ Kp := by positivity
  refine ⟨3 * Kp * (Cw ^ (1 / q) + 1), by positivity, ?_⟩
  set s : ℝ := r / (r - 1) with hs
  intro d m J _ hm L f Tr pT ξ hT η δ σ hη _ hδ hσ hE hdens hS
  obtain ⟨W, hW⟩ := hM m
  classical
  have hs0 : 0 < s := by linarith
  set V : (Fin d → ZMod m) → ℝ := fun y => WT r hm W f Tr ξ y with hVdef
  have hV0 : ∀ y, 0 ≤ V y := fun y => WT_nonneg hW hm f Tr ξ y
  set Sx : (Fin d → ZMod m) → ℂ := fun x => ∑ l : Fin J,
    L.w x l * (CP Tr f (L.N x l.succ) x - CP Tr f (L.N x l.castSucc) x) with hSx
  have hform : form L Tr f = ∑ x ∈ L.E, Sx x := rfl
  have h1 : ∀ x, ‖Sx x‖ ≤ ∑ p ∈ Tr, if x ∈ Rcell Tr p then ‖Sx x‖ else 0 := by
    intro x
    have hnn : ∀ p ∈ Tr, (0 : ℝ) ≤ if x ∈ Rcell Tr p then ‖Sx x‖ else 0 := fun p _ => by
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    by_cases h : ∃ p ∈ Tr, x ∈ p.S
    · obtain ⟨p, hp, hx⟩ := exists_dol hT h
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hp)
      rw [ite_eq_left hx]
    · have h0 : ∀ N, CP Tr f N x = 0 := by
        intro N
        unfold CP
        rw [Finset.filter_false_of_mem, Finset.sum_empty]
        exact fun p hp c => h ⟨p, hp, c.1⟩
      have : Sx x = 0 := by
        simp only [hSx]
        exact Finset.sum_eq_zero fun l _ => by rw [h0, h0, sub_self, mul_zero]
      rw [this, norm_zero] at hnn ⊢
      exact Finset.sum_nonneg hnn
  have h2 : ∀ p ∈ Tr, ∑ x ∈ L.E with x ∈ Rcell Tr p, ‖Sx x‖ ≤
      3 * Kp * η ^ (1 / r) * δ * ∑ y ∈ Rcell Tr p, (V y + σ) := by
    intro p hp
    by_cases hR : (Rcell Tr p).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      simp only [hR, Finset.notMem_empty, Finset.filter_false, Finset.sum_empty, mul_zero,
        le_refl]
    obtain ⟨y0, hy0, hmin⟩ := Finset.exists_min_image (Rcell Tr p) V hR
    set Z : ℝ := Kp * (V y0 + σ) with hZ
    have hZ0 : 0 ≤ Z := mul_nonneg hKp0 (add_nonneg (hV0 _) hσ)
    have hx : ∀ x ∈ Rcell Tr p, ‖Sx x‖ ≤ (gest L p x) ^ (1 / s) * Z := by
      intro x hxR
      set z : Fin (J + 1) → ℂ := fun l => CP Tr f (L.N x l) x with hz
      set G := Finset.univ.filter fun l : Fin J =>
        L.N x l.succ ∈ p.om ∨ L.N x l.castSucc ∈ p.om with hG
      have hS1 : Sx x = ∑ l ∈ G, L.w x l * (z l.succ - z l.castSucc) := by
        symm
        refine Finset.sum_filter_of_ne fun l _ h => ?_
        by_contra c
        push Not at c
        exact h (by
          simp only [hz]
          rw [CP_eq_zero_of_not_om f hxR c.1, CP_eq_zero_of_not_om f hxR c.2, sub_self,
            mul_zero])
      have hvar : (∑ l : Fin J, ‖z l.succ - z l.castSucc‖ ^ r) ^ (1 / r) ≤ Z := by
        have hp1 := punkt f (s := s) hr hq1.le hCm hW hm L hT hσ hS hp hxR hy0
        set u : ℕ → Fin (J + 1) := fun n => ⟨min n J, by omega⟩ with hu
        have humono : Monotone u := fun a b hab => Fin.mk_le_mk.2 (min_le_min hab le_rfl)
        have h3 := (TorusVariation.sum_le_rVar hr0 z humono J).trans hp1
        have e : ∑ i ∈ Finset.range J, ‖z (u (i + 1)) - z (u i)‖ₑ ^ r =
            ENNReal.ofReal (∑ l : Fin J, ‖z l.succ - z l.castSucc‖ ^ r) := by
          rw [← Fin.sum_univ_eq_sum_range fun i => ‖z (u (i + 1)) - z (u i)‖ₑ ^ r,
            ENNReal.ofReal_sum_of_nonneg fun l _ => Real.rpow_nonneg (norm_nonneg _) _]
          refine Finset.sum_congr rfl fun l _ => ?_
          have a1 : u ((l : ℕ) + 1) = l.succ := by
            ext
            simp only [hu, Fin.val_succ]
            omega
          have a2 : u (l : ℕ) = l.castSucc := by
            ext
            simp only [hu, Fin.val_castSucc]
            omega
          rw [a1, a2, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
        have h4 : 0 ≤ ∑ l : Fin J, ‖z l.succ - z l.castSucc‖ ^ r :=
          Finset.sum_nonneg fun l _ => Real.rpow_nonneg (norm_nonneg _) _
        rw [e, ENNReal.ofReal_rpow_of_nonneg h4 (by positivity)] at h3
        have e2 : (70 * Cm + 40) * (WT r hm W f Tr ξ y0 + σ) = Z := rfl
        rw [e2] at h3
        exact (ENNReal.ofReal_le_ofReal_iff hZ0).1 h3
      have h5 : ‖Sx x‖ ≤ ∑ l ∈ G, ‖L.w x l‖ * ‖z l.succ - z l.castSucc‖ := by
        rw [hS1]
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ => norm_mul _ _)
      have h6 := Real.inner_le_Lp_mul_Lq_of_nonneg G (f := fun l => ‖L.w x l‖)
        (g := fun l => ‖z l.succ - z l.castSucc‖) hrs.symm (fun _ _ => norm_nonneg _)
        (fun _ _ => norm_nonneg _)
      refine h5.trans (h6.trans ?_)
      have e : ∑ l ∈ G, ‖L.w x l‖ ^ s = gest L p x := rfl
      rw [e]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hvar) (Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _)
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
    have hg0 : ∀ x, 0 ≤ gest L p x := fun x =>
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    have hg : ∑ x ∈ L.E with x ∈ Rcell Tr p, (gest L p x) ^ (1 / s) ≤
        η ^ (1 / r) * δ * p.S.card := by
      have hsub : (L.E.filter fun x => x ∈ Rcell Tr p) ⊆ p.S ∩ L.E := by
        intro x hx'
        rw [Finset.mem_filter, mem_Rcell] at hx'
        exact Finset.mem_inter.2 ⟨hx'.2.1, hx'.1⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
        Real.rpow_nonneg (hg0 x) _).trans ?_
      have hn : (0 : ℝ) < p.S.card := by exact_mod_cast Finset.card_pos.2 p.S_nonempty
      have h7 := Real.inner_le_Lp_mul_Lq_of_nonneg (p.S ∩ L.E) (f := fun _ => (1 : ℝ))
        (g := fun x => (gest L p x) ^ (1 / s)) hrs (fun _ _ => zero_le_one)
        (fun x _ => Real.rpow_nonneg (hg0 x) _)
      have e1 : ∀ x, ((gest L p x) ^ (1 / s)) ^ s = gest L p x := fun x => by
        rw [one_div, Real.rpow_inv_rpow (hg0 x) hs0.ne']
      simp only [one_mul, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, e1] at h7
      refine h7.trans ?_
      have h8 := hE p hp
      have h9 : ∑ x ∈ p.S ∩ L.E, gest L p x ≤ δ ^ s * p.S.card := hdens p hp p le_rfl
      have h10 : (((p.S ∩ L.E).card : ℝ)) ^ (1 / r) ≤ (η * p.S.card) ^ (1 / r) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h8 (by positivity)
      have h11 : (∑ x ∈ p.S ∩ L.E, gest L p x) ^ (1 / s) ≤ (δ ^ s * p.S.card) ^ (1 / s) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => hg0 x) h9 (by positivity)
      refine (mul_le_mul h10 h11 (Real.rpow_nonneg (Finset.sum_nonneg fun x _ => hg0 x) _)
        (Real.rpow_nonneg (mul_nonneg hη.le hn.le) _)).trans_eq ?_
      rw [Real.mul_rpow hη.le hn.le, Real.mul_rpow (Real.rpow_nonneg hδ _) hn.le]
      have e2 : (δ ^ s) ^ (1 / s) = δ := by
        rw [one_div, Real.rpow_rpow_inv hδ hs0.ne']
      have e3 : (p.S.card : ℝ) ^ (1 / r) * (p.S.card : ℝ) ^ (1 / s) = p.S.card := by
        rw [← Real.rpow_add hn, one_div, one_div, hrs.inv_add_inv_eq_one, Real.rpow_one]
      rw [e2]
      calc η ^ (1 / r) * (p.S.card : ℝ) ^ (1 / r) * (δ * (p.S.card : ℝ) ^ (1 / s))
          = η ^ (1 / r) * δ * ((p.S.card : ℝ) ^ (1 / r) * (p.S.card : ℝ) ^ (1 / s)) := by ring
        _ = η ^ (1 / r) * δ * p.S.card := by rw [e3]
    have hηδ : 0 ≤ η ^ (1 / r) * δ := mul_nonneg (Real.rpow_nonneg hη.le _) hδ
    have hcard : (p.S.card : ℝ) ≤ 3 * (Rcell Tr p).card := by
      exact_mod_cast card_S_le hT hp hR
    calc ∑ x ∈ L.E with x ∈ Rcell Tr p, ‖Sx x‖
        ≤ ∑ x ∈ L.E with x ∈ Rcell Tr p, (gest L p x) ^ (1 / s) * Z :=
          Finset.sum_le_sum fun x hx' => hx x (Finset.mem_filter.1 hx').2
      _ = (∑ x ∈ L.E with x ∈ Rcell Tr p, (gest L p x) ^ (1 / s)) * Z := by rw [Finset.sum_mul]
      _ ≤ (η ^ (1 / r) * δ * (3 * (Rcell Tr p).card)) * Z :=
          mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left hcard hηδ)) hZ0
      _ = 3 * η ^ (1 / r) * δ * ∑ _y ∈ Rcell Tr p, Z := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 3 * η ^ (1 / r) * δ * ∑ y ∈ Rcell Tr p, Kp * (V y + σ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_)
            (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hη.le _)) hδ)
          exact mul_le_mul_of_nonneg_left (add_le_add (hmin y hy) le_rfl) hKp0
      _ = 3 * Kp * η ^ (1 / r) * δ * ∑ y ∈ Rcell Tr p, (V y + σ) := by
          rw [← Finset.mul_sum]
          ring
  have h3 : ∑ p ∈ Tr, ∑ y ∈ Rcell Tr p, (V y + σ) ≤ ∑ y ∈ pT.S, (V y + σ) := by
    have hpd : (↑Tr : Set (Kafel d m)).PairwiseDisjoint fun p => Rcell Tr p := by
      intro p hp p' hp' hne
      exact Finset.disjoint_left.2 fun y hy hy' => hne (Rcell_inj hp hp' hy hy')
    rw [← Finset.sum_biUnion hpd]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ =>
      add_nonneg (hV0 y) hσ
    obtain ⟨p, hp, hy⟩ := Finset.mem_biUnion.1 hy
    exact (hT.2.1 p hp).1 (mem_Rcell.1 hy).1
  have h4 : ∑ y ∈ pT.S, V y ≤ Cw ^ (1 / q) * σ * pT.S.card := by
    have hn : (0 : ℝ) < pT.S.card := by exact_mod_cast Finset.card_pos.2 pT.S_nonempty
    have hqq : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq1
    have h5 := Real.inner_le_Lp_mul_Lq_of_nonneg pT.S (f := V) (g := fun _ => (1 : ℝ)) hqq
      (fun y _ => hV0 y) (fun _ _ => zero_le_one)
    simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at h5
    have h6 : ∑ y ∈ pT.S, V y ^ q ≤ Cw * σ ^ q * pT.S.card :=
      norma_WT hq0 hq2 hCm hW hσ hm hT hS hC' (fun δ' h => hK2 d m W hW δ' h) hK
        (fun D h1 h2 => hmart d m D h1 h2)
    have h7 := Real.rpow_le_rpow (Finset.sum_nonneg fun y _ => Real.rpow_nonneg (hV0 y) _) h6
      (show 0 ≤ 1 / q by positivity)
    have hσq : 0 ≤ σ ^ q := Real.rpow_nonneg hσ _
    have e1 : (Cw * σ ^ q * pT.S.card) ^ (1 / q) =
        Cw ^ (1 / q) * σ * (pT.S.card : ℝ) ^ (1 / q) := by
      rw [Real.mul_rpow (mul_nonneg hCw0 hσq) hn.le, Real.mul_rpow hCw0 hσq]
      have : (σ ^ q) ^ (1 / q) = σ := by rw [one_div, Real.rpow_rpow_inv hσ hq0.ne']
      rw [this]
    have e2 : (pT.S.card : ℝ) ^ (1 / q) * (pT.S.card : ℝ) ^ (1 / (q / (q - 1))) = pT.S.card := by
      rw [← Real.rpow_add hn, one_div, one_div, hqq.inv_add_inv_eq_one, Real.rpow_one]
    refine h5.trans ((mul_le_mul_of_nonneg_right (h7.trans_eq e1)
      (Real.rpow_nonneg hn.le _)).trans_eq ?_)
    rw [mul_assoc, e2]
  have hηδ : 0 ≤ 3 * Kp * η ^ (1 / r) * δ :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hη.le _)) hδ
  calc ‖form L Tr f‖ ≤ ∑ x ∈ L.E, ‖Sx x‖ := by rw [hform]; exact norm_sum_le _ _
    _ ≤ ∑ x ∈ L.E, ∑ p ∈ Tr, if x ∈ Rcell Tr p then ‖Sx x‖ else 0 :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = ∑ p ∈ Tr, ∑ x ∈ L.E with x ∈ Rcell Tr p, ‖Sx x‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ p ∈ Tr, 3 * Kp * η ^ (1 / r) * δ * ∑ y ∈ Rcell Tr p, (V y + σ) :=
        Finset.sum_le_sum h2
    _ = 3 * Kp * η ^ (1 / r) * δ * ∑ p ∈ Tr, ∑ y ∈ Rcell Tr p, (V y + σ) := by
        rw [Finset.mul_sum]
    _ ≤ 3 * Kp * η ^ (1 / r) * δ * ((Cw ^ (1 / q) + 1) * σ * pT.S.card) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) hηδ
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have e : (Cw ^ (1 / q) + 1) * σ * (pT.S.card : ℝ) =
            Cw ^ (1 / q) * σ * pT.S.card + pT.S.card * σ := by ring
        rw [e]
        exact add_le_add h4 le_rfl
    _ = 3 * Kp * (Cw ^ (1 / q) + 1) * η ^ (1 / r) * δ * σ * pT.S.card := by ring

end CompactVariation

#print axioms CompactVariation.Drz.mart_war
#print axioms CompactVariation.Drz.norma_WT
#print axioms CompactVariation.drzewo
