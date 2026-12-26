import VariationCompactGroups.TorusMaximal.Enumeration

/-!
# Theorem 1.1 of `maximal-inequality`

`TorusMaximal.theorem_1_1 : CarlesonHunt → Theorem_1_1`. CONDITIONAL FORMALIZATION: the only
assumption is the classical scalar Carleson–Hunt theorem on the circle
(`TorusMaximal.CarlesonHunt`). The enumeration is `TorusMaximal.enum0`, defined without reference to
`p` or to this assumption (`TorusMaximal.theorem_1_1_enum0`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusMaximal

open TorusBasis

/-! ## The supremum as a `SeqNorm` -/

/-- The supremum of moduli has the properties needed in the passage to the limit. -/
def supNorm : SeqNorm where
  toSeqFun := supFun
  add_le _ _ z w := iSup_le fun i => (eNorm_add_le _ _).trans
    (add_le_add (le_iSup (fun i => ‖z i‖ₑ) i) (le_iSup (fun i => ‖w i‖ₑ) i))
  fin_le _ := ⟨1, ENNReal.one_ne_top, fun _ B h => by rw [one_mul]; exact iSup_le h⟩
  nat_le z := iSup_le fun i => le_iSup_of_le (i + 1)
    (le_iSup (fun j : Fin (i + 1) => ‖z j‖ₑ) (Fin.last i))

theorem continuous_circleSum (f : UnitAddCircle → ℂ) (n : ℕ) : Continuous (circleSum f n) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (AddCircle.fourier k).continuous

/-- From an estimate in `eLpNorm` on the circle to the form `CircBound`. -/
theorem circBound_of_eLpNorm (F : SeqFun) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) {C : ℝ}
    (h : ∀ f : UnitAddCircle → ℂ, MemLp f p AddCircle.haarAddCircle →
      eLpNorm (fun x => F.Q ℕ fun n => circleSum f n x) p AddCircle.haarAddCircle ≤
        ENNReal.ofReal C * eLpNorm f p AddCircle.haarAddCircle) :
    F.CircBound p.toReal (ENNReal.ofReal C ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp.ne
  intro f
  have hfL : MemLp f p AddCircle.haarAddCircle :=
    MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall fun x => f.norm_coe_le_norm x)
  have hm : Measurable fun x => F.Q ℕ fun n => circleSum f n x :=
    F.meas _ _ _ fun n => (continuous_circleSum f n).measurable
  have h1 := h f hfL
  rw [eLpNorm_eq_nrm hp0 hp.ne hm.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne f.continuous.aestronglyMeasurable] at h1
  have h2 := ENNReal.rpow_le_rpow h1 hP0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le, nrm_rpow hP0, nrm_rpow hP0] at h2
  simpa only [eNorm_eq_self] using h2

/-- `CircBound.lex` in terms of norms. -/
theorem SeqFun.CircBound.lex_nrm {F : SeqFun} {P : ℝ} {K : ℝ≥0∞} (hF : F.CircBound P K)
    (hP : 0 < P) {n : ℕ} (T : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    nrm P (haarN n) (fun θ => F.Q (Lex (Fin n → ℤ)) fun w => lexSum T a w θ) ≤
      K ^ (1 / P) * nrm P (haarN n) fun θ => ‖∑ y ∈ T, a y * charN y θ‖ₑ := by
  rw [nrm, nrm, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow (hF.lex hP.le T a) (by positivity)

/-! ## Sums inside blocks -/

/-- **Sums inside all blocks at once** (Section 7):
`‖sup_{k,w} |T_{y ≤_lex w} f_k|‖_p ≤ C_p ‖f‖_p`. -/
theorem inner_max (hCH : CarlesonHunt) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ), 1 ≤ d →
      nrm p.toReal (haarN d)
        (fun t => ⨆ (k : Fin d) (w : Lex (Fin d → ℤ)), ‖lexSum (Blk T k) a w t‖ₑ) ≤
        C * nrm p.toReal (haarN d) fun t => ‖∑ y ∈ T, a y * charN y t‖ₑ := by
  classical
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨C₁, hC₁⟩ := hCH p hp1 hp
  have hF : supFun.CircBound p.toReal (ENNReal.ofReal C₁ ^ p.toReal) :=
    circBound_of_eLpNorm supFun hp1 hp hC₁
  obtain ⟨C₂, hC₂, hbl⟩ := blocks_signed hp1 hp
  refine ⟨(ENNReal.ofReal C₁ ^ p.toReal) ^ (1 / p.toReal) * C₂, ?_, fun {d} T a hd => ?_⟩
  · rw [← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
    finiteness
  -- coefficients of the polynomial `∑_j ε_j f_j`
  let aε : (Fin d → Bool) → (Fin d → ℤ) → ℂ := fun ε y =>
    ∑ j : Fin d, if y ∈ Blk T j then (sg (ε j) : ℂ) * a y else 0
  have hBlkT : ∀ k, Blk T k ⊆ T := fun k => Finset.filter_subset _ _
  have hlex : ∀ ε (w : Lex (Fin d → ℤ)) t,
      ∑ j : Fin d, (sg (ε j) : ℂ) * lexSum (Blk T j) a w t = lexSum T (aε ε) w t := by
    intro ε w t
    simp only [lexSum, aε, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (Blk T j).filter (fun y => toLex y ≤ w) =
        (T.filter fun y => toLex y ≤ w).filter fun y => y ∈ Blk T j := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · exact fun h => ⟨⟨hBlkT j h.1, h.2⟩, h.1⟩
      · exact fun h => ⟨h.2, h.1.2⟩
    rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · ring
    · rw [zero_mul]
  have hpoly : ∀ ε t, ∑ y ∈ T, aε ε y * charN y t =
      ∑ j : Fin d, (sg (ε j) : ℂ) * mdiff (fun k (_ : Unit) =>
        AA k (∑ y ∈ T, a y • charN y : C(Fin d → UnitAddCircle, ℂ)) t) j () := by
    intro ε t
    simp only [mdiff_AA T a (Fin.is_lt _), aε, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : Blk T j = T.filter fun y => y ∈ Blk T j := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hBlkT j h, h⟩, fun h => h.2⟩
    conv_rhs => rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · ring
    · rw [zero_mul]
  have hWm : Measurable fun t =>
      ⨆ (k : Fin d) (w : Lex (Fin d → ℤ)), ‖lexSum (Blk T k) a w t‖ₑ :=
    .iSup fun k => .iSup fun w => (continuous_lexSum _ a w).measurable.eNorm
  refine nrm_le_of_avg_signs hP1 hWm
    (G := fun ε t => supFun.Q (Lex (Fin d → ℤ)) fun w => lexSum T (aε ε) w t)
    (fun ε => supFun.meas _ _ _ fun w => (continuous_lexSum T _ w).measurable) (fun t => ?_)
    fun ε => ?_
  · simp only [ENNReal.mul_iSup]
    refine iSup_le fun k => iSup_le fun w => ?_
    refine (norm_le_avg_signs (fun j : Fin d => lexSum (Blk T j) a w t) k).trans
      (Finset.sum_le_sum fun ε _ => ?_)
    rw [hlex]
    exact le_iSup (fun w => ‖lexSum T (aε ε) w t‖ₑ) w
  · refine (hF.lex_nrm hP0 T (aε ε)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    let s : ℕ → ℝ := fun k => if h : k < d then sg (ε ⟨k, h⟩) else 0
    have hs : ∀ k, |s k| ≤ 1 := fun k => by
      simp only [s]
      split_ifs
      · rw [abs_sg]
      · rw [abs_zero]
        exact zero_le_one
    have h2 := hbl hd (∑ y ∈ T, a y • charN y) ⟨T, a, rfl⟩ s hs
    simp only [hpoly]
    simp only [← Fin.sum_univ_eq_sum_range fun k => (s k : ℂ) * mdiff (fun k (_ : Unit) =>
      AA k (∑ y ∈ T, a y • charN y : C(Fin d → UnitAddCircle, ℂ)) _) k ()] at h2
    simpa only [s, Fin.is_lt, dite_true, Fin.eta, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using h2

/-! ## The maximal estimate -/

/-- The maximal inequality for polynomials with spectrum in `F_d`, uniformly in `d`. -/
theorem max_lift (hCH : CarlesonHunt) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ), 1 ≤ d →
      (∀ y ∈ T, emb d y ∈ Gset d) →
      nrm p.toReal haarInf (fun θ => ⨆ N : ℕ, ‖S enum0 N (lift T a) θ‖ₑ) ≤
        C * nrm p.toReal haarInf fun θ => ‖lift T a θ‖ₑ := by
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := endpoints_max hp1 hp
  obtain ⟨C₂, hC₂, h2⟩ := inner_max hCH hp1 hp
  refine ⟨C₁ + C₂, by finiteness, fun {d} T a hd hT => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : C(Fin d → UnitAddCircle, ℂ), f = ∑ y ∈ T, a y • charN y := ⟨_, rfl⟩
  have hfa : ∀ t, f t = ∑ y ∈ T, a y * charN y t := fun t => by
    rw [hf]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  let W₁ : (Fin d → UnitAddCircle) → ℝ≥0∞ := fun t => ⨆ k : Fin d, ‖AA k f t‖ₑ
  let W₂ : (Fin d → UnitAddCircle) → ℝ≥0∞ := fun t =>
    ⨆ (k : Fin d) (w : Lex (Fin d → ℤ)), ‖lexSum (Blk T k) a w t‖ₑ
  have hm₁ : Measurable W₁ := .iSup fun k => (AA k f).continuous.measurable.eNorm
  have hm₂ : Measurable W₂ :=
    .iSup fun k => .iSup fun w => (continuous_lexSum _ a w).measurable.eNorm
  have hlift : ∀ θ, lift T a θ = f (projT d θ) := fun θ => (hfa _).symm
  -- `f = T_{F_d} f`
  have hfull : ∀ t, f t = AA (d - 1) f t := by
    intro t
    rw [hf, AA_apply T a (by omega), Nat.sub_add_cancel hd, ← hf, hfa]
    exact Finset.sum_congr rfl fun y hy => by rw [ite_eq_left (hT y hy)]
  have hpt : ∀ θ, ⨆ N : ℕ, ‖S enum0 N (lift T a) θ‖ₑ ≤ W₁ (projT d θ) + W₂ (projT d θ) := by
    intro θ
    refine iSup_le fun N => ?_
    cases N with
    | zero => simp [S]
    | succ l =>
      rcases S_enum0_succ T a hT l θ with h | ⟨k, hk, w, h⟩
      · rw [h, hlift, hfull]
        exact (le_iSup (fun k : Fin d => ‖AA k f (projT d θ)‖ₑ) ⟨d - 1, by omega⟩).trans
          le_self_add
      · rw [h, ← hf]
        refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
        · split_ifs
          · simp
          · exact le_iSup (fun k : Fin d => ‖AA k f (projT d θ)‖ₑ) ⟨k - 1, by omega⟩
        · exact le_iSup_of_le (⟨k, hk⟩ : Fin d)
            (le_iSup (fun w => ‖lexSum (Blk T k) a w (projT d θ)‖ₑ) w)
  have e : nrm p.toReal haarInf (fun θ => ‖lift T a θ‖ₑ) =
      nrm p.toReal (haarN d) fun t => ‖f t‖ₑ := by
    simp only [hlift]
    exact nrm_comp_projT p.toReal (G := fun t => ‖f t‖ₑ) f.continuous.measurable.eNorm
  have h2' := h2 T a hd
  simp only [← hfa] at h2'
  calc _ ≤ nrm p.toReal haarInf (fun θ => W₁ (projT d θ) + W₂ (projT d θ)) :=
        nrm_mono hP0.le (.of_forall hpt)
    _ = nrm p.toReal (haarN d) (fun t => W₁ t + W₂ t) :=
        nrm_comp_projT p.toReal (G := fun t => W₁ t + W₂ t) (hm₁.add hm₂)
    _ ≤ _ := nrm_add_le hP1 hm₁.aemeasurable hm₂.aemeasurable
    _ ≤ _ := add_le_add (h1 hd f ⟨T, a, hf⟩) h2'
    _ = _ := by rw [e, add_mul]

/-- **The maximal inequality** for all `f ∈ L^p(𝕋^ℕ)`. -/
theorem maximal (hCH : CarlesonHunt) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : (ℕ → UnitAddCircle) → ℂ, MemLp f p haarInf →
      nrm p.toReal haarInf (fun θ => ⨆ N : ℕ, ‖S enum0 N f θ‖ₑ) ≤
        C * nrm p.toReal haarInf fun θ => ‖f θ‖ₑ := by
  obtain ⟨C, hC, h⟩ := max_lift hCH hp1 hp
  exact ⟨C, hC, fun f hf => supNorm.extend hp1 hp enum0 hC (fun T a hd hT => h T a hd hT) hf⟩

/-! ## Convergence -/

/-- The partial sums of a polynomial stabilize. -/
theorem S_lift_eventually {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    (e : ℕ ≃ (ℕ →₀ ℤ)) : ∀ᶠ N in atTop, ∀ θ, S e N (lift T a) θ = lift T a θ := by
  classical
  filter_upwards [eventually_gt_atTop (T.sup fun y => e.symm (emb d y))] with N hN θ
  rw [S_lift, Finset.filter_true_of_mem fun y hy => ?_]
  · rfl
  · rw [Finset.mem_map_equiv, Finset.mem_range]
    exact (Finset.le_sup (f := fun y => e.symm (emb d y)) hy).trans_lt hN

/-- The maximal inequality implies convergence almost everywhere and in `L^p` (for every
enumeration). -/
theorem tendsto_of_maximal {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) (e : ℕ ≃ (ℕ →₀ ℤ)) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (h : ∀ f : (ℕ → UnitAddCircle) → ℂ, MemLp f p haarInf →
      nrm p.toReal haarInf (fun θ => ⨆ N : ℕ, ‖S e N f θ‖ₑ) ≤
        C * nrm p.toReal haarInf fun θ => ‖f θ‖ₑ)
    {f : (ℕ → UnitAddCircle) → ℂ} (hf : MemLp f p haarInf) :
    (∀ᵐ θ ∂haarInf, Tendsto (fun N => S e N f θ) atTop (𝓝 (f θ))) ∧
      Tendsto (fun N => eLpNorm (fun θ => S e N f θ - f θ) p haarInf) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  have hfi : Integrable f haarInf := hf.integrable hp1.le
  -- common preparation: an approximation `g` and the error function `(C+1) δ`
  have key : ∀ δ : ℝ≥0∞, 0 < δ → ∃ W : (ℕ → UnitAddCircle) → ℝ≥0∞, AEMeasurable W haarInf ∧
      nrm p.toReal haarInf W ≤ (C + 1) * δ ∧
      ∀ᶠ N in atTop, ∀ θ, ‖S e N f θ - f θ‖ₑ ≤ W θ := by
    intro δ hδ
    obtain ⟨d, T, a, -, -, hfg⟩ := exists_approx hp1 hp hf hδ
    have hgL := memLp_lift T a p
    have hgi : Integrable (lift T a) haarInf := hgL.integrable hp1.le
    have huL : MemLp (fun θ => f θ - lift T a θ) p haarInf := hf.sub hgL
    have hum := huL.aestronglyMeasurable
    rw [eLpNorm_eq_nrm hp0 hp.ne hum] at hfg
    have hm : Measurable fun θ => ⨆ N : ℕ, ‖S e N (fun x => f x - lift T a x) θ‖ₑ :=
      .iSup fun N => (continuous_S e N _).measurable.eNorm
    refine ⟨fun θ => (⨆ N : ℕ, ‖S e N (fun x => f x - lift T a x) θ‖ₑ) + ‖f θ - lift T a θ‖ₑ,
      hm.aemeasurable.add hum.eNorm, ?_, ?_⟩
    · refine (nrm_add_le hP1 hm.aemeasurable hum.eNorm).trans ?_
      rw [add_mul, one_mul]
      exact add_le_add ((h _ huL).trans (mul_le_mul' le_rfl hfg.le)) hfg.le
    · filter_upwards [S_lift_eventually T a e] with N hN θ
      have e1 : S e N f θ - f θ =
          S e N (fun x => f x - lift T a x) θ - (f θ - lift T a θ) := by
        rw [S_sub hfi hgi, hN]
        ring
      rw [e1]
      exact eNorm_sub_le.trans (add_le_add
        (le_iSup (fun N => ‖S e N (fun x => f x - lift T a x) θ‖ₑ) N) le_rfl)
  constructor
  · -- almost everywhere
    let Ω : (ℕ → UnitAddCircle) → ℝ≥0∞ := fun θ => limsup (fun N => ‖S e N f θ - f θ‖ₑ) atTop
    have hΩm : AEMeasurable Ω haarInf := by
      refine AEMeasurable.limsup fun N => ?_
      exact ((continuous_S e N f).aestronglyMeasurable.sub hf.aestronglyMeasurable).eNorm
    have hΩ : nrm p.toReal haarInf Ω = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
      have hδ : (0 : ℝ≥0∞) < ε / (C + 1) :=
        ENNReal.div_pos (by exact_mod_cast hε.ne') (by finiteness)
      obtain ⟨W, -, hW, hN⟩ := key _ hδ
      rw [zero_add]
      calc nrm p.toReal haarInf Ω ≤ nrm p.toReal haarInf W :=
            nrm_mono hP0.le (.of_forall fun θ =>
              limsup_le_of_le (by isBoundedDefault) (hN.mono fun N h => h θ))
        _ ≤ _ := hW
        _ = ε := ENNReal.mul_div_cancel (by simp) (by finiteness)
    rw [nrm, ENNReal.rpow_eq_zero_iff_of_pos (by positivity),
      lintegral_eq_zero_iff' (hΩm.pow_const _)] at hΩ
    filter_upwards [hΩ] with θ hθ
    have h0 : Ω θ = 0 := (ENNReal.rpow_eq_zero_iff_of_pos hP0).mp hθ
    rw [tendsto_iff_edist_tendsto_0]
    have e0 : ∀ N, edist (S e N f θ) (f θ) = ‖S e N f θ - f θ‖ₑ := fun N => by
      rw [edist_dist, dist_eq_norm, ofReal_norm]
    simp only [e0]
    exact tendsto_of_le_liminf_of_limsup_le zero_le h0.le
  · -- in norm
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hδ : (0 : ℝ≥0∞) < ε / (C + 1) := ENNReal.div_pos hε.ne' (by finiteness)
    obtain ⟨W, -, hW, hN⟩ := key _ hδ
    filter_upwards [hN] with N hN
    have hNm : AEStronglyMeasurable (fun θ => S e N f θ - f θ) haarInf :=
      (continuous_S e N f).aestronglyMeasurable.sub hf.aestronglyMeasurable
    rw [eLpNorm_eq_nrm hp0 hp.ne hNm]
    refine (nrm_mono hP0.le (.of_forall hN)).trans (hW.trans ?_)
    exact ENNReal.mul_div_le

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1 for the concrete enumeration `enum0`**, CONDITIONAL on `CarlesonHunt`. -/
theorem theorem_1_1_enum0 (hCH : CarlesonHunt) : ∃ C : ℝ≥0∞ → ℝ, ∀ p : ℝ≥0∞, 1 < p → p < ∞ →
    ∀ f : (ℕ → UnitAddCircle) → ℂ, MemLp f p haarInf →
      eLpNorm (fun θ => ⨆ N : ℕ, ‖S enum0 N f θ‖ₑ) p haarInf ≤
          ENNReal.ofReal (C p) * eLpNorm f p haarInf ∧
        (∀ᵐ θ ∂haarInf, Tendsto (fun N => S enum0 N f θ) atTop (𝓝 (f θ))) ∧
        Tendsto (fun N => eLpNorm (fun θ => S enum0 N f θ - f θ) p haarInf) atTop (𝓝 0) := by
  have hC : ∀ p : ℝ≥0∞, ∃ C : ℝ, 1 < p → p < ∞ → ∀ f : (ℕ → UnitAddCircle) → ℂ,
      MemLp f p haarInf → nrm p.toReal haarInf (fun θ => ⨆ N : ℕ, ‖S enum0 N f θ‖ₑ) ≤
        ENNReal.ofReal C * nrm p.toReal haarInf fun θ => ‖f θ‖ₑ := by
    intro p
    by_cases h : 1 < p ∧ p < ∞
    · obtain ⟨C, hC, hm⟩ := maximal hCH h.1 h.2
      exact ⟨C.toReal, fun _ _ f hf => by rw [ENNReal.ofReal_toReal hC]; exact hm f hf⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose C hC using hC
  refine ⟨C, fun p hp1 hp f hf => ⟨?_, ?_⟩⟩
  · have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hm : Measurable fun θ => ⨆ N : ℕ, ‖S enum0 N f θ‖ₑ :=
      .iSup fun N => (continuous_S enum0 N f).measurable.eNorm
    rw [eLpNorm_eq_nrm hp0 hp.ne hm.aestronglyMeasurable,
      eLpNorm_eq_nrm hp0 hp.ne hf.aestronglyMeasurable]
    simpa only [eNorm_eq_self] using hC p hp1 hp f hf
  · exact tendsto_of_maximal hp1 hp enum0 ENNReal.ofReal_ne_top (hC p hp1 hp) hf

/-- **Theorem 1.1** (`thm:main`) of `maximal-inequality`, CONDITIONAL on one theorem from the
literature: the Carleson–Hunt inequality on the circle (`CarlesonHunt`). -/
theorem theorem_1_1 (hCH : CarlesonHunt) : Theorem_1_1 := by
  obtain ⟨C, hC⟩ := theorem_1_1_enum0 hCH
  exact ⟨enum0, C, hC⟩

end TorusMaximal

#print axioms TorusMaximal.theorem_1_1
