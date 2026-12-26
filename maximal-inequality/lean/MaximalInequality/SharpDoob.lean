import MaximalInequality.Martingales

/-!
# A Doob type inequality for oscillations

A step in the proof of the Carleson–Hunt theorem for all `1 < p < ∞`.

* `weak_sharp`: if `X_n` are the averages of `u ≥ 0` with respect to `ℱ_n`, `X_0 ≤ c` and
  `∫_B (u - X_n)_+ ≤ ∫_B Y` for `B ∈ ℱ_{n+1}`, then `λ μ{M > 2λ} ≤ ∫_{M > λ} (Y + c)`;
* `sharp_doob`: `‖M‖_P ≤ C_P ‖Y + c‖_P`, `M = max_{n ≤ J} X_n`.

All functions take values in `[0, ∞]`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace MaximalInequality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The data: averages `X n` of a function `u` with respect to increasing σ-algebras `ℱ n`. -/
structure Averages (μ : Measure Ω) (ℱ : ℕ → MeasurableSpace Ω) (u : Ω → ℝ≥0∞)
    (X : ℕ → Ω → ℝ≥0∞) : Prop where
  mono : Monotone ℱ
  le : ∀ n, ℱ n ≤ mΩ
  meas : ∀ n, @Measurable Ω ℝ≥0∞ (ℱ n) _ (X n)
  avg : ∀ n E, MeasurableSet[ℱ n] E → ∫⁻ ω in E, X n ω ∂μ = ∫⁻ ω in E, u ω ∂μ

variable {ℱ : ℕ → MeasurableSpace Ω} {u Y : Ω → ℝ≥0∞} {X : ℕ → Ω → ℝ≥0∞}

/-- The level `t` is first exceeded at time `n`. -/
def firstAbove (X : ℕ → Ω → ℝ≥0∞) (t : ℝ≥0∞) (n : ℕ) : Set Ω :=
  {ω | t < X n ω ∧ ∀ k < n, X k ω ≤ t}

theorem Averages.measurableSet_firstAbove (h : Averages μ ℱ u X) (t : ℝ≥0∞) (n : ℕ) :
    MeasurableSet[ℱ n] (firstAbove X t n) := by
  have e : firstAbove X t n = {ω | t < X n ω} ∩ ⋂ k ∈ Finset.range n, {ω | X k ω ≤ t} := by
    ext ω
    simp only [firstAbove, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
  rw [e]
  refine @MeasurableSet.inter _ (ℱ n) _ _ (h.meas n measurableSet_Ioi) ?_
  refine @Finset.measurableSet_biInter _ _ (ℱ n) _ _ fun k hk => ?_
  exact h.mono (Finset.mem_range.mp hk).le _ (h.meas k measurableSet_Iic)

theorem firstAbove_disjoint (t : ℝ≥0∞) {m n : ℕ} (h : m ≠ n) :
    Disjoint (firstAbove X t m) (firstAbove X t n) := by
  rw [Set.disjoint_left]
  rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne h with h5 | h5
  · exact absurd h1 (not_lt.mpr (h4 m h5))
  · exact absurd h3 (not_lt.mpr (h2 n h5))

theorem exists_firstAbove {t : ℝ≥0∞} {ω : Ω} {J : ℕ} (h : t < ⨆ n : Fin (J + 1), X n ω) :
    ∃ n ≤ J, ω ∈ firstAbove X t n := by
  classical
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp h
  have hex : ∃ n, t < X n ω := ⟨n, hn⟩
  refine ⟨Nat.find hex, (Nat.find_min' hex hn).trans (Nat.lt_succ_iff.mp n.isLt),
    Nat.find_spec hex, fun k hk => not_lt.mp (Nat.find_min hex hk)⟩

theorem lt_iSup_of_mem {t : ℝ≥0∞} {ω : Ω} {J n : ℕ} (hn : n ≤ J) (h : ω ∈ firstAbove X t n) :
    t < ⨆ n : Fin (J + 1), X n ω :=
  h.1.trans_le (le_iSup (fun n : Fin (J + 1) => X n ω) ⟨n, Nat.lt_succ_iff.mpr hn⟩)

/-- **Weak inequality**: `t μ{M > 2t} ≤ ∫_{M > t} (Y + c)`. -/
theorem Averages.weak_sharp [IsFiniteMeasure μ] (h : Averages μ ℱ u X)
    (hu : Measurable u) {c : ℝ≥0∞} (h0 : ∀ ω, X 0 ω ≤ c)
    (hosc : ∀ n B, MeasurableSet[ℱ (n + 1)] B →
      ∫⁻ ω in B, (u ω - X n ω) ∂μ ≤ ∫⁻ ω in B, Y ω ∂μ) (J : ℕ) {t : ℝ≥0∞} (ht : t ≠ ∞) :
    t * μ {ω | 2 * t < ⨆ n : Fin (J + 1), X n ω} ≤
      ∫⁻ ω in {ω | t < ⨆ n : Fin (J + 1), X n ω}, (Y ω + c) ∂μ := by
  have hXm : ∀ n, Measurable (X n) := fun n => (h.meas n).mono (h.le n) le_rfl
  have hMm : Measurable fun ω => ⨆ n : Fin (J + 1), X n ω := .iSup fun n => hXm n
  have h2t : t ≤ 2 * t := by rw [two_mul]; exact le_self_add
  rcases lt_or_ge t c with htc | htc
  · -- small `t`: the constant `c` suffices
    calc _ ≤ c * μ {ω | t < ⨆ n : Fin (J + 1), X n ω} :=
          mul_le_mul' htc.le (measure_mono fun ω hω => h2t.trans_lt hω)
      _ = ∫⁻ _ in {ω | t < ⨆ n : Fin (J + 1), X n ω}, c ∂μ := (setLIntegral_const _ _).symm
      _ ≤ _ := lintegral_mono fun ω => le_add_self
  -- `t ≥ c`: decomposition into `τ = n`, `σ = m`
  let E : ℕ → ℕ → Set Ω := fun n m => firstAbove X t n ∩ firstAbove X (2 * t) m
  have hτ : ∀ n, MeasurableSet (firstAbove X t n) := fun n => h.le n _ (h.measurableSet_firstAbove t n)
  have hσ : ∀ m, MeasurableSet (firstAbove X (2 * t) m) :=
    fun m => h.le m _ (h.measurableSet_firstAbove (2 * t) m)
  have hEm : ∀ n m, MeasurableSet (E n m) := fun n m => (hτ n).inter (hσ m)
  -- on `E (k+1) m`: `2t < X_m`, `X_k ≤ t`
  have hE : ∀ k m, t * μ (E (k + 1) m) ≤ ∫⁻ ω in E (k + 1) m, (u ω - X k ω) ∂μ := by
    intro k m
    rcases Set.eq_empty_or_nonempty (E (k + 1) m) with he | ⟨ω₀, h1, h2⟩
    · simp [he]
    have hnm : k + 1 ≤ m := by
      by_contra hlt
      exact absurd (h2t.trans_lt h2.1) (not_lt.mpr (h1.2 m (not_le.mp hlt)))
    have hEF : MeasurableSet[ℱ m] (E (k + 1) m) := @MeasurableSet.inter _ (ℱ m) _ _
      (h.mono hnm _ (h.measurableSet_firstAbove t (k + 1))) (h.measurableSet_firstAbove (2 * t) m)
    have a1 : 2 * t * μ (E (k + 1) m) ≤ ∫⁻ ω in E (k + 1) m, u ω ∂μ := by
      rw [← h.avg m _ hEF, ← setLIntegral_const]
      exact setLIntegral_mono (hXm m) fun ω hω => hω.2.1.le
    have a2 : ∫⁻ ω in E (k + 1) m, u ω ∂μ ≤
        ∫⁻ ω in E (k + 1) m, (u ω - X k ω) ∂μ + t * μ (E (k + 1) m) := by
      rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
      refine setLIntegral_mono ((hu.sub (hXm k)).add measurable_const) fun ω hω => ?_
      exact le_tsub_add.trans (add_le_add le_rfl (hω.1.2 k (Nat.lt_succ_self k)))
    have hfin : t * μ (E (k + 1) m) ≠ ∞ := ENNReal.mul_ne_top ht (measure_ne_top _ _)
    have a3 := a1.trans a2
    rw [mul_assoc, two_mul] at a3
    exact (ENNReal.add_le_add_iff_right hfin).mp a3
  -- sum over `m`, then the hypothesis for `B = {τ = n} ∈ ℱ_n`
  have hEn : ∀ n, ∑ m ∈ Finset.range (J + 1), t * μ (E n m) ≤ ∫⁻ ω in firstAbove X t n, Y ω ∂μ := by
    intro n
    cases n with
    | zero =>
      have he : firstAbove X t 0 = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        exact absurd hω.1 (not_lt.mpr ((h0 ω).trans htc))
      simp [E, he]
    | succ k =>
      have hd : Set.PairwiseDisjoint (↑(Finset.range (J + 1))) (E (k + 1)) :=
        fun a _ b _ hab => (firstAbove_disjoint (2 * t) hab).mono Set.inter_subset_right
          Set.inter_subset_right
      calc _ ≤ ∑ m ∈ Finset.range (J + 1), ∫⁻ ω in E (k + 1) m, (u ω - X k ω) ∂μ :=
            Finset.sum_le_sum fun m _ => hE k m
        _ = ∫⁻ ω in ⋃ m ∈ Finset.range (J + 1), E (k + 1) m, (u ω - X k ω) ∂μ :=
            (lintegral_biUnion_finset hd (fun m _ => hEm _ m) _).symm
        _ ≤ ∫⁻ ω in firstAbove X t (k + 1), (u ω - X k ω) ∂μ :=
            lintegral_mono_set (Set.iUnion₂_subset fun m _ => Set.inter_subset_left)
        _ ≤ _ := hosc k _ (h.measurableSet_firstAbove t (k + 1))
  have hcov : {ω | 2 * t < ⨆ n : Fin (J + 1), X n ω} ⊆
      ⋃ n ∈ Finset.range (J + 1), ⋃ m ∈ Finset.range (J + 1), E n m := by
    intro ω hω
    obtain ⟨m, hm, h1⟩ := exists_firstAbove hω
    obtain ⟨n, hn, h2⟩ := exists_firstAbove (h2t.trans_lt hω)
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨n, Nat.lt_succ_iff.mpr hn, m, Nat.lt_succ_iff.mpr hm, h2, h1⟩
  calc _ ≤ t * ∑ n ∈ Finset.range (J + 1), ∑ m ∈ Finset.range (J + 1), μ (E n m) := by
        refine mul_le_mul' le_rfl ((measure_mono hcov).trans ?_)
        exact (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun n _ => measure_biUnion_finset_le _ _)
    _ = ∑ n ∈ Finset.range (J + 1), ∑ m ∈ Finset.range (J + 1), t * μ (E n m) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ n ∈ Finset.range (J + 1), ∫⁻ ω in firstAbove X t n, Y ω ∂μ :=
        Finset.sum_le_sum fun n _ => hEn n
    _ = ∫⁻ ω in ⋃ n ∈ Finset.range (J + 1), firstAbove X t n, Y ω ∂μ :=
        (lintegral_biUnion_finset (fun a _ b _ hab => firstAbove_disjoint t hab)
          (fun n _ => hτ n) _).symm
    _ ≤ ∫⁻ ω in {ω | t < ⨆ n : Fin (J + 1), X n ω}, Y ω ∂μ := by
        refine lintegral_mono_set (Set.iUnion₂_subset fun n hn ω hω => ?_)
        exact lt_iSup_of_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hω
    _ ≤ _ := lintegral_mono fun ω => le_self_add

/-- **Strong inequality**: `‖max_{n ≤ J} X_n‖_P ≤ 2^P P' ‖Y + c‖_P` for `P > 1`. -/
theorem Averages.sharp_doob [IsFiniteMeasure μ] (h : Averages μ ℱ u X) (hY : Measurable Y)
    (hu : Measurable u) {c : ℝ≥0∞} (h0 : ∀ ω, X 0 ω ≤ c)
    (hosc : ∀ n B, MeasurableSet[ℱ (n + 1)] B →
      ∫⁻ ω in B, (u ω - X n ω) ∂μ ≤ ∫⁻ ω in B, Y ω ∂μ)
    (hbd : ∀ n, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ ω, X n ω ≤ K) {P : ℝ} (hP1 : 1 < P) (J : ℕ) :
    nrm P μ (fun ω => ⨆ n : Fin (J + 1), X n ω) ≤
      ENNReal.ofReal (2 ^ P * (P / (P - 1))) * nrm P μ fun ω => Y ω + c := by
  have hP0 : 0 < P := zero_lt_one.trans hP1
  have hPm : 0 < P - 1 := by linarith
  have hc : P.HolderConjugate (P / (P - 1)) := Real.HolderConjugate.conjExponent hP1
  have hXm : ∀ n, Measurable (X n) := fun n => (h.meas n).mono (h.le n) le_rfl
  obtain ⟨M, hMd⟩ : ∃ M : Ω → ℝ≥0∞, M = fun ω => ⨆ n : Fin (J + 1), X n ω := ⟨_, rfl⟩
  have hMm : Measurable M := hMd ▸ .iSup fun n => hXm n
  obtain ⟨K, hK, hMK⟩ : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ ω, M ω ≤ K := by
    choose K hK hX using hbd
    refine ⟨∑ n ∈ Finset.range (J + 1), K n, (ENNReal.sum_ne_top.mpr fun n _ => hK n), fun ω => ?_⟩
    rw [hMd]
    refine iSup_le fun n => (hX n ω).trans ?_
    exact Finset.single_le_sum (f := K) (fun _ _ => zero_le) (Finset.mem_range.mpr n.isLt)
  have hMt : ∀ ω, M ω ≠ ∞ := fun ω => ne_top_of_le_ne_top hK (hMK ω)
  let m : Ω → ℝ := fun ω => (M ω).toReal
  have hmm : Measurable m := hMm.ennreal_toReal
  have hm0 : ∀ ω, 0 ≤ m ω := fun ω => ENNReal.toReal_nonneg
  have hmM : ∀ ω, ENNReal.ofReal (m ω) = M ω := fun ω => ENNReal.ofReal_toReal (hMt ω)
  let Z : Ω → ℝ≥0∞ := fun ω => Y ω + c
  have hZ : Measurable Z := hY.add measurable_const
  let ν : Measure Ω := μ.withDensity Z
  have hlt : ∀ {t : ℝ}, 0 < t → ∀ ω, t < m ω ↔ ENNReal.ofReal t < M ω := fun {t} ht ω => by
    rw [← hmM ω]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).symm
  have hweak : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * μ {ω | t < m ω / 2} ≤ ν {ω | t < m ω} := by
    intro t ht
    have h1 := h.weak_sharp hu h0 hosc J (t := ENNReal.ofReal t) ENNReal.ofReal_ne_top
    have e1 : {ω | t < m ω / 2} = {ω | 2 * ENNReal.ofReal t < ⨆ n : Fin (J + 1), X n ω} := by
      ext ω
      have e : 2 * ENNReal.ofReal t = ENNReal.ofReal (2 * t) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, e, lt_div_iff₀ zero_lt_two, mul_comm t,
        hlt (by positivity), hMd]
    have e2 : {ω | t < m ω} = {ω | ENNReal.ofReal t < ⨆ n : Fin (J + 1), X n ω} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hlt ht, hMd]
    rw [e1, e2, withDensity_apply _ (measurableSet_lt measurable_const (hMd ▸ hMm))]
    exact h1
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ ω, M ω ^ P ∂μ := ⟨_, rfl⟩
  have hItop : I ≠ ∞ := by
    rw [hI]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω => ENNReal.rpow_le_rpow (hMK ω) hP0.le)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hP0.le hK) (measure_ne_top _ _)
  have h2P : (0 : ℝ) < 2 ^ P := by positivity
  have hI2 : I = ENNReal.ofReal (2 ^ P) * ∫⁻ ω, ENNReal.ofReal ((m ω / 2) ^ P) ∂μ := by
    rw [hI, ← lintegral_const_mul _ ((hmm.div_const 2).pow_const P).ennreal_ofReal]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_mul h2P.le, ← Real.mul_rpow zero_le_two (by have := hm0 ω; positivity),
      mul_div_cancel₀ _ two_ne_zero, ← ENNReal.ofReal_rpow_of_nonneg (hm0 ω) hP0.le, hmM]
  have hkey : ∫⁻ ω, ENNReal.ofReal ((m ω / 2) ^ P) ∂μ ≤
      ENNReal.ofReal (P / (P - 1)) * ∫⁻ ω, Z ω * M ω ^ (P - 1) ∂μ := by
    have h1 := lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (.of_forall fun ω => div_nonneg (hm0 ω) zero_le_two) (hmm.div_const 2).aemeasurable hP0
    have h2 := lintegral_rpow_eq_lintegral_meas_lt_mul ν (.of_forall hm0) hmm.aemeasurable hPm
    have h3 : ∫⁻ t in Set.Ioi (0 : ℝ), μ {a | t < m a / 2} * ENNReal.ofReal (t ^ (P - 1)) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ν {a | t < m a} * ENNReal.ofReal (t ^ (P - 1 - 1)) := by
      refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall
        fun t ht => ?_))
      have ht : 0 < t := ht
      have e : ENNReal.ofReal (t ^ (P - 1)) =
          ENNReal.ofReal t * ENNReal.ofReal (t ^ (P - 1 - 1)) := by
        rw [← ENNReal.ofReal_mul ht.le]
        congr 1
        nth_rewrite 2 [← Real.rpow_one t]
        rw [← Real.rpow_add ht]
        congr 1
        ring
      rw [e, ← mul_assoc, mul_comm (μ _)]
      exact mul_le_mul' (hweak t ht) le_rfl
    have h4 : ∫⁻ ω, ENNReal.ofReal (m ω ^ (P - 1)) ∂ν = ∫⁻ ω, Z ω * M ω ^ (P - 1) ∂μ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hZ (hmm.pow_const _).ennreal_ofReal]
      refine lintegral_congr fun ω => ?_
      rw [Pi.mul_apply, ← ENNReal.ofReal_rpow_of_nonneg (hm0 ω) hPm.le, hmM]
    rw [h1, ← h4, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ hPm.ne']
    exact mul_le_mul' le_rfl h3
  have hholder : ∫⁻ ω, Z ω * M ω ^ (P - 1) ∂μ ≤ nrm P μ Z * I ^ (1 / (P / (P - 1))) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hZ.aemeasurable
      (hMm.pow_const (P - 1)).aemeasurable
    refine h1.trans (le_of_eq ?_)
    have e : ∀ ω, (M ω ^ (P - 1)) ^ (P / (P - 1)) = M ω ^ P := fun ω => by
      rw [← ENNReal.rpow_mul]
      congr 1
      field_simp
    simp only [nrm, hI, e]
  have hfin : I ≤ (ENNReal.ofReal (2 ^ P * (P / (P - 1))) * nrm P μ Z) *
      I ^ (1 / (P / (P - 1))) := by
    calc I = ENNReal.ofReal (2 ^ P) * ∫⁻ ω, ENNReal.ofReal ((m ω / 2) ^ P) ∂μ := hI2
      _ ≤ ENNReal.ofReal (2 ^ P) * (ENNReal.ofReal (P / (P - 1)) *
          (nrm P μ Z * I ^ (1 / (P / (P - 1))))) :=
        mul_le_mul' le_rfl (hkey.trans (mul_le_mul' le_rfl hholder))
      _ = _ := by rw [ENNReal.ofReal_mul h2P.le]; ring
  have := absorb hc hItop hfin
  rw [hI] at this
  rw [← hMd]
  exact this

end MaximalInequality

#print axioms MaximalInequality.Averages.sharp_doob
