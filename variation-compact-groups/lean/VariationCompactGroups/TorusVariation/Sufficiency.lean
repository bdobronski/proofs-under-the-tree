import VariationCompactGroups.TorusVariation.Scales
import VariationCompactGroups.TorusMaximal.Main

/-!
# The positive part of Theorem 1.1 (i) of `variation-bounds`

`TorusVariation.sufficiency : VariationalCarleson → LepingleTheorem → …`: for the enumeration
`TorusMaximal.enum0` the estimate (1.1) holds when `r > max(2, p')`. CONDITIONAL FORMALIZATION; the
second hypothesis is proved in `TorusVariation.Lepingle`.

DIFFERENCE from the paper. The paper (Lemma 2.1, `lem:varlex`) uses a weighted estimate on the line
and extrapolation to get a vector-valued variational estimate inside the blocks, with partitions
depending on the block. Here the SCALAR variational Carleson theorem on the circle (Oberlin et al.,
Theorem 1.1) suffices: the blocks `f_0, f_1, …` are placed in one polynomial `∑_k e^{2πikt} f_k(θ)`
on `𝕋^{d+1}`, whose spectrum `{(k, y)}` is ordered lexicographically, first by the block. Its
`r`-variation controls the variations inside all blocks at once, with arbitrary partitions
(`TorusVariation.paste`), and its norm is, for each fixed `t`, the norm of a block sum with
coefficients of modulus `1` (`blocks_unimodular`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusVariation

open TorusBasis TorusMaximal

open private emb_apply_fin norm_charN_apply from VariationCompactGroups.TorusBasis.CharacterBasis

/-! ## The extra coordinate -/

/-- The position `(k, w)` in the lexicographic order on `ℤ × ℤ^d = ℤ^{d+1}`. -/
abbrev posn {d : ℕ} (k : ℕ) (w : Fin d → ℤ) : Lex (Fin (d + 1) → ℤ) :=
  toLex (Fin.cons (k : ℤ) w)

theorem toLex_cons_lt {d : ℕ} (j k : ℤ) (y w : Fin d → ℤ) :
    toLex (Fin.cons j y : Fin (d + 1) → ℤ) < toLex (Fin.cons k w : Fin (d + 1) → ℤ) ↔
      j < k ∨ (j = k ∧ toLex y < toLex w) := by
  constructor
  · rintro ⟨i, h1, h2⟩
    revert h1 h2
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _ h2
      exact .inl h2
    · intro h1 h2
      refine .inr ⟨h1 0 (Fin.succ_pos i), ⟨i, fun l hl => ?_, h2⟩⟩
      exact h1 l.succ (Fin.succ_lt_succ_iff.mpr hl)
  · rintro (h | ⟨rfl, ⟨i, h1, h2⟩⟩)
    · exact ⟨0, fun l hl => absurd hl (Fin.not_lt_zero l), h⟩
    · refine ⟨i.succ, fun l => ?_, h2⟩
      refine Fin.cases (fun _ => rfl) (fun l hl => ?_) l
      exact h1 l (Fin.succ_lt_succ_iff.mp hl)

theorem toLex_cons_le {d : ℕ} (j k : ℤ) (y w : Fin d → ℤ) :
    toLex (Fin.cons j y : Fin (d + 1) → ℤ) ≤ toLex (Fin.cons k w : Fin (d + 1) → ℤ) ↔
      j < k ∨ (j = k ∧ toLex y ≤ toLex w) := by
  rw [← not_lt, toLex_cons_lt, not_or, not_and, not_lt, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1.lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, h2 h.symm⟩
  · rintro (h | ⟨h, h'⟩)
    · exact ⟨h.le, fun e => absurd e h.ne'⟩
    · exact ⟨h.le, fun _ => h'⟩

theorem charN_cons {d : ℕ} (k : ℤ) (y : Fin d → ℤ) (t : UnitAddCircle)
    (θ : Fin d → UnitAddCircle) :
    charN (Fin.cons k y : Fin (d + 1) → ℤ) (Fin.cons t θ : Fin (d + 1) → UnitAddCircle) =
      AddCircle.fourier k t * charN y θ := by
  simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]

theorem measurable_cons {d : ℕ} : Measurable fun q : UnitAddCircle × (Fin d → UnitAddCircle) =>
    (Fin.cons q.1 q.2 : Fin (d + 1) → UnitAddCircle) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]
    exact measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply i).comp measurable_snd

/-- Fubini for `𝕋^{d+1} = 𝕋 × 𝕋^d`. -/
theorem lintegral_cons {d : ℕ} {G : (Fin (d + 1) → UnitAddCircle) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂haarN (d + 1) =
      ∫⁻ t, ∫⁻ θ, G (Fin.cons t θ) ∂haarN d ∂AddCircle.haarAddCircle := by
  have mp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) => (AddCircle.haarAddCircle : Measure UnitAddCircle)) 0
  have hc := hG.comp (measurable_cons (d := d))
  have h1 := mp.lintegral_comp hc
  have h2 : ∫⁻ x, G x ∂haarN (d + 1) = ∫⁻ x, (G ∘ fun q : UnitAddCircle ×
      (Fin d → UnitAddCircle) => (Fin.cons q.1 q.2 : Fin (d + 1) → UnitAddCircle))
        (MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddCircle) 0 x) ∂haarN (d + 1) := by
    refine lintegral_congr fun x => congrArg G ?_
    funext i
    refine Fin.cases rfl (fun i => rfl) i
  rw [h2]
  refine h1.trans ?_
  exact lintegral_prod _ hc.aemeasurable

/-! ## Blocks with coefficients of modulus 1 -/

/-- `‖∑_k c_k f_k‖_p ≤ C ‖f‖_p` for complex `|c_k| ≤ 1`. -/
theorem blocks_unimodular {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {d : ℕ}, 1 ≤ d → ∀ f : C(Fin d → UnitAddCircle, ℂ), IsTrigPoly f → ∀ c : ℕ → ℂ,
      (∀ k, ‖c k‖ ≤ 1) → nrm p.toReal (haarN d)
        (fun θ => ‖∑ k ∈ Finset.range d, c k *
          mdiff (fun k (_ : Unit) => AA k f θ) k ()‖ₑ) ≤
            C * nrm p.toReal (haarN d) fun θ => ‖f θ‖ₑ := by
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨C, hC, h⟩ := blocks_signed hp1 hp
  refine ⟨C + C, by finiteness, fun {d} hd f hf c hc => ?_⟩
  let g : ℕ → (Fin d → UnitAddCircle) → ℂ := fun k θ => mdiff (fun k (_ : Unit) => AA k f θ) k ()
  have hgc : ∀ k, Continuous (g k) := by
    intro k
    cases k with
    | zero => exact (AA 0 f).continuous
    | succ k => exact (AA (k + 1) f).continuous.sub (AA k f).continuous
  have h1 := h hd f hf (fun k => (c k).re) fun k => (Complex.abs_re_le_norm _).trans (hc k)
  have h2 := h hd f hf (fun k => (c k).im) fun k => (Complex.abs_im_le_norm _).trans (hc k)
  have hm : ∀ s : ℕ → ℝ, Measurable fun θ => ‖∑ k ∈ Finset.range d, (s k : ℂ) * g k θ‖ₑ :=
    fun s => (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (hgc k)).measurable.eNorm
  calc _ ≤ nrm p.toReal (haarN d) (fun θ =>
        ‖∑ k ∈ Finset.range d, ((c k).re : ℂ) * g k θ‖ₑ +
          ‖∑ k ∈ Finset.range d, ((c k).im : ℂ) * g k θ‖ₑ) := by
        refine nrm_mono hP0.le (.of_forall fun θ => ?_)
        have e : ∑ k ∈ Finset.range d, c k * g k θ =
            ∑ k ∈ Finset.range d, ((c k).re : ℂ) * g k θ +
              Complex.I * ∑ k ∈ Finset.range d, ((c k).im : ℂ) * g k θ := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          nth_rewrite 1 [← Complex.re_add_im (c k)]
          ring
        change ‖∑ k ∈ Finset.range d, c k * g k θ‖ₑ ≤ _
        rw [e]
        refine (eNorm_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
        rw [eNorm_mul, ← ofReal_norm Complex.I, Complex.norm_I, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := nrm_add_le hP1 (hm _).aemeasurable (hm _).aemeasurable
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by rw [add_mul]

/-! ## A polynomial on `𝕋^{d+1}` -/

section Extended

variable {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)

/-- The extended spectrum: `y ↦ (bn y, y)`. -/
def extEmb : (Fin d → ℤ) ↪ (Fin (d + 1) → ℤ) where
  toFun y := Fin.cons (bn (emb d y) : ℤ) y
  inj' y z h := by
    funext i
    exact congrFun h i.succ

theorem mem_Blk {k : ℕ} {y : Fin d → ℤ} : y ∈ Blk T k ↔ y ∈ T ∧ bn (emb d y) = k := by
  classical
  rw [Blk, Finset.mem_filter, mem_block_iff]

/-- A lexicographic sum of the extended polynomial: the full earlier blocks and a part of block
`k`. -/
theorem lexSum_ext (k : ℕ) (w : Fin d → ℤ) (t : UnitAddCircle) (θ : Fin d → UnitAddCircle) :
    lexSum (T.map extEmb) (fun Y => a (Fin.tail Y)) (toLex (Fin.cons (k : ℤ) w)) (Fin.cons t θ) =
      ∑ y ∈ T with bn (emb d y) < k,
          a y * (AddCircle.fourier (bn (emb d y) : ℤ) t * charN y θ) +
        AddCircle.fourier (k : ℤ) t * lexSum (Blk T k) a (toLex w) θ := by
  classical
  have e1 : lexSum (Blk T k) a (toLex w) θ =
      ∑ y ∈ T, if bn (emb d y) = k ∧ toLex y ≤ toLex w then a y * charN y θ else 0 := by
    rw [lexSum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Finset.mem_filter, mem_Blk, and_assoc]
  rw [e1, lexSum, Finset.sum_filter, Finset.sum_map, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 : (extEmb y : Fin (d + 1) → ℤ) = Fin.cons (bn (emb d y) : ℤ) y := rfl
  simp only [h2, toLex_cons_le, charN_cons, Fin.tail_cons, Nat.cast_lt, Nat.cast_inj]
  by_cases h3 : bn (emb d y) < k
  · have h4 : ¬ bn (emb d y) = k := h3.ne
    simp [h3, h4]
  · by_cases h4 : bn (emb d y) = k
    · by_cases h5 : toLex y ≤ toLex w
      · simp only [h4, h5, lt_irrefl, and_self, or_true, ite_true, ite_false, zero_add]
        ring
      · simp [h4, h5]
    · simp [h3, h4]

/-- The extended polynomial is `∑_k e^{2πikt} f_k(θ)`. -/
theorem poly_ext (hT : ∀ y ∈ T, emb d y ∈ Gset d) (t : UnitAddCircle)
    (θ : Fin d → UnitAddCircle) :
    ∑ Y ∈ T.map extEmb, a (Fin.tail Y) * charN Y (Fin.cons t θ : Fin (d + 1) → UnitAddCircle) =
      ∑ k ∈ Finset.range d, AddCircle.fourier (k : ℤ) t * mdiff (fun k (_ : Unit) =>
        AA k (∑ y ∈ T, a y • charN y : C(Fin d → UnitAddCircle, ℂ)) θ) k () := by
  classical
  have e : ∀ k ∈ Finset.range d, AddCircle.fourier (k : ℤ) t * mdiff (fun k (_ : Unit) =>
      AA k (∑ y ∈ T, a y • charN y : C(Fin d → UnitAddCircle, ℂ)) θ) k () =
      ∑ y ∈ T, if bn (emb d y) = k then
        a y * (AddCircle.fourier (bn (emb d y) : ℤ) t * charN y θ) else 0 := by
    intro k hk
    rw [mdiff_AA T a (Finset.mem_range.mp hk), ← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun y hy => ?_
    · ext y
      rw [mem_Blk, Finset.mem_filter]
    · rw [(Finset.mem_filter.mp hy).2]
      ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm, Finset.sum_map]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h2 : (extEmb y : Fin (d + 1) → ℤ) = Fin.cons (bn (emb d y) : ℤ) y := rfl
  rw [h2, charN_cons, Fin.tail_cons, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_range.mpr (bn_lt_iff.mpr (hT y hy)))]

/-- **Pointwise estimate**: for every `t`
`V^r(S_N f : N ≥ 0) ≤ V^r(A_k f : k ≤ d) + 3 V^r(lexicographic sums of the extended polynomial)`. -/
theorem pointwise {r : ℝ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hT : ∀ y ∈ T, emb d y ∈ Gset d)
    (t : UnitAddCircle) (θ : ℕ → UnitAddCircle) :
    rVar r (fun N : ℕ => S enum0 N (lift T a) θ) ≤
      rVar r (fun k : Fin (d + 1) => endp (∑ y ∈ T, a y • charN y) (projT d θ) k) +
        3 * rVar r fun W : Lex (Fin (d + 1) → ℤ) =>
          lexSum (T.map extEmb) (fun Y => a (Fin.tail Y)) W (Fin.cons t (projT d θ)) := by
  classical
  have hr0 : 0 < r := by linarith
  obtain ⟨f, hf⟩ : ∃ f : C(Fin d → UnitAddCircle, ℂ), f = ∑ y ∈ T, a y • charN y := ⟨_, rfl⟩
  rw [← hf]
  -- `K` larger than the coordinates of all points of `F_d`
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ z ∈ Gset d, ∀ i : ℕ, |z i| < (K : ℤ) := by
    refine ⟨((Gset d).sup fun z => z.support.sup fun i => (z i).natAbs) + 1, fun z hz i => ?_⟩
    have h1 : (z.support.sup fun i => (z i).natAbs) ≤
        (Gset d).sup fun z => z.support.sup fun i => (z i).natAbs :=
      Finset.le_sup (f := fun z : ℕ →₀ ℤ => z.support.sup fun i => (z i).natAbs) hz
    have h2 : (z i).natAbs ≤ z.support.sup fun i => (z i).natAbs := by
      by_cases hi : i ∈ z.support
      · exact Finset.le_sup (f := fun i => (z i).natAbs) hi
      · rw [Finsupp.notMem_support_iff.mp hi]
        exact Nat.zero_le _
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_lt.mpr (Nat.lt_succ_of_le (h2.trans h1))
  -- the block number and the last frequency
  let κ : ℕ → ℕ := fun N => N.casesOn 0 fun l => min (bn (enum0 l)) d
  let w : ℕ → Fin d → ℤ := fun N => N.casesOn (wStar d K) fun l =>
    if bn (enum0 l) < d then fun i => enum0 l i else wStar d K
  have hw : ∀ N, toLex (wStar d K) ≤ toLex (w N) := by
    intro N
    cases N with
    | zero => exact le_rfl
    | succ l =>
      simp only [w]
      split_ifs with h
      · exact ge_wStar fun i => hK _ (bn_lt_iff.mp h) i
      · exact le_rfl
  have hstep : ∀ N, κ N < κ (N + 1) ∨ (κ N = κ (N + 1) ∧ toLex (w N) ≤ toLex (w (N + 1))) := by
    intro N
    cases N with
    | zero =>
      rcases Nat.eq_zero_or_pos (κ (0 + 1)) with h | h
      · have h' := hw (0 + 1)
        exact .inr ⟨h.symm, h'⟩
      · exact .inl h
    | succ l =>
      have h := enum0_lt (show l < l + 1 from Nat.lt_succ_self l)
      simp only [κ, w]
      rcases h with h | ⟨h, h'⟩
      · by_cases h1 : bn (enum0 l) < d
        · left
          rw [lt_min_iff, min_lt_iff, min_lt_iff]
          exact ⟨.inl h, .inl h1⟩
        · right
          have h2 : ¬ bn (enum0 (l + 1)) < d := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
          exact ⟨by omega, le_rfl⟩
      · right
        refine ⟨by rw [h], ?_⟩
        by_cases h1 : bn (enum0 l) < d
        · have h2 : bn (enum0 (l + 1)) < d := h ▸ h1
          rw [ite_eq_left h1, ite_eq_left h2]
          obtain ⟨x, hx⟩ := exists_emb_of_mem le_rfl (bn_lt_iff.mp h1)
          obtain ⟨x', hx'⟩ := exists_emb_of_mem le_rfl (bn_lt_iff.mp h2)
          have e1 : (fun i : Fin d => enum0 l i) = x := funext fun i => by
            rw [← hx, emb_apply_fin]
          have e2 : (fun i : Fin d => enum0 (l + 1) i) = x' := funext fun i => by
            rw [← hx', emb_apply_fin]
          rw [← hx, ← hx', toLex_emb_le_iff] at h'
          rw [e1, e2]
          exact h'
        · have h2 : ¬ bn (enum0 (l + 1)) < d := h ▸ h1
          rw [ite_eq_right h1, ite_eq_right h2]
  have hκ : Monotone κ := monotone_nat_of_le_succ fun N => by
    rcases hstep N with h | h
    · exact h.le
    · exact h.1.le
  have hκd : ∀ N, κ N ≤ d := by
    intro N
    cases N with
    | zero => exact Nat.zero_le _
    | succ l => exact min_le_right _ _
  let pos : ℕ → Lex (Fin (d + 1) → ℤ) := fun N => posn (κ N) (w N)
  let st : ℕ → Lex (Fin (d + 1) → ℤ) := fun k => posn k (wStar d K)
  have hpos : Monotone pos := monotone_nat_of_le_succ fun N => by
    rw [toLex_cons_le]
    rcases hstep N with h | h
    · exact .inl (by exact_mod_cast h)
    · exact .inr ⟨by exact_mod_cast h.1, h.2⟩
  let β : ℕ → ℂ := fun N => lexSum (Blk T (κ N)) a (toLex (w N)) (projT d θ)
  -- the start of a block: the empty sum
  have hzero : ∀ k, lexSum (Blk T k) a (toLex (wStar d K)) (projT d θ) = 0 := by
    intro k
    rw [lexSum, Finset.filter_false_of_mem, Finset.sum_empty]
    intro y hy hle
    have hyG := hT y ((mem_Blk T).mp hy).1
    have h1 : toLex (wStar d K) < toLex y :=
      ⟨⟨0, hd⟩, fun j hj => absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero _), by
        have h2 := (abs_lt.mp (hK _ hyG 0)).1
        have h3 := emb_apply_fin y ⟨0, hd⟩
        simp only at h3
        rw [h3] at h2
        exact h2⟩
    exact absurd hle (not_le_of_gt h1)
  let Z : Lex (Fin (d + 1) → ℤ) → ℂ := fun W =>
    lexSum (T.map extEmb) (fun Y => a (Fin.tail Y)) W (Fin.cons t (projT d θ))
  have hunit : ∀ (k : ℤ) (x : ℂ), ‖AddCircle.fourier k t * x‖ₑ = ‖x‖ₑ := by
    intro k x
    rw [eNorm_mul, ← ofReal_norm (AddCircle.fourier k t), AddCircle.fourier_apply,
      Circle.norm_coe, ENNReal.ofReal_one, one_mul]
  have hZ : ∀ (k : ℕ) (u v : Fin d → ℤ), ‖Z (toLex (Fin.cons (k : ℤ) v)) -
      Z (toLex (Fin.cons (k : ℤ) u))‖ₑ =
      ‖lexSum (Blk T k) a (toLex v) (projT d θ) - lexSum (Blk T k) a (toLex u) (projT d θ)‖ₑ := by
    intro k u v
    simp only [Z]
    rw [lexSum_ext, lexSum_ext, add_sub_add_left_eq_sub, ← mul_sub, hunit]
  -- the value of the partial sum
  have hval : ∀ N, S enum0 N (lift T a) θ = endp f (projT d θ) (min (κ N) d) + β N := by
    intro N
    rw [min_eq_left (hκd N)]
    cases N with
    | zero =>
      have h1 : β 0 = 0 := hzero 0
      rw [h1]
      simp [S, endp, κ]
    | succ l =>
      by_cases h : bn (enum0 l) < d
      · obtain ⟨x, hx⟩ := exists_emb_of_mem le_rfl (bn_lt_iff.mp h)
        have e1 : (fun i : Fin d => enum0 l i) = x := funext fun i => by
          rw [← hx, emb_apply_fin]
        rw [S_enum0_block T a l h hx θ]
        simp only [β, κ, w, endp, min_eq_left h.le, h, ite_true, e1, hf]
      · have h' : d ≤ bn (enum0 l) := not_lt.mp h
        rw [S_enum0_full T a hT l h' θ]
        have hκ' : κ (l + 1) = d := min_eq_right h'
        have hw' : w (l + 1) = wStar d K := by simp only [w, h, ite_false]
        have h1 : β (l + 1) = 0 := by
          simp only [β]
          rw [hw']
          exact hzero _
        rw [h1, add_zero, hκ', endp, ite_eq_right (by omega), hf, AA_apply T a (by omega),
          Nat.sub_add_cancel hd]
        exact (Finset.sum_congr rfl fun y hy => by rw [ite_eq_left (hT y hy)]).symm
  simp only [hval]
  refine (paste hr hκ (fun k => endp f (projT d θ) (min k d)) β Z pos st hpos (fun N => ?_)
    (fun N M h => ?_) (fun N => ?_) fun N M h => ?_).trans (add_le_add ?_ le_rfl)
  · rw [toLex_cons_le]
    exact .inr ⟨rfl, hw N⟩
  · rw [toLex_cons_le]
    exact .inl (by exact_mod_cast h)
  · simp only [pos, st]
    rw [hZ, hzero, sub_zero]
  · simp only [pos, β]
    rw [h, hZ]
  · have hmono : Monotone fun k : ℕ => (⟨min k d, by omega⟩ : Fin (d + 1)) := fun a b hab => by
      rw [Fin.mk_le_mk]
      omega
    exact rVar_comp_le hr0 hmono fun k : Fin (d + 1) => endp f (projT d θ) k

end Extended

/-! ## Sufficiency -/

/-- The variational estimate for polynomials with spectrum in `F_d`, uniformly in `d`. -/
theorem var_lift (hVC : VariationalCarleson) (hL : LepingleTheorem) {p : ℝ≥0∞} {r : ℝ}
    (hp1 : 1 < p) (hp : p < ∞) (hr : 2 < r) (hpr : ENNReal.ofReal (r / (r - 1)) < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ), 1 ≤ d →
      (∀ y ∈ T, emb d y ∈ Gset d) →
      nrm p.toReal haarInf (fun θ => rVar r fun N : ℕ => S enum0 N (lift T a) θ) ≤
        C * nrm p.toReal haarInf fun θ => ‖lift T a θ‖ₑ := by
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  have hr1 : 1 ≤ r := by linarith
  obtain ⟨C₀, hC₀⟩ := hVC p r hr hpr hp
  have hF : (varNorm r hr1).toSeqFun.CircBound p.toReal (ENNReal.ofReal C₀ ^ p.toReal) :=
    circBound_of_eLpNorm (varNorm r hr1).toSeqFun hp1 hp hC₀
  obtain ⟨C₁, hC₁, hend⟩ := var_endpoints_le hL hp1 hp hr
  obtain ⟨C₂, hC₂, hbl⟩ := blocks_unimodular hp1 hp
  refine ⟨C₁ + 3 * (ENNReal.ofReal C₀ * C₂), by finiteness, fun {d} T a hd hT => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : C(Fin d → UnitAddCircle, ℂ), f = ∑ y ∈ T, a y • charN y := ⟨_, rfl⟩
  have hfT : IsTrigPoly f := ⟨T, a, hf⟩
  have hlift : ∀ θ, lift T a θ = f (projT d θ) := fun θ => by
    rw [hf]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  obtain ⟨Nf, hNf⟩ : ∃ Nf, Nf = nrm p.toReal (haarN d) fun t => ‖f t‖ₑ := ⟨_, rfl⟩
  have eN : nrm p.toReal haarInf (fun θ => ‖lift T a θ‖ₑ) = Nf := by
    simp only [hlift, hNf]
    exact nrm_comp_projT p.toReal (G := fun t => ‖f t‖ₑ) f.continuous.measurable.eNorm
  let W₁ : (Fin d → UnitAddCircle) → ℝ≥0∞ := fun x => rVar r fun k : Fin (d + 1) => endp f x k
  let W₂ : (Fin (d + 1) → UnitAddCircle) → ℝ≥0∞ := fun X =>
    rVar r fun W : Lex (Fin (d + 1) → ℤ) =>
      lexSum (T.map extEmb) (fun Y => a (Fin.tail Y)) W X
  have hm₁ : Measurable W₁ := measurable_rVar r fun k => by
    simp only [endp]
    split_ifs
    exacts [measurable_const, (AA _ f).continuous.measurable]
  have hm₂ : Measurable W₂ := measurable_rVar r fun W => (continuous_lexSum _ _ W).measurable
  -- the norm of `W₂` on `𝕋^{d+1}`
  have h2 : nrm p.toReal (haarN (d + 1)) W₂ ≤ ENNReal.ofReal C₀ * C₂ * Nf := by
    have h3 := hF.lex_nrm hP0 (T.map extEmb) fun Y => a (Fin.tail Y)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne', ENNReal.rpow_one] at h3
    refine h3.trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hmp : Measurable fun X : Fin (d + 1) → UnitAddCircle =>
        ‖∑ Y ∈ T.map extEmb, a (Fin.tail Y) * charN Y X‖ₑ ^ p.toReal :=
      (Continuous.measurable (continuous_finsetSum _ fun Y _ =>
        continuous_const.mul (charN Y).continuous)).eNorm.pow_const _
    have h4 : ∫⁻ X, ‖∑ Y ∈ T.map extEmb, a (Fin.tail Y) * charN Y X‖ₑ ^ p.toReal
        ∂haarN (d + 1) ≤ (C₂ * Nf) ^ p.toReal := by
      rw [lintegral_cons hmp]
      have h5 : ∀ t : UnitAddCircle, ∫⁻ θ, ‖∑ Y ∈ T.map extEmb, a (Fin.tail Y) *
          charN Y (Fin.cons t θ : Fin (d + 1) → UnitAddCircle)‖ₑ ^ p.toReal ∂haarN d ≤
          (C₂ * Nf) ^ p.toReal := by
        intro t
        simp only [poly_ext T a hT, ← hf]
        rw [← nrm_rpow hP0, hNf]
        refine ENNReal.rpow_le_rpow (hbl hd f hfT (fun k => AddCircle.fourier (k : ℤ) t)
          fun k => ?_) hP0.le
        rw [AddCircle.fourier_apply, Circle.norm_coe]
      refine (lintegral_mono h5).trans (le_of_eq ?_)
      rw [lintegral_const, measure_univ, mul_one]
    calc _ ≤ ((C₂ * Nf) ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow h4 (by positivity)
      _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
  -- averaging over `t`
  let V : (ℕ → UnitAddCircle) → ℝ≥0∞ := fun θ => rVar r fun N : ℕ => S enum0 N (lift T a) θ
  have hVm : Measurable V := measurable_rVar r fun N => (continuous_S _ N _).measurable
  have hmc : Measurable fun q : UnitAddCircle × (ℕ → UnitAddCircle) =>
      (W₁ (projT d q.2) + 3 * W₂ (Fin.cons q.1 (projT d q.2))) := by
    have hπ := (measurePreserving_projT d).measurable
    exact (hm₁.comp (hπ.comp measurable_snd)).add ((hm₂.comp (measurable_cons.comp
      (measurable_fst.prodMk (hπ.comp measurable_snd)))).const_mul 3)
  let ν : Measure (UnitAddCircle × (ℕ → UnitAddCircle)) := AddCircle.haarAddCircle.prod haarInf
  have h6 : nrm p.toReal haarInf V ≤ nrm p.toReal ν fun q =>
      W₁ (projT d q.2) + 3 * W₂ (Fin.cons q.1 (projT d q.2)) := by
    refine nrm_le_of_lintegral_le hP0 ?_
    rw [lintegral_prod _ (hmc.pow_const _).aemeasurable]
    calc ∫⁻ θ, V θ ^ p.toReal ∂haarInf =
          ∫⁻ _t : UnitAddCircle, ∫⁻ θ, V θ ^ p.toReal ∂haarInf ∂AddCircle.haarAddCircle := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono fun t => lintegral_mono fun θ =>
          ENNReal.rpow_le_rpow (by
            have h := pointwise T a hr1 hd hT t θ
            rw [← hf] at h
            exact h) hP0.le
  have hπ := measurePreserving_projT d
  have e1 : nrm p.toReal ν (fun q => W₁ (projT d q.2)) = nrm p.toReal (haarN d) W₁ := by
    have hmm : Measurable fun q : UnitAddCircle × (ℕ → UnitAddCircle) =>
        W₁ (projT d q.2) ^ p.toReal :=
      (hm₁.comp (hπ.measurable.comp measurable_snd)).pow_const _
    rw [← nrm_comp_projT p.toReal hm₁, nrm, nrm, lintegral_prod _ hmm.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  have hm₃ : Measurable fun q : UnitAddCircle × (ℕ → UnitAddCircle) =>
      W₂ (Fin.cons q.1 (projT d q.2)) :=
    hm₂.comp (measurable_cons.comp (measurable_fst.prodMk (hπ.measurable.comp measurable_snd)))
  have e2 : nrm p.toReal ν (fun q => W₂ (Fin.cons q.1 (projT d q.2))) =
      nrm p.toReal (haarN (d + 1)) W₂ := by
    rw [nrm, nrm, lintegral_prod _ (hm₃.pow_const _).aemeasurable,
      lintegral_cons (hm₂.pow_const _)]
    congr 1
    refine lintegral_congr fun t => ?_
    exact hπ.lintegral_comp (f := fun θ => W₂ (Fin.cons t θ) ^ p.toReal)
      ((hm₂.comp (measurable_cons.comp (measurable_const.prodMk measurable_id))).pow_const _)
  calc nrm p.toReal haarInf V ≤ _ := h6
    _ ≤ _ := nrm_add_le hP1 (hm₁.comp (hπ.measurable.comp measurable_snd)).aemeasurable
        (hm₃.const_mul 3).aemeasurable
    _ ≤ C₁ * Nf + 3 * (ENNReal.ofReal C₀ * C₂ * Nf) := by
        rw [nrm_const_mul hP0 _ hm₃.aemeasurable, e1, e2]
        refine add_le_add ?_ (mul_le_mul' le_rfl h2)
        rw [hNf]
        exact hend hd f hfT
    _ = _ := by rw [eN]; ring

/-- **Sufficiency** in Theorem 1.1 (i): for the enumeration `enum0` the estimate (1.1) holds when
`1 < p < ∞` and `r > max(2, p')`. CONDITIONAL on `VariationalCarleson` and `LepingleTheorem`. -/
theorem sufficiency (hVC : VariationalCarleson) (hL : LepingleTheorem) {p : ℝ≥0∞} {r : ℝ}
    (hp1 : 1 < p) (hp : p < ∞) (hr : max 2 (conjExp p) < r) : Holds enum0 p r := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hPt : 1 < p.toReal := Burkholder.one_lt_toReal hp1 hp.ne
  obtain ⟨hr2, hrp⟩ := max_lt_iff.mp hr
  have hr1 : 1 ≤ r := by linarith
  -- `r > p'` means `p > r'`
  have hpr : ENNReal.ofReal (r / (r - 1)) < p := by
    rw [← ENNReal.ofReal_toReal hp.ne]
    refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ?_
    rw [conjExp, div_lt_iff₀ (by linarith)] at hrp
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨C, hC, h⟩ := var_lift hVC hL hp1 hp hr2 hpr
  refine ⟨C.toReal, fun f hf => ?_⟩
  have h1 := (varNorm r hr1).extend hp1 hp enum0 hC (fun T a hd hT => h T a hd hT) hf
  have hm : Measurable fun θ => rVar r fun N : ℕ => S enum0 N f θ :=
    measurable_rVar r fun N => (continuous_S enum0 N f).measurable
  rw [ENNReal.ofReal_toReal hC, eLpNorm_eq_nrm hp0 hp.ne hm.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne hf.aestronglyMeasurable]
  simpa only [eNorm_eq_self] using! h1

end TorusVariation
