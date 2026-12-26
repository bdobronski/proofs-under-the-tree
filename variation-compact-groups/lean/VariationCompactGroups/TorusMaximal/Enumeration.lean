import VariationCompactGroups.TorusMaximal.Blocks
import VariationCompactGroups.TorusMaximal.Lex

/-!
# The enumeration, partial sums of polynomials and the passage to `L^p(𝕋^ℕ)`

From `maximal-inequality`, also used by `variation-bounds`.

* `Gset k ⊂ Γ`: the set `F_k` of the paper (`Gset 0 = ∅`); `enum0`: the concrete enumeration of
  Section 5 (the blocks `F_{k+1} ∖ F_k` in increasing order of `k`, lexicographically increasing
  inside a block). `variation-bounds` uses the same enumeration.
* `S_poly_eq`: the form of the partial sums of a polynomial in the enumeration `enum0`.
* `SeqNorm`, `SeqNorm.extend`: the passage from polynomials to `f ∈ L^p(𝕋^ℕ)`, common to the
  supremum and to the `r`-variation.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusMaximal

open TorusBasis

open private mult_sum emb_apply_fin exists_conj continuous_projT
  norm_charN_apply from VariationCompactGroups.TorusBasis.CharacterBasis

/-! ## The sets `F_k ⊂ Γ` -/

/-- The set `F_k ⊂ Γ`; `F_0 = ∅`, `F_{k+1}` is the set `A` of the tree of dimension `k + 1`. -/
def Gset : ℕ → Finset (ℕ →₀ ℤ)
  | 0 => ∅
  | k + 1 => ((D k).finite_A (Nat.succ_pos k) (one_le_NN k)).toFinset.map (emb (k + 1))

theorem emb_res {d k : ℕ} (hk : k ≤ d) {x : Fin d → ℤ} (hx : x ∈ V k) :
    emb k (res k x) = emb d x := by
  ext j
  rw [emb_apply, emb_apply]
  by_cases h1 : j < k
  · have h2 : j < d := h1.trans_le hk
    simp only [h1, h2, dite_true, res]
  · by_cases h2 : j < d
    · rw [dite_eq_right h1, dite_eq_left h2, hx ⟨j, h2⟩ (not_lt.mp h1)]
    · rw [dite_eq_right h1, dite_eq_right h2]

/-- In `ℤ^d`, `k < d`, the set `F_{k+1}` is `FF k`. -/
theorem emb_mem_Gset {d k : ℕ} (hk : k < d) (x : Fin d → ℤ) :
    emb d x ∈ Gset (k + 1) ↔ x ∈ FF k := by
  rw [Gset, Finset.mem_map]
  constructor
  · rintro ⟨z, hz, hzx⟩
    rw [Set.Finite.mem_toFinset] at hz
    have hV : x ∈ V (k + 1) := by
      intro i hi
      have h := DFunLike.congr_fun hzx (i : ℕ)
      rw [emb_apply_fin, emb_apply, dite_eq_right (not_lt.mpr hi)] at h
      exact h.symm
    refine ⟨hV, ?_⟩
    have h : emb (k + 1) z = emb (k + 1) (res (k + 1) x) := by rw [emb_res hk hV, hzx]
    rwa [← (emb (k + 1)).injective h]
  · rintro ⟨hV, hA⟩
    exact ⟨res (k + 1) x, (Set.Finite.mem_toFinset _).mpr hA, emb_res hk hV⟩

/-- An element of `F_k` lies in `ℤ^d` for `d ≥ k`. -/
theorem exists_emb_of_mem {k d : ℕ} (hk : k ≤ d) {y : ℕ →₀ ℤ} (hy : y ∈ Gset k) :
    ∃ x : Fin d → ℤ, emb d x = y := by
  cases k with
  | zero => exact absurd hy (Finset.notMem_empty y)
  | succ k =>
    obtain ⟨z, -, rfl⟩ := Finset.mem_map.mp hy
    exact (mem_range_emb _).mpr fun j hj => (mem_range_emb (emb (k + 1) z)).mp ⟨z, rfl⟩ j
      (hk.trans hj)

theorem NN_lt_succ (k : ℕ) : NN k < NN (k + 1) := by
  have h0 : 1 ≤ off (k + 1) := (Nat.succ_pos k).trans_le (le_off (k + 1))
  rw [← rr_off_succ, ← rr_off_succ, rr_succ h0]
  exact (rr_mono (Nat.succ_pos _) (off_lt_succ k)).trans_lt (rr_lt_RR h0)

theorem succ_le_NN : ∀ k, k + 1 ≤ NN k
  | 0 => le_rfl
  | k + 1 => (succ_le_NN k).trans_lt (NN_lt_succ k)

theorem FF_mono {d k : ℕ} : (FF k : Set (Fin d → ℤ)) ⊆ FF (k + 1) := by
  intro x hx
  refine mem_FF_of_absMax_le (V_mono (Nat.le_succ _) hx.1) ((absMax_le_of_mem_FF hx).trans ?_)
  have h0 : 1 ≤ off (k + 1) := (Nat.succ_pos k).trans_le (le_off (k + 1))
  rw [← rr_off_succ, rr_succ h0]
  exact (rr_lt_RR h0).le

theorem Gset_subset_succ (k : ℕ) : Gset k ⊆ Gset (k + 1) := by
  intro y hy
  cases k with
  | zero => exact absurd hy (Finset.notMem_empty y)
  | succ k =>
    obtain ⟨x, rfl⟩ := exists_emb_of_mem (Nat.le_succ (k + 1)) hy
    rw [emb_mem_Gset (Nat.lt_succ_self _)]
    exact FF_mono ((emb_mem_Gset (by omega) x).mp hy)

theorem Gset_mono {j k : ℕ} (h : j ≤ k) : Gset j ⊆ Gset k := by
  induction k, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ k _ ih => exact ih.trans (Gset_subset_succ k)

/-- `⋃_k F_k = Γ`. -/
theorem exists_mem_Gset (y : ℕ →₀ ℤ) : ∃ k, y ∈ Gset k := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k, (∀ j ∈ y.support, j < k + 1) ∧ ∀ j, (y j).natAbs ≤ k + 1 := by
    refine ⟨y.support.sup id + y.support.sup fun j => (y j).natAbs, fun j hj => ?_, fun j => ?_⟩
    · have h1 : j ≤ y.support.sup id := Finset.le_sup (f := id) hj
      omega
    · by_cases hj : j ∈ y.support
      · have h1 : (y j).natAbs ≤ y.support.sup fun j => (y j).natAbs :=
          Finset.le_sup (f := fun j => (y j).natAbs) hj
        omega
      · rw [Finsupp.notMem_support_iff.mp hj]
        simp
  obtain ⟨x, hx⟩ := (mem_range_emb (n := k + 1) y).mpr fun j hj => by
    by_contra h1
    exact absurd (hk1 j (Finsupp.mem_support_iff.mpr h1)) (not_lt.mpr hj)
  refine ⟨k + 1, ?_⟩
  rw [← hx, emb_mem_Gset (Nat.lt_succ_self k)]
  refine mem_FF_of_absMax_le (fun i hi => absurd i.isLt (not_lt.mpr hi))
    (le_trans (Finset.sup_le fun i _ => ?_) (succ_le_NN k))
  have h1 := hk2 i
  rwa [← hx, emb_apply_fin] at h1

/-! ## The enumeration -/

theorem exists_enum0 : ∃ e : ℕ ≃ (ℕ →₀ ℤ), ∀ l, ∃ k, e l ∈ Gset (k + 1) \ Gset k ∧
    (Finset.range (l + 1)).map e.toEmbedding =
      Gset k ∪ (Gset (k + 1) \ Gset k).filter fun x => toLex x ≤ toLex (e l) :=
  exists_block_enumeration (fun x : ℕ →₀ ℤ => toLex x) toLex.injective Gset rfl Gset_subset_succ
    exists_mem_Gset

/-- **The enumeration of Section 5**: the blocks `F_{k+1} ∖ F_k` concatenated, each
lexicographically increasing. -/
def enum0 : ℕ ≃ (ℕ →₀ ℤ) := exists_enum0.choose

/-- The set `{y_1, …, y_N}`. -/
def init (N : ℕ) : Finset (ℕ →₀ ℤ) := (Finset.range N).map enum0.toEmbedding

theorem init_succ (l : ℕ) : ∃ k, enum0 l ∈ Gset (k + 1) \ Gset k ∧
    init (l + 1) =
      Gset k ∪ (Gset (k + 1) \ Gset k).filter fun x => toLex x ≤ toLex (enum0 l) :=
  exists_enum0.choose_spec l

/-- The block number: `bn y = k` exactly when `y ∈ F_{k+1} ∖ F_k`. -/
def bn (y : ℕ →₀ ℤ) : ℕ := by
  classical
  exact Nat.find (⟨_, Gset_subset_succ _ (exists_mem_Gset y).choose_spec⟩ :
    ∃ k, y ∈ Gset (k + 1))

theorem mem_block_iff {y : ℕ →₀ ℤ} {k : ℕ} : y ∈ Gset (k + 1) \ Gset k ↔ bn y = k := by
  classical
  have hex : ∃ k, y ∈ Gset (k + 1) := ⟨_, Gset_subset_succ _ (exists_mem_Gset y).choose_spec⟩
  have hspec : y ∈ Gset (bn y + 1) := by unfold bn; exact Nat.find_spec hex
  have hmin : ∀ j, y ∈ Gset (j + 1) → bn y ≤ j := fun j hj => by
    unfold bn; exact Nat.find_min' hex hj
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (hmin k h1) ?_
    by_contra h
    exact h2 (Gset_mono (by omega) hspec)
  · rintro rfl
    refine ⟨hspec, fun h => ?_⟩
    rcases Nat.eq_zero_or_pos (bn y) with h0 | h0
    · rw [h0] at h
      exact absurd h (Finset.notMem_empty y)
    · have h1 := hmin (bn y - 1) (by rwa [Nat.sub_add_cancel h0])
      omega

theorem bn_lt_iff {y : ℕ →₀ ℤ} {d : ℕ} : bn y < d ↔ y ∈ Gset d := by
  have h := Finset.mem_sdiff.mp (mem_block_iff.mpr (rfl : bn y = bn y))
  constructor
  · exact fun hd => Gset_mono hd h.1
  · intro hy
    by_contra hd
    exact h.2 (Gset_mono (not_lt.mp hd) hy)

theorem init_succ' (l : ℕ) : init (l + 1) = Gset (bn (enum0 l)) ∪
    (Gset (bn (enum0 l) + 1) \ Gset (bn (enum0 l))).filter
      fun x => toLex x ≤ toLex (enum0 l) := by
  obtain ⟨k, h1, h2⟩ := init_succ l
  rw [mem_block_iff.mp h1]
  exact h2

/-- The order of the enumeration: first the block number, then the lexicographic order. -/
theorem enum0_lt {l l' : ℕ} (h : l < l') : bn (enum0 l) < bn (enum0 l') ∨
    (bn (enum0 l) = bn (enum0 l') ∧ toLex (enum0 l) ≤ toLex (enum0 l')) := by
  have hnot : enum0 l' ∉ init (l + 1) := by
    rw [init, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_range]
    omega
  rw [init_succ', Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
  have h1 : bn (enum0 l) ≤ bn (enum0 l') := by
    by_contra h'
    exact hnot.1 (bn_lt_iff.mp (not_le.mp h'))
  rcases h1.lt_or_eq with h1 | h1
  · exact .inl h1
  · exact .inr ⟨h1, (not_le.mp (hnot.2 (mem_block_iff.mpr h1.symm))).le⟩

/-! ## Coefficients and partial sums -/

private lemma integrable_mul_conj_charInf {f : (ℕ → UnitAddCircle) → ℂ}
    (hf : Integrable f haarInf) (y : ℕ →₀ ℤ) :
    Integrable (fun x => f x * conj (charInf y x)) haarInf :=
  hf.mul_bdd (c := ‖charInf y‖) (by fun_prop)
    (.of_forall fun x => by rw [RCLike.norm_conj]; exact (charInf y).norm_coe_le_norm x)

theorem norm_charInf_apply (y : ℕ →₀ ℤ) (x : ℕ → UnitAddCircle) : ‖charInf y x‖ = 1 := by
  simp only [charInf, ContinuousMap.coe_mk, norm_prod, AddCircle.fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

theorem fcoeff_sub {f g : (ℕ → UnitAddCircle) → ℂ} (hf : Integrable f haarInf)
    (hg : Integrable g haarInf) (y : ℕ →₀ ℤ) :
    fcoeff (fun x => f x - g x) y = fcoeff f y - fcoeff g y := by
  rw [fcoeff, fcoeff, fcoeff, ← integral_sub (integrable_mul_conj_charInf hf y)
    (integrable_mul_conj_charInf hg y)]
  exact integral_congr_ae (.of_forall fun x => sub_mul _ _ _)

theorem S_sub {f g : (ℕ → UnitAddCircle) → ℂ} (hf : Integrable f haarInf)
    (hg : Integrable g haarInf) (e : ℕ ≃ (ℕ →₀ ℤ)) (N : ℕ) (θ : ℕ → UnitAddCircle) :
    S e N (fun x => f x - g x) θ = S e N f θ - S e N g θ := by
  simp only [S, fcoeff_sub hf hg, sub_mul, Finset.sum_sub_distrib]

/-- `|\hat f(y)| ≤ ‖f‖_P`. -/
theorem enorm_fcoeff_le {P : ℝ} (hP : 1 ≤ P) {f : (ℕ → UnitAddCircle) → ℂ}
    (hf : AEStronglyMeasurable f haarInf) (y : ℕ →₀ ℤ) :
    ‖fcoeff f y‖ₑ ≤ nrm P haarInf fun θ => ‖f θ‖ₑ := by
  have h1 : ‖fcoeff f y‖ₑ ≤ ∫⁻ θ, ‖f θ‖ₑ ∂haarInf := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun θ => ?_))
    rw [eNorm_mul, ← ofReal_norm (conj (charInf y θ)), RCLike.norm_conj, norm_charInf_apply,
      ENNReal.ofReal_one, mul_one]
  refine h1.trans ?_
  have h2 := eLpNorm'_le_eLpNorm'_of_exponent_le (f := f) one_pos hP haarInf hf
  simpa only [eLpNorm'_eq_lintegral_eNorm, ENNReal.rpow_one, one_div, inv_one, nrm] using h2

theorem enorm_S_le {P : ℝ} (hP : 1 ≤ P) {f : (ℕ → UnitAddCircle) → ℂ}
    (hf : AEStronglyMeasurable f haarInf) (e : ℕ ≃ (ℕ →₀ ℤ)) (N : ℕ) (θ : ℕ → UnitAddCircle) :
    ‖S e N f θ‖ₑ ≤ N * nrm P haarInf fun θ => ‖f θ‖ₑ := by
  refine (eNorm_sum_le _ _).trans ?_
  calc ∑ l ∈ Finset.range N, ‖fcoeff f (e l) * charInf (e l) θ‖ₑ
      ≤ ∑ _l ∈ Finset.range N, nrm P haarInf fun θ => ‖f θ‖ₑ := Finset.sum_le_sum fun l _ => by
        rw [eNorm_mul, ← ofReal_norm (charInf (e l) θ), norm_charInf_apply, ENNReal.ofReal_one,
          mul_one]
        exact enorm_fcoeff_le hP hf _
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem continuous_S (e : ℕ ≃ (ℕ →₀ ℤ)) (N : ℕ) (f : (ℕ → UnitAddCircle) → ℂ) :
    Continuous (S e N f) :=
  continuous_finsetSum _ fun l _ => continuous_const.mul (charInf (e l)).continuous

/-- The polynomial on `𝕋^ℕ` coming from the polynomial `∑_{y ∈ T} a_y χ_y` on `𝕋^d`. -/
def lift {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (θ : ℕ → UnitAddCircle) : ℂ :=
  ∑ y ∈ T, a y * charN y (projT d θ)

theorem lift_eq {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (θ : ℕ → UnitAddCircle) :
    lift T a θ = ∑ y ∈ T, a y * charInf (emb d y) θ :=
  Finset.sum_congr rfl fun y _ => by rw [charInf_emb]

theorem continuous_lift {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    Continuous (lift T a) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul
    ((charN y).continuous.comp (continuous_projT d))

theorem fcoeff_lift {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (z : ℕ →₀ ℤ) :
    fcoeff (lift T a) z = ∑ y ∈ T, if emb d y = z then a y else 0 := by
  have e : ∀ x, lift T a x * conj (charInf z x) =
      ∑ y ∈ T, a y * (charInf (emb d y) x * conj (charInf z x)) := by
    intro x
    rw [lift_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
  have hi : ∀ y : Fin d → ℤ, Integrable
      (fun x => a y * (charInf (emb d y) x * conj (charInf z x))) haarInf := fun y => by
    have hc : Continuous fun x => a y * (charInf (emb d y) x * conj (charInf z x)) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [fcoeff]
  simp only [e]
  rw [integral_finsetSum _ fun y _ => hi y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_charInf_mul_conj]
  split_ifs <;> simp

/-- A partial sum of a polynomial is its truncation to the frequencies in `{y_1, …, y_N}`. -/
theorem S_lift [DecidableEq (ℕ →₀ ℤ)] {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    (e : ℕ ≃ (ℕ →₀ ℤ)) (N : ℕ) (θ : ℕ → UnitAddCircle) :
    S e N (lift T a) θ =
      ∑ y ∈ T with emb d y ∈ (Finset.range N).map e.toEmbedding, a y * charN y (projT d θ) := by
  have e1 : S e N (lift T a) θ =
      ∑ z ∈ (Finset.range N).map e.toEmbedding, fcoeff (lift T a) z * charInf z θ := by
    rw [Finset.sum_map]
    rfl
  rw [e1]
  simp only [fcoeff_lift, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq, charInf_emb]

/-! ## Blocks of a polynomial on `𝕋^d` -/

section Blocks

variable {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)

/-- The frequencies of the polynomial lying in the block `F_{k+1} ∖ F_k`. -/
def Blk (k : ℕ) : Finset (Fin d → ℤ) := by
  classical
  exact T.filter fun y => emb d y ∈ Gset (k + 1) \ Gset k

/-- `∑_{y ∈ T, y ∈ F_{k+1}} a_y χ_y` is `AA k`. -/
theorem AA_apply {k : ℕ} (hk : k < d) (t : Fin d → UnitAddCircle) :
    AA k (∑ y ∈ T, a y • charN y : C(Fin d → UnitAddCircle, ℂ)) t =
      ∑ y ∈ T, (if emb d y ∈ Gset (k + 1) then a y else 0) * charN y t := by
  classical
  rw [AA, mult_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  by_cases h : y ∈ FF k
  · rw [ite_eq_left ((emb_mem_Gset hk y).mpr h), ind, Set.indicator_of_mem h]
    simp
  · rw [ite_eq_right fun h' => h ((emb_mem_Gset hk y).mp h'), ind, Set.indicator_of_notMem h]
    simp

/-- The difference of block ends is the sum over the block. -/
theorem mdiff_AA {k : ℕ} (hk : k < d) (t : Fin d → UnitAddCircle) :
    mdiff (fun k (_ : Unit) =>
      AA k (∑ y ∈ T, a y • charN y : C(Fin d → UnitAddCircle, ℂ)) t) k () =
      ∑ y ∈ Blk T k, a y * charN y t := by
  classical
  rw [Blk, Finset.sum_filter]
  cases k with
  | zero =>
    simp only [mdiff, AA_apply T a hk]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h0 : Gset 0 = ∅ := rfl
    by_cases h : emb d y ∈ Gset (0 + 1) <;> simp [h, h0]
  | succ k =>
    simp only [mdiff, AA_apply T a hk, AA_apply T a (by omega : k < d)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsub := @Gset_subset_succ (k + 1) (emb d y)
    simp only [Finset.mem_sdiff]
    by_cases h1 : emb d y ∈ Gset (k + 1)
    · simp [h1, hsub h1]
    · simp [h1]

/-- **A partial sum inside the block `k = bn (enum0 l) < d`**: `S_{l+1} f = T_{F_k} f` plus the
lexicographic sum over the block, up to the last frequency `w`. -/
theorem S_enum0_block (l : ℕ) (hk : bn (enum0 l) < d) {w : Fin d → ℤ} (hw : emb d w = enum0 l)
    (θ : ℕ → UnitAddCircle) : S enum0 (l + 1) (lift T a) θ =
      (if bn (enum0 l) = 0 then 0 else
        AA (bn (enum0 l) - 1) (∑ y ∈ T, a y • charN y) (projT d θ)) +
        lexSum (Blk T (bn (enum0 l))) a (toLex w) (projT d θ) := by
  classical
  have hset := init_succ' l
  obtain ⟨k, hkdef⟩ : ∃ k, k = bn (enum0 l) := ⟨_, rfl⟩
  rw [← hkdef] at hset hk ⊢
  rw [S_lift]
  change ∑ y ∈ T with emb d y ∈ init (l + 1), a y * charN y (projT d θ) = _
  rw [hset]
  have e1 : (if k = 0 then 0 else AA (k - 1)
      (∑ y ∈ T, a y • charN y : C(Fin d → UnitAddCircle, ℂ)) (projT d θ)) =
      ∑ y ∈ T, (if emb d y ∈ Gset k then a y else 0) * charN y (projT d θ) := by
    cases k with
    | zero => simp [Gset]
    | succ k => rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, AA_apply T a (by omega)]
  rw [e1, lexSum, Blk, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hlex : toLex (emb d y) ≤ toLex (enum0 l) ↔ toLex y ≤ toLex w := by
    rw [← hw]
    exact toLex_emb_le_iff y w
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, hlex]
  by_cases h1 : emb d y ∈ Gset k
  · simp [h1]
  · by_cases h2 : emb d y ∈ Gset (k + 1) <;> by_cases h3 : toLex y ≤ toLex w <;>
      simp [h1, h2, h3]

/-- If the spectrum lies in `F_d`, then from block `d` on the partial sum is the whole
polynomial. -/
theorem S_enum0_full (hT : ∀ y ∈ T, emb d y ∈ Gset d) (l : ℕ) (hk : d ≤ bn (enum0 l))
    (θ : ℕ → UnitAddCircle) : S enum0 (l + 1) (lift T a) θ = lift T a θ := by
  classical
  rw [S_lift]
  change ∑ y ∈ T with emb d y ∈ init (l + 1), a y * charN y (projT d θ) = _
  rw [init_succ', Finset.filter_true_of_mem fun y hy =>
    Finset.mem_union_left _ (Gset_mono hk (hT y hy))]
  rfl

/-- **A partial sum of a polynomial in the enumeration `enum0`.** If the spectrum lies in `F_d`,
then every partial sum `S_{l+1}` is either the whole polynomial or, for some `k < d`, the sum of
`T_{F_k} f` and a lexicographic sum over block `k`. -/
theorem S_enum0_succ (hT : ∀ y ∈ T, emb d y ∈ Gset d) (l : ℕ) (θ : ℕ → UnitAddCircle) :
    S enum0 (l + 1) (lift T a) θ = lift T a θ ∨
    ∃ k < d, ∃ w : Lex (Fin d → ℤ), S enum0 (l + 1) (lift T a) θ =
      (if k = 0 then 0 else AA (k - 1) (∑ y ∈ T, a y • charN y) (projT d θ)) +
        lexSum (Blk T k) a w (projT d θ) := by
  rcases Nat.lt_or_ge (bn (enum0 l)) d with hk | hk
  · obtain ⟨w, hw⟩ := exists_emb_of_mem le_rfl (bn_lt_iff.mp hk)
    exact .inr ⟨_, hk, toLex w, S_enum0_block T a l hk hw θ⟩
  · exact .inl (S_enum0_full T a hT l hk θ)

end Blocks

/-! ## Passage to the limit -/

/-- A functional on sequences with the properties needed to pass from polynomials to `L^p`. -/
structure SeqNorm extends SeqFun where
  /-- Subadditivity. -/
  add_le : ∀ (I : Type) [LinearOrder I] (z w : I → ℂ),
    Q I (fun i => z i + w i) ≤ Q I z + Q I w
  /-- On a finite segment the value is controlled by the supremum of moduli. -/
  fin_le : ∀ M : ℕ, ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ (w : Fin M → ℂ) (B : ℝ≥0∞), (∀ i, ‖w i‖ₑ ≤ B) →
    Q (Fin M) w ≤ c * B
  /-- The value on `ℕ` is the supremum over initial segments. -/
  nat_le : ∀ z : ℕ → ℂ, Q ℕ z ≤ ⨆ M : ℕ, Q (Fin M) fun i => z i

/-- Every function in `L^p(𝕋^ℕ)` is a limit of polynomials with spectrum in some `F_d`. -/
theorem exists_approx {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) {f : (ℕ → UnitAddCircle) → ℂ}
    (hf : MemLp f p haarInf) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (d : ℕ) (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ), 1 ≤ d ∧
      (∀ y ∈ T, emb d y ∈ Gset d) ∧ eLpNorm (fun θ => f θ - lift T a θ) p haarInf < δ := by
  classical
  have hfact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hmem : hf.toLp f ∈ closure
      (Submodule.span ℂ (Set.range (charInfLp p)) : Set (Lp ℂ p haarInf)) := by
    have h : hf.toLp f ∈ (Submodule.span ℂ (Set.range (charInfLp p))).topologicalClosure := by
      rw [span_charInfLp_dense hp.ne]
      exact Submodule.mem_top
    exact h
  obtain ⟨g, hg, hfg⟩ := EMetric.mem_closure_iff.mp hmem δ hδ
  obtain ⟨b, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  -- a common `d`
  choose κ hκ using exists_mem_Gset
  let d := b.support.sup κ + 1
  have hd : ∀ z ∈ b.support, z ∈ Gset d := fun z hz =>
    Gset_mono ((Finset.le_sup (f := κ) hz).trans (Nat.le_succ _)) (hκ z)
  have hrange : ∀ z ∈ b.support, z ∈ Set.range (emb d) := fun z hz =>
    exists_emb_of_mem le_rfl (hd z hz)
  let T : Finset (Fin d → ℤ) := b.support.preimage (emb d) (emb d).injective.injOn
  refine ⟨d, T, fun y => b (emb d y), Nat.succ_pos _, fun y hy =>
    hd _ (Finset.mem_preimage.mp hy), ?_⟩
  have e1 : ∀ θ, lift T (fun y => b (emb d y)) θ = ∑ z ∈ b.support, b z * charInf z θ := by
    intro θ
    rw [lift_eq]
    exact Finset.sum_preimage (emb d) b.support (emb d).injective.injOn
      (fun z => b z * charInf z θ) fun z hz hz' => absurd (hrange z hz) hz'
  have e2 : (b.sum fun z c => c • charInfLp p z) =ᵐ[haarInf]
      lift T fun y => b (emb d y) := by
    have h1 : (b.sum fun z c => c • charInfLp p z) =
        ContinuousMap.toLp p haarInf ℂ (∑ z ∈ b.support, b z • charInf z) := by
      simp only [Finsupp.sum, map_sum, map_smul, charInfLp]
    rw [h1]
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) haarInf
      (∑ z ∈ b.support, b z • charInf z)] with θ hθ
    rw [hθ, e1]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Lp.edist_def] at hfg
  refine lt_of_le_of_lt (le_of_eq (eLpNorm_congr_ae ?_)) hfg
  filter_upwards [hf.coeFn_toLp, e2] with θ h1 h2
  rw [Pi.sub_apply, h1, h2]

theorem memLp_lift {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (p : ℝ≥0∞) :
    MemLp (lift T a) p haarInf :=
  MemLp.of_bound (continuous_lift T a).aestronglyMeasurable
    ‖(⟨_, continuous_lift T a⟩ : C(ℕ → UnitAddCircle, ℂ))‖
    (.of_forall fun θ => ContinuousMap.norm_coe_le_norm ⟨_, continuous_lift T a⟩ θ)

/-- **Passage to the limit**: an estimate for polynomials with spectrum in `F_d`, uniform in `d`,
extends to all `f ∈ L^p(𝕋^ℕ)` with the same constant. (The paper uses the conditional expectation on
the first `d` coordinates; here we use density of polynomials and finite segments of sums.) -/
theorem SeqNorm.extend (F : SeqNorm) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) (e : ℕ ≃ (ℕ →₀ ℤ))
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ {d : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ), 1 ≤ d →
      (∀ y ∈ T, emb d y ∈ Gset d) →
      nrm p.toReal haarInf (fun θ => F.Q ℕ fun N => S e N (lift T a) θ) ≤
        C * nrm p.toReal haarInf fun θ => ‖lift T a θ‖ₑ)
    {f : (ℕ → UnitAddCircle) → ℂ} (hf : MemLp f p haarInf) :
    nrm p.toReal haarInf (fun θ => F.Q ℕ fun N => S e N f θ) ≤
      C * nrm p.toReal haarInf fun θ => ‖f θ‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  have hfi : Integrable f haarInf := hf.integrable hp1.le
  have hm : ∀ M : ℕ, Measurable fun θ => F.Q (Fin M) fun i : Fin M => S e i f θ := fun M =>
    F.meas _ _ _ fun i => (continuous_S e i f).measurable
  -- step 1: a finite segment
  have hfin : ∀ M : ℕ, nrm p.toReal haarInf (fun θ => F.Q (Fin M) fun i : Fin M => S e i f θ) ≤
      C * nrm p.toReal haarInf fun θ => ‖f θ‖ₑ := by
    intro M
    obtain ⟨c, hc, hcQ⟩ := F.fin_le M
    have hbound : ∀ δ : ℝ≥0∞, 0 < δ → nrm p.toReal haarInf
        (fun θ => F.Q (Fin M) fun i : Fin M => S e i f θ) ≤
        C * nrm p.toReal haarInf (fun θ => ‖f θ‖ₑ) + (C + c * M) * δ := by
      intro δ hδ
      obtain ⟨d, T, a, hd, hT, hfg⟩ := exists_approx hp1 hp hf hδ
      have hgL := memLp_lift T a p
      have hgi : Integrable (lift T a) haarInf := hgL.integrable hp1.le
      have hum : AEStronglyMeasurable (fun θ => f θ - lift T a θ) haarInf :=
        hf.aestronglyMeasurable.sub hgL.aestronglyMeasurable
      rw [eLpNorm_eq_nrm hp0 hp.ne hum] at hfg
      -- decomposition `S_N f = S_N g + S_N (f - g)`
      have h1 : ∀ θ, (F.Q (Fin M) fun i : Fin M => S e i f θ) ≤
          (F.Q ℕ fun N => S e N (lift T a) θ) + c * (M * δ) := by
        intro θ
        have e1 : (fun i : Fin M => S e i f θ) = fun i : Fin M =>
            S e i (lift T a) θ + S e i (fun x => f x - lift T a x) θ := by
          funext i
          rw [S_sub hfi hgi]
          ring
        rw [e1]
        refine (F.add_le _ _ _).trans (add_le_add ?_ (hcQ _ _ fun i => ?_))
        · exact F.comp_le (Fin M) ℕ (fun i => (i : ℕ)) (fun i j hij => hij)
            fun N => S e N (lift T a) θ
        · refine (enorm_S_le hP1 hum e i θ).trans (mul_le_mul' ?_ hfg.le)
          exact_mod_cast i.isLt.le
      have h2 : nrm p.toReal haarInf (fun θ => ‖lift T a θ‖ₑ) ≤
          nrm p.toReal haarInf (fun θ => ‖f θ‖ₑ) + δ := by
        calc _ ≤ nrm p.toReal haarInf (fun θ => ‖f θ‖ₑ + ‖f θ - lift T a θ‖ₑ) := by
              refine nrm_mono hP0.le (.of_forall fun θ => ?_)
              have e2 : lift T a θ = f θ - (f θ - lift T a θ) := by ring
              nth_rewrite 1 [e2]
              exact eNorm_sub_le
          _ ≤ _ := nrm_add_le hP1 hf.aestronglyMeasurable.eNorm hum.eNorm
          _ ≤ _ := add_le_add le_rfl hfg.le
      have hmQ : Measurable fun θ => F.Q ℕ fun N => S e N (lift T a) θ :=
        F.meas _ _ _ fun N => (continuous_S e N _).measurable
      have hconst : nrm p.toReal haarInf (fun _ => c * (M * δ)) = c * (M * δ) := by
        rw [nrm, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
          mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
      calc _ ≤ _ := nrm_mono hP0.le (.of_forall h1)
        _ ≤ _ := nrm_add_le hP1 hmQ.aemeasurable aemeasurable_const
        _ ≤ C * (nrm p.toReal haarInf (fun θ => ‖f θ‖ₑ) + δ) + c * (M * δ) :=
            add_le_add ((h T a hd hT).trans (mul_le_mul' le_rfl h2)) hconst.le
        _ = _ := by ring
    -- `δ → 0`
    have hK : C + c * M ≠ ∞ := by finiteness
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hδ : (0 : ℝ≥0∞) < ε / (C + c * M + 1) :=
      ENNReal.div_pos (by exact_mod_cast hε.ne') (by finiteness)
    refine (hbound _ hδ).trans (add_le_add le_rfl ?_)
    calc (C + c * M) * (ε / (C + c * M + 1)) ≤ (C + c * M + 1) * (ε / (C + c * M + 1)) :=
          mul_le_mul' le_self_add le_rfl
      _ = ε := ENNReal.mul_div_cancel (by simp) (by finiteness)
  -- step 2: monotone convergence
  have hmono : Monotone fun (M : ℕ) θ => (F.Q (Fin M) fun i : Fin M => S e i f θ) := by
    intro M M' hM θ
    exact F.comp_le (Fin M) (Fin M') (Fin.castLE hM) (fun i j hij => hij)
      fun i : Fin M' => S e i f θ
  have h1 : ∫⁻ θ, (F.Q ℕ fun N => S e N f θ) ^ p.toReal ∂haarInf ≤
      ⨆ M : ℕ, ∫⁻ θ, (F.Q (Fin M) fun i : Fin M => S e i f θ) ^ p.toReal ∂haarInf := by
    rw [← lintegral_iSup (fun M => (hm M).pow_const _)
      fun M M' hM θ => ENNReal.rpow_le_rpow (hmono hM θ) hP0.le]
    refine lintegral_mono fun θ => ?_
    refine (ENNReal.rpow_le_rpow (F.nat_le _) hP0.le).trans (le_of_eq ?_)
    exact (ENNReal.orderIsoRpow p.toReal hP0).map_iSup _
  have h2 : ∀ M : ℕ, ∫⁻ θ, (F.Q (Fin M) fun i : Fin M => S e i f θ) ^ p.toReal ∂haarInf ≤
      (C * nrm p.toReal haarInf fun θ => ‖f θ‖ₑ) ^ p.toReal := by
    intro M
    rw [← nrm_rpow hP0]
    exact ENNReal.rpow_le_rpow (hfin M) hP0.le
  calc nrm p.toReal haarInf (fun θ => F.Q ℕ fun N => S e N f θ)
      ≤ ((C * nrm p.toReal haarInf fun θ => ‖f θ‖ₑ) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (h1.trans (iSup_le h2)) (by positivity)
    _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne', ENNReal.rpow_one]

/-- The norm on `𝕋^ℕ` of a function depending on the first `d` coordinates. -/
theorem nrm_comp_projT {d : ℕ} (P : ℝ) {G : (Fin d → UnitAddCircle) → ℝ≥0∞} (hG : Measurable G) :
    nrm P haarInf (fun θ => G (projT d θ)) = nrm P (haarN d) G := by
  rw [nrm, nrm, ← (measurePreserving_projT d).lintegral_comp (hG.pow_const P)]

end TorusMaximal
