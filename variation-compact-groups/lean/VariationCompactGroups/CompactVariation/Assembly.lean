import VariationCompactGroups.CompactVariation.Sets
import VariationCompactGroups.TorusVariation.Sufficiency

/-!
# Positive part: assembly

Reference: `variation-compact-groups.tex`, "Proof of Theorems A(i) and B(i)" (the non-torsion
case) and Part III, Lemma T, inequality (T.1).

* `blk u`: the block number, `u ∈ F (blk u + 1) \ F (blk u)`;
* `rkU u`: the number of `u` in the order "first by block, within a block by `keyU`";
* `rdzen`: the variation of the initial sums in this order is bounded uniformly in `d`.

`rdzen` is a CONDITIONAL theorem. It takes as hypotheses `LexModel` and (for given `p, r`) the
estimates of `CompactVariation.BlockEnds`: `konce` (variation of the projections onto `F_k`) and
`bloki_unimod` (blocks with coefficients of modulus at most `1`).

Difference from the paper: the blocks `g_1, …, g_d` of (T.1) are not treated separately with
random signs. Instead they receive an additional frequency `k` on the circle, `LexModel` is
applied once on `𝕋^{d+1} × (ℤ/d!)^d`, and the variations inside the blocks are glued by
`TorusVariation.paste`.
-/

open MeasureTheory
open scoped ENNReal Nat

noncomputable section

namespace CompactVariation

/-! ## Block number -/

open Classical in
/-- The block number: the unique `k` with `u ∈ F (k + 1) \ F k`. -/
def blk (u : U) : ℕ := Nat.find (F_cover u) - 1

theorem blk_lt_iff {u : U} {k : ℕ} : blk u < k ↔ u ∈ F k := by
  classical
  have h0 : ∀ n, u ∈ F n → 0 < n := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [F_zero] at hn
      exact absurd hn (Finset.notMem_empty _)
    · exact h
  obtain ⟨n, hn, hmem, hmin⟩ : ∃ n, blk u = n - 1 ∧ u ∈ F n ∧ ∀ j, u ∈ F j → n ≤ j :=
    ⟨_, rfl, Nat.find_spec (F_cover u), fun j hj => Nat.find_min' (F_cover u) hj⟩
  have hn0 := h0 n hmem
  constructor
  · intro h
    exact F_mono (show n ≤ k by omega) hmem
  · intro h
    have := hmin k h
    omega

theorem mem_F_blk (u : U) : u ∈ F (blk u + 1) := blk_lt_iff.1 (Nat.lt_succ_self _)

theorem notMem_F_blk (u : U) : u ∉ F (blk u) := fun h => lt_irrefl _ (blk_lt_iff.2 h)

/-! ## The order -/

open Classical in
/-- The number of the element `u` in the order: first by block, within a block by `keyU`. -/
def rkU (u : U) : ℕ :=
  (F (blk u)).card + ((F (blk u + 1) \ F (blk u)).filter fun v => keyU v < keyU u).card

theorem card_le_rkU (u : U) : (F (blk u)).card ≤ rkU u := Nat.le_add_right _ _

theorem rkU_lt_card_succ (u : U) : rkU u < (F (blk u + 1)).card := by
  classical
  have hsub : F (blk u) ⊆ F (blk u + 1) := F_mono (Nat.le_succ _)
  have h2 := Finset.card_sdiff_add_card_eq_card hsub
  have h1 : ((F (blk u + 1) \ F (blk u)).filter fun v => keyU v < keyU u).card <
      (F (blk u + 1) \ F (blk u)).card :=
    Finset.card_lt_card (Finset.filter_ssubset.2
      ⟨u, Finset.mem_sdiff.2 ⟨mem_F_blk u, notMem_F_blk u⟩, lt_irrefl _⟩)
  refine lt_of_lt_of_eq (Nat.add_lt_add_left ?_ _) ((Nat.add_comm _ _).trans h2)
  convert h1

/-- The first `card (F k)` numbers are exactly `F k`. -/
theorem rkU_lt_card_iff (u : U) (k : ℕ) : rkU u < (F k).card ↔ u ∈ F k := by
  rw [← blk_lt_iff]
  constructor
  · intro h
    by_contra h'
    exact absurd h (not_lt.2 ((Finset.card_le_card (F_mono (not_lt.1 h'))).trans (card_le_rkU u)))
  · intro h
    exact (rkU_lt_card_succ u).trans_le (Finset.card_le_card (F_mono h))

private theorem rkU_lt_of_block {u v : U}
    (h : blk u < blk v ∨ (blk u = blk v ∧ keyU u < keyU v)) : rkU u < rkU v := by
  classical
  rcases h with h | ⟨h, hk⟩
  · exact (rkU_lt_card_succ u).trans_le ((Finset.card_le_card (F_mono h)).trans (card_le_rkU v))
  · unfold rkU
    rw [← h]
    refine Nat.add_lt_add_left (Finset.card_lt_card ?_) _
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨u, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans hk⟩
    · rw [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨⟨mem_F_blk u, notMem_F_blk u⟩, hk⟩
    · rw [Finset.mem_filter]
      exact fun h' => lt_irrefl _ h'.2

theorem rkU_lt_iff_block (u v : U) :
    rkU u < rkU v ↔ blk u < blk v ∨ (blk u = blk v ∧ keyU u < keyU v) := by
  refine ⟨fun h => ?_, rkU_lt_of_block⟩
  rcases lt_trichotomy (blk u) (blk v) with hb | hb | hb
  · exact Or.inl hb
  · rcases lt_trichotomy (keyU u) (keyU v) with hk | hk | hk
    · exact Or.inr ⟨hb, hk⟩
    · rw [keyU_injective hk] at h
      exact absurd h (lt_irrefl _)
    · exact absurd h (not_lt.2 (rkU_lt_of_block (Or.inr ⟨hb.symm, hk⟩)).le)
  · exact absurd h (not_lt.2 (rkU_lt_of_block (Or.inl hb)).le)

theorem rkU_injective : Function.Injective rkU := by
  intro u v h
  have h1 : ¬ (blk u < blk v ∨ (blk u = blk v ∧ keyU u < keyU v)) := fun h' =>
    (rkU_lt_of_block h').ne h
  have h2 : ¬ (blk v < blk u ∨ (blk v = blk u ∧ keyU v < keyU u)) := fun h' =>
    (rkU_lt_of_block h').ne h.symm
  have hb : blk u = blk v :=
    le_antisymm (not_lt.1 fun h' => h2 (Or.inl h')) (not_lt.1 fun h' => h1 (Or.inl h'))
  exact keyU_injective (le_antisymm (not_lt.1 fun h' => h2 (Or.inr ⟨hb.symm, h'⟩))
    (not_lt.1 fun h' => h1 (Or.inr ⟨hb, h'⟩)))

/-! ## Extended frequencies: an additional coordinate with the block number -/

/-- `(y, w) ↦ ((blk, y), w)`, a frequency on `𝕋^{d+1} × (ℤ/d!)^d`. -/
def extY (d : ℕ) : Md d ↪ (Fin (d + 1) → ℤ) × (Fin d → ZMod (d !)) where
  toFun y := (Fin.cons (blk (emb d y) : ℤ) y.1, y.2)
  inj' y z h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext (funext fun i => ?_) h2
    simpa using congrFun h1 i.succ

theorem extY_apply (d : ℕ) (y : Md d) :
    extY d y = (Fin.cons (blk (emb d y) : ℤ) y.1, y.2) := rfl

private theorem codeZ_extY_lt {d : ℕ} {y z : Md d}
    (h : blk (emb d y) < blk (emb d z) ∨ (blk (emb d y) = blk (emb d z) ∧ codeZ y < codeZ z)) :
    codeZ (extY d y) < codeZ (extY d z) := by
  unfold codeZ
  rw [lex_lt_iff]
  simp only [extY_apply]
  rcases h with h | ⟨h, hc⟩
  · refine ⟨Fin.castAdd d (0 : Fin (d + 1)), fun j hj => ?_, ?_⟩
    · exact absurd (Fin.lt_def.1 hj) (by simp)
    · rw [Fin.append_left, Fin.append_left, Fin.cons_zero, Fin.cons_zero]
      exact_mod_cast h
  · unfold codeZ at hc
    rw [lex_lt_iff] at hc
    obtain ⟨i, hi, hlt⟩ := hc
    induction i using Fin.addCases with
    | left i =>
      refine ⟨Fin.castAdd d i.succ, fun j hj => ?_, ?_⟩
      · induction j using Fin.addCases with
        | left j =>
          rw [Fin.append_left, Fin.append_left]
          induction j using Fin.cases with
          | zero => rw [Fin.cons_zero, Fin.cons_zero, h]
          | succ j =>
            have h1 := hi (Fin.castAdd d j) (by
              rw [Fin.lt_def] at hj ⊢
              simpa using hj)
            rw [Fin.append_left, Fin.append_left] at h1
            rw [Fin.cons_succ, Fin.cons_succ, h1]
        | right j =>
          rw [Fin.lt_def] at hj
          simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_succ] at hj
          omega
      · rw [Fin.append_left] at hlt
        rw [Fin.append_left] at hlt
        rw [Fin.append_left, Fin.append_left, Fin.cons_succ, Fin.cons_succ]
        exact hlt
    | right i =>
      refine ⟨Fin.natAdd (d + 1) i, fun j hj => ?_, ?_⟩
      · induction j using Fin.addCases with
        | left j =>
          rw [Fin.append_left, Fin.append_left]
          induction j using Fin.cases with
          | zero => rw [Fin.cons_zero, Fin.cons_zero, h]
          | succ j =>
            have h1 := hi (Fin.castAdd d j) (by
              rw [Fin.lt_def]
              simp only [Fin.val_castAdd, Fin.val_natAdd]
              omega)
            rw [Fin.append_left, Fin.append_left] at h1
            rw [Fin.cons_succ, Fin.cons_succ, h1]
        | right j =>
          have h1 := hi (Fin.natAdd d j) (by
            rw [Fin.lt_def] at hj ⊢
            simp only [Fin.val_natAdd] at hj ⊢
            omega)
          rw [Fin.append_right, Fin.append_right] at h1
          rw [Fin.append_right, Fin.append_right]
          exact h1
      · rw [Fin.append_right] at hlt
        rw [Fin.append_right] at hlt
        rw [Fin.append_right, Fin.append_right]
        exact hlt

/-- The order `rkU` on the model is the lexicographic order of the extended frequencies. -/
theorem rkU_emb_le_iff (d : ℕ) (y z : Md d) :
    rkU (emb d y) ≤ rkU (emb d z) ↔ codeZ (extY d y) ≤ codeZ (extY d z) := by
  have key : ∀ y z : Md d, rkU (emb d y) < rkU (emb d z) →
      codeZ (extY d y) < codeZ (extY d z) := by
    intro y z h
    rw [rkU_lt_iff_block] at h
    refine codeZ_extY_lt (h.imp_right fun ⟨hb, hk⟩ => ⟨hb, ?_⟩)
    exact not_le.1 fun h' => not_le.2 hk ((keyU_emb_le d z y).2 h')
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (key y z h).le
    · rw [emb_injective d (rkU_injective h)]
  · intro h
    by_contra h'
    exact absurd h (not_le.2 (key z y (not_le.1 h')))

theorem charM_extY (d : ℕ) (y : Md d) (t : UnitAddCircle) (x : Xd d) :
    GroupBasis.charM (d + 1) (fun _ : Fin d => d !) (extY d y) (Fin.cons t x.1, x.2) =
      AddCircle.fourier (blk (emb d y) : ℤ) t * χd d y x := by
  change TorusBasis.charN (Fin.cons (blk (emb d y) : ℤ) y.1 : Fin (d + 1) → ℤ)
      (Fin.cons t x.1 : Fin (d + 1) → UnitAddCircle) * GroupBasis.charF (fun _ : Fin d => d !) y.2 x.2 =
    AddCircle.fourier (blk (emb d y) : ℤ) t *
      (TorusBasis.charN y.1 x.1 * GroupBasis.charF (fun _ : Fin d => d !) y.2 x.2)
  rw [TorusVariation.charN_cons, mul_assoc]

/-- Reindexing a polynomial along an embedding. -/
theorem pol_map {I J X : Type*} (χ : J → X → ℂ) (e : I ↪ J) (T : Finset I) (a : J → ℂ)
    (E : Set J) (x : X) :
    pol χ (T.map e) a E x = pol (fun i => χ (e i)) T (fun i => a (e i)) (e ⁻¹' E) x := by
  unfold pol
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by
    classical
    rfl

private theorem tail_extY {d : ℕ} (a : Md d → ℂ) (y : Md d) :
    a (Fin.tail (extY d y).1, (extY d y).2) = a y := by
  rw [extY_apply]
  dsimp only
  rw [Fin.tail_cons]

/-! ## Block number of a partial sum -/

/-- The number of full blocks among the first `N` numbers, truncated at `d`. -/
private def kap (d N : ℕ) : ℕ := Nat.findGreatest (fun k => (F k).card ≤ N) d

private theorem kap_mono (d : ℕ) : Monotone (kap d) := fun _ _ h =>
  Nat.findGreatest_mono_left (fun _ hk => le_trans hk h) d

private theorem kap_le (d N : ℕ) : kap d N ≤ d := Nat.findGreatest_le d

private theorem card_kap_le (d N : ℕ) : (F (kap d N)).card ≤ N :=
  Nat.findGreatest_spec (P := fun k => (F k).card ≤ N) (Nat.zero_le d) (by simp [F_zero])

private theorem lt_card_of_kap_lt {d N : ℕ} (h : kap d N < d) : N < (F (kap d N + 1)).card :=
  not_le.1 (Nat.findGreatest_is_greatest (P := fun k => (F k).card ≤ N) (Nat.lt_succ_self _) h)

/-! ## The pointwise estimate -/

/-- **Gluing.** The partial sums in the order `rkU` are controlled by the projections onto `F_k`
and by the lexicographic sums of the polynomial with the additional frequency, at any point `t`
of the circle. -/
theorem rVar_rkU_le {r : ℝ} (hr : 1 ≤ r) (d : ℕ) (T : Finset (Md d)) (a : Md d → ℂ)
    (hT : ∀ y ∈ T, emb d y ∈ F d) (t : UnitAddCircle) (x : Xd d) :
    TorusVariation.rVar r (fun N : ℕ => pol (χd d) T a {y | rkU (emb d y) < N} x) ≤
      TorusVariation.rVar r (fun k : Fin (d + 1) => pol (χd d) T a {y | emb d y ∈ F k} x) +
        3 * TorusVariation.rVar r fun W : Lex (Fin (d + 1 + d) → ℤ) =>
          pol (GroupBasis.charM (d + 1) fun _ : Fin d => d !) (T.map (extY d))
            (fun Y => a (Fin.tail Y.1, Y.2)) {Y | codeZ Y ≤ W} (Fin.cons t x.1, x.2) := by
  classical
  have hr0 : 0 < r := by linarith
  have hblk : ∀ y ∈ T, blk (emb d y) < d := fun y hy => blk_lt_iff.2 (hT y hy)
  have hlow : ∀ N, ∀ y : Md d, blk (emb d y) < kap d N → rkU (emb d y) < N := by
    intro N y h
    exact (rkU_lt_card_succ _).trans_le
      ((Finset.card_le_card (F_mono h)).trans (card_kap_le d N))
  have hhigh : ∀ N, ∀ y ∈ T, kap d N < blk (emb d y) → ¬ rkU (emb d y) < N := by
    intro N y hy h h'
    have h1 := lt_card_of_kap_lt (h.trans (hblk y hy))
    have h2 := Finset.card_le_card (F_mono (show kap d N + 1 ≤ blk (emb d y) by omega))
    have h3 := card_le_rkU (emb d y)
    omega
  let α : ℕ → ℂ := fun k => pol (χd d) T a {y | emb d y ∈ F (min k d)} x
  let β : ℕ → ℂ := fun N =>
    pol (χd d) T a {y | blk (emb d y) = kap d N ∧ rkU (emb d y) < N} x
  let Z : ℕ → ℂ := fun N =>
    pol (fun y X => GroupBasis.charM (d + 1) (fun _ : Fin d => d !) (extY d y) X) T a
      {y | rkU (emb d y) + 1 ≤ N} (Fin.cons t x.1, x.2)
  have hZval : ∀ N, Z N = ∑ y ∈ T, {y : Md d | rkU (emb d y) < N}.indicator a y *
      (AddCircle.fourier (blk (emb d y) : ℤ) t * χd d y x) := fun N =>
    Finset.sum_congr rfl fun y _ =>
      congrArg ({y : Md d | rkU (emb d y) < N}.indicator a y * ·) (charM_extY d y t x)
  have hsum : ∀ N, pol (χd d) T a {y | rkU (emb d y) < N} x = α (kap d N) + β N := by
    intro N
    simp only [α, β, pol, min_eq_left (kap_le d N)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← add_mul]
    congr 1
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← blk_lt_iff]
    rcases lt_trichotomy (blk (emb d y)) (kap d N) with h | h | h
    · have h1 := hlow N y h
      have h2 : ¬ blk (emb d y) = kap d N := h.ne
      simp [h, h1, h2]
    · have h1 : ¬ blk (emb d y) < kap d N := h.not_lt
      simp [h]
    · have h1 := hhigh N y hy h
      have h2 : ¬ blk (emb d y) < kap d N := by omega
      simp [h1, h2]
  have hZ : ∀ N, Z N - Z (F (kap d N)).card =
      AddCircle.fourier (kap d N : ℤ) t * β N := by
    intro N
    rw [hZval, hZval]
    simp only [β, pol]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hc : (rkU (emb d y) < (F (kap d N)).card) ↔ blk (emb d y) < kap d N :=
      (rkU_lt_card_iff _ _).trans blk_lt_iff.symm
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hc]
    rcases lt_trichotomy (blk (emb d y)) (kap d N) with h | h | h
    · have h1 := hlow N y h
      have h2 : ¬ blk (emb d y) = kap d N := h.ne
      simp [h, h1, h2]
    · have h1 : ¬ blk (emb d y) < kap d N := h.not_lt
      by_cases h2 : rkU (emb d y) < N
      · simp only [h, h2, lt_irrefl, and_self, ite_true, ite_false, zero_mul, sub_zero]
        ring
      · simp [h, h2]
    · have h1 := hhigh N y hy h
      have h2 : ¬ blk (emb d y) < kap d N := by omega
      simp [h1, h2]
  have hunit : ∀ (k : ℤ) (z : ℂ), ‖AddCircle.fourier k t * z‖ₑ = ‖z‖ₑ := by
    intro k z
    rw [eNorm_mul, ← ofReal_norm (AddCircle.fourier k t), AddCircle.fourier_apply,
      Circle.norm_coe, ENNReal.ofReal_one, one_mul]
  have h1 := TorusVariation.paste hr (kap_mono d) α β Z (fun N => N) (fun k => (F k).card) monotone_id
    (card_kap_le d)
    (fun N M h => by
      have h1 := lt_card_of_kap_lt (h.trans_le (kap_le d M))
      exact h1.le.trans (Finset.card_le_card (F_mono h)))
    (fun N => by rw [hZ, hunit])
    (fun N M h => by
      have e : Z M - Z N = AddCircle.fourier (kap d N : ℤ) t * (β M - β N) := by
        have eM := hZ M
        rw [← h] at eM
        rw [mul_sub, ← eM, ← hZ N]
        ring
      rw [e, hunit])
  have e1 : (fun N : ℕ => pol (χd d) T a {y | rkU (emb d y) < N} x) =
      fun N => α (kap d N) + β N := funext hsum
  rw [e1]
  refine h1.trans (add_le_add ?_ (mul_le_mul' le_rfl ?_))
  · have hmono : Monotone fun k : ℕ => (⟨min k d, by omega⟩ : Fin (d + 1)) := fun i j hij => by
      rw [Fin.mk_le_mk]
      omega
    exact TorusVariation.rVar_comp_le hr0 hmono
      fun k : Fin (d + 1) => pol (χd d) T a {y | emb d y ∈ F k} x
  · obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Lex (Fin (d + 1 + d) → ℤ), w₀ = toLex fun _ => -1 := ⟨_, rfl⟩
    have h₀ : ∀ y ∈ T, w₀ < codeZ (extY d y) := by
      intro y _
      rw [hw₀]
      unfold codeZ
      rw [lex_lt_iff]
      refine ⟨Fin.castAdd d (0 : Fin (d + 1)), fun j hj => absurd (Fin.lt_def.1 hj) (by simp), ?_⟩
      rw [Fin.append_left, extY_apply]
      dsimp only
      rw [Fin.cons_zero]
      omega
    have horder : ∀ y ∈ T, ∀ z ∈ T, (rkU (emb d y) + 1 ≤ rkU (emb d z) + 1 ↔
        codeZ (extY d y) ≤ codeZ (extY d z)) := fun y _ z _ =>
      Nat.add_le_add_iff_right.trans (rkU_emb_le_iff d y z)
    refine (rVar_key_le hr0 (fun y X => GroupBasis.charM (d + 1) (fun _ : Fin d => d !) (extY d y) X)
      T a (fun y => rkU (emb d y) + 1) (fun y => codeZ (extY d y)) horder w₀ h₀
      (Fin.cons t x.1, x.2)).trans (le_of_eq ?_)
    refine congrArg (TorusVariation.rVar r) (funext fun W => ?_)
    rw [pol_map]
    simp only [tail_extY]
    rfl

/-! ## Measurability and Fubini -/

private theorem measurable_polM {n c b : ℕ} [NeZero b]
    (T : Finset ((Fin n → ℤ) × (Fin c → ZMod b))) (a : (Fin n → ℤ) × (Fin c → ZMod b) → ℂ)
    (E : Set ((Fin n → ℤ) × (Fin c → ZMod b))) :
    Measurable (pol (GroupBasis.charM n fun _ : Fin c => b) T a E) := by
  have hchar : ∀ y, Measurable (GroupBasis.charM n (fun _ : Fin c => b) y) := fun y =>
    ((TorusBasis.charN y.1).continuous.measurable.comp measurable_fst).mul
      ((Measurable.of_discrete (f := GroupBasis.charF (fun _ : Fin c => b) y.2)).comp measurable_snd)
  exact Finset.measurable_fun_sum _ fun y _ => (hchar y).const_mul _

private theorem measurable_consX (d : ℕ) {c b : ℕ} :
    Measurable fun q : UnitAddCircle × ((Fin d → UnitAddCircle) × (Fin c → ZMod b)) =>
      ((Fin.cons q.1 q.2.1 : Fin (d + 1) → UnitAddCircle), q.2.2) :=
  (TorusVariation.measurable_cons.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd)

/-- Fubini for `𝕋^{d+1} × Φ = 𝕋 × (𝕋^d × Φ)`. -/
private theorem lintegral_muM_cons (d : ℕ) {c b : ℕ} [NeZero b]
    {G : (Fin (d + 1) → UnitAddCircle) × (Fin c → ZMod b) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ X, G X ∂GroupBasis.muM (d + 1) (fun _ : Fin c => b) =
      ∫⁻ t, ∫⁻ x, G (Fin.cons t x.1, x.2) ∂GroupBasis.muM d (fun _ : Fin c => b)
        ∂AddCircle.haarAddCircle := by
  unfold GroupBasis.muM
  rw [lintegral_prod _ hG.aemeasurable, TorusVariation.lintegral_cons hG.lintegral_prod_right']
  refine lintegral_congr fun t => ?_
  have hm : Measurable fun x : (Fin d → UnitAddCircle) × (Fin c → ZMod b) =>
      G (Fin.cons t x.1, x.2) :=
    hG.comp ((measurable_consX d).comp (measurable_const.prodMk measurable_id))
  rw [lintegral_prod _ hm.aemeasurable]

/-! ## The core estimate -/

/-- **The core of Theorems A(i) and B(i)**: in the order `rkU` the variation of the initial sums
of polynomials on the models `Md d` with spectrum in `F_d` is bounded with a constant independent
of `d`. CONDITIONAL on `LexModel` and on the estimates `konce` and `bloki_unimod` of
`CompactVariation.BlockEnds` (for given `p, r`). -/
theorem rdzen (hLex : LexModel) {p : ℝ≥0∞} {r : ℝ} (h : Admissible p r)
    (hkonce : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ),
      TorusMaximal.nrm p.toReal (μd d) (fun x => TorusVariation.rVar r fun k : Fin (d + 1) =>
          pol (χd d) T a {y | emb d y ∈ F k} x) ≤
        C * TorusMaximal.nrm p.toReal (μd d) fun x => ‖pol (χd d) T a Set.univ x‖ₑ)
    (hbloki : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ),
      ∀ c : ℕ → ℂ, (∀ k, ‖c k‖ ≤ 1) →
      TorusMaximal.nrm p.toReal (μd d) (fun x => ‖∑ k ∈ Finset.range d,
          c k * pol (χd d) T a {y | emb d y ∈ F (k + 1) \ F k} x‖ₑ) ≤
        C * TorusMaximal.nrm p.toReal (μd d) fun x => ‖pol (χd d) T a Set.univ x‖ₑ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ),
      (∀ y ∈ T, emb d y ∈ F d) →
      TorusMaximal.nrm p.toReal (μd d) (fun x => TorusVariation.rVar r fun N : ℕ =>
          pol (χd d) T a {y | rkU (emb d y) < N} x) ≤
        C * TorusMaximal.nrm p.toReal (μd d) fun x => ‖pol (χd d) T a Set.univ x‖ₑ := by
  have hp1 := h.1
  have hp := h.2.1
  have hr2 : 2 < r := (max_lt_iff.1 h.2.2).1
  have hr1 : 1 ≤ r := by linarith
  have hP1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp.ne hp1.le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := hkonce
  obtain ⟨C₂, hC₂, h2⟩ := hbloki
  obtain ⟨C₃, hC₃, h3⟩ := hLex p r h
  refine ⟨C₁ + 3 * (C₃ * C₂), by finiteness, fun d hd T a hT => ?_⟩
  obtain ⟨Nf, hNf⟩ : ∃ Nf, Nf = TorusMaximal.nrm p.toReal (μd d)
      (fun x => ‖pol (χd d) T a Set.univ x‖ₑ) := ⟨_, rfl⟩
  rw [← hNf]
  obtain ⟨T', hT'⟩ : ∃ T', T' = T.map (extY d) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : (Fin (d + 1) → ℤ) × (Fin d → ZMod (d !)) → ℂ,
      a' = fun Y => a (Fin.tail Y.1, Y.2) := ⟨_, rfl⟩
  let V : Xd d → ℝ≥0∞ := fun x =>
    TorusVariation.rVar r fun N : ℕ => pol (χd d) T a {y | rkU (emb d y) < N} x
  let W₁ : Xd d → ℝ≥0∞ := fun x =>
    TorusVariation.rVar r fun k : Fin (d + 1) => pol (χd d) T a {y | emb d y ∈ F k} x
  let W₂ : (Fin (d + 1) → UnitAddCircle) × (Fin d → ZMod (d !)) → ℝ≥0∞ := fun X =>
    TorusVariation.rVar r fun W : Lex (Fin (d + 1 + d) → ℤ) =>
      pol (GroupBasis.charM (d + 1) fun _ : Fin d => d !) T' a' {Y | codeZ Y ≤ W} X
  let G : (Fin (d + 1) → UnitAddCircle) × (Fin d → ZMod (d !)) → ℝ≥0∞ := fun X =>
    ‖pol (GroupBasis.charM (d + 1) fun _ : Fin d => d !) T' a' Set.univ X‖ₑ
  have hVm : Measurable V := TorusVariation.measurable_rVar r fun N => measurable_polM T a _
  have hW₁m : Measurable W₁ := TorusVariation.measurable_rVar r fun k => measurable_polM T a _
  have hW₂m : Measurable W₂ := TorusVariation.measurable_rVar r fun W => measurable_polM T' a' _
  have hGm : Measurable G := (measurable_polM T' a' _).eNorm
  -- the norm of the polynomial with the extra frequency: for fixed `t` these are blocks with phases
  have hGt : ∀ (t : UnitAddCircle) (x : Xd d), G (Fin.cons t x.1, x.2) =
      ‖∑ k ∈ Finset.range d, AddCircle.fourier (k : ℤ) t *
        pol (χd d) T a {y | emb d y ∈ F (k + 1) \ F k} x‖ₑ := by
    intro t x
    change ‖pol (GroupBasis.charM (d + 1) fun _ : Fin d => d !) T' a' Set.univ
      (Fin.cons t x.1, x.2)‖ₑ = _
    refine congrArg (fun z : ℂ => ‖z‖ₑ) ?_
    have e1: pol (GroupBasis.charM (d + 1) fun _ : Fin d => d !) T' a' Set.univ (Fin.cons t x.1, x.2) =
        ∑ y ∈ T, a y * (AddCircle.fourier (blk (emb d y) : ℤ) t * χd d y x) := by
      rw [pol_univ, hT', Finset.sum_map, ha']
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [charM_extY]
      exact congrArg (· * (AddCircle.fourier (blk (emb d y) : ℤ) t * χd d y x)) (tail_extY a y)
    rw [e1]
    simp only [pol, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hlt : blk (emb d y) < d := blk_lt_iff.2 (hT y hy)
    rw [Finset.sum_eq_single (blk (emb d y))]
    · have hm : y ∈ {z : Md d | emb d z ∈ F (blk (emb d y) + 1) \ F (blk (emb d y))} :=
        Finset.mem_sdiff.2 ⟨mem_F_blk _, notMem_F_blk _⟩
      rw [Set.indicator_of_mem hm]
      ring
    · intro k _ hk
      have hm : y ∉ {y : Md d | emb d y ∈ F (k + 1) \ F k} := by
        intro h'
        obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 h'
        rw [← blk_lt_iff] at h4 h5
        omega
      rw [Set.indicator_of_notMem hm, zero_mul, mul_zero]
    · intro h'
      exact absurd (Finset.mem_range.2 hlt) h'
  have hG : TorusMaximal.nrm p.toReal (GroupBasis.muM (d + 1) fun _ : Fin d => d !) G ≤ C₂ * Nf := by
    have h4 : ∫⁻ X, G X ^ p.toReal ∂GroupBasis.muM (d + 1) (fun _ : Fin d => d !) ≤
        (C₂ * Nf) ^ p.toReal := by
      rw [lintegral_muM_cons d (hGm.pow_const _)]
      have h5 : ∀ t : UnitAddCircle, ∫⁻ x, G (Fin.cons t x.1, x.2) ^ p.toReal ∂μd d ≤
          (C₂ * Nf) ^ p.toReal := by
        intro t
        simp only [hGt]
        rw [← TorusMaximal.nrm_rpow hP0, hNf]
        refine ENNReal.rpow_le_rpow (h2 d hd T a (fun k => AddCircle.fourier (k : ℤ) t)
          fun k => ?_) hP0.le
        rw [AddCircle.fourier_apply, Circle.norm_coe]
      refine (lintegral_mono h5).trans (le_of_eq ?_)
      rw [lintegral_const, measure_univ, mul_one]
    refine (ENNReal.rpow_le_rpow h4 (by positivity : (0 : ℝ) ≤ 1 / p.toReal)).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
  have hW₂ : TorusMaximal.nrm p.toReal (GroupBasis.muM (d + 1) fun _ : Fin d => d !) W₂ ≤ C₃ * (C₂ * Nf) :=
    (h3 (d + 1) d (d !) (Nat.succ_pos _) T' a').trans (mul_le_mul' le_rfl hG)
  have hW₁ : TorusMaximal.nrm p.toReal (μd d) W₁ ≤ C₁ * Nf := by
    rw [hNf]
    exact h1 d hd T a
  -- averaging over `t`
  let ν : Measure (UnitAddCircle × Xd d) := AddCircle.haarAddCircle.prod (μd d)
  have esnd : ∀ H : Xd d → ℝ≥0∞, Measurable H →
      TorusMaximal.nrm p.toReal ν (fun q => H q.2) = TorusMaximal.nrm p.toReal (μd d) H := by
    intro H hH
    have hm : Measurable fun q : UnitAddCircle × Xd d => H q.2 ^ p.toReal :=
      (hH.comp measurable_snd).pow_const _
    unfold TorusMaximal.nrm
    simp only [ν]
    rw [lintegral_prod _ hm.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  have hm₃ : Measurable fun q : UnitAddCircle × Xd d => W₂ (Fin.cons q.1 q.2.1, q.2.2) :=
    hW₂m.comp (measurable_consX d)
  have e2 : TorusMaximal.nrm p.toReal ν (fun q => W₂ (Fin.cons q.1 q.2.1, q.2.2)) =
      TorusMaximal.nrm p.toReal (GroupBasis.muM (d + 1) fun _ : Fin d => d !) W₂ := by
    unfold TorusMaximal.nrm
    simp only [ν]
    rw [lintegral_prod _ (hm₃.pow_const _).aemeasurable,
      lintegral_muM_cons d (hW₂m.pow_const _)]
  have h6 : TorusMaximal.nrm p.toReal ν (fun q => V q.2) ≤
      TorusMaximal.nrm p.toReal ν fun q => W₁ q.2 + 3 * W₂ (Fin.cons q.1 q.2.1, q.2.2) := by
    refine TorusMaximal.nrm_mono hP0.le (.of_forall fun q => ?_)
    have h7 := rVar_rkU_le hr1 d T a hT q.1 q.2
    rw [← hT', ← ha'] at h7
    exact h7
  calc TorusMaximal.nrm p.toReal (μd d) V = TorusMaximal.nrm p.toReal ν (fun q => V q.2) := (esnd V hVm).symm
    _ ≤ _ := h6
    _ ≤ TorusMaximal.nrm p.toReal ν (fun q => W₁ q.2) +
        TorusMaximal.nrm p.toReal ν (fun q => 3 * W₂ (Fin.cons q.1 q.2.1, q.2.2)) :=
      TorusMaximal.nrm_add_le hP1 (hW₁m.comp measurable_snd).aemeasurable (hm₃.const_mul 3).aemeasurable
    _ ≤ C₁ * Nf + 3 * (C₃ * (C₂ * Nf)) := by
      rw [TorusMaximal.nrm_const_mul hP0 _ hm₃.aemeasurable, esnd W₁ hW₁m, e2]
      exact add_le_add hW₁ (mul_le_mul' le_rfl hW₂)
    _ = (C₁ + 3 * (C₃ * C₂)) * Nf := by ring

end CompactVariation

#print axioms CompactVariation.rkU_injective
#print axioms CompactVariation.rkU_lt_iff_block
#print axioms CompactVariation.rkU_lt_card_iff
#print axioms CompactVariation.rdzen
