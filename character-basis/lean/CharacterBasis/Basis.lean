import CharacterBasis.Sets
import CharacterBasis.InfiniteTorus

/-!
# Theorem 1.1, from Theorem 1.2 and the theorem of M. Riesz

Section 6 of the paper, second proof: the block enumeration of the characters. The unconditional
theorem is `theorem_1_1` in `CharacterBasis.Main`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-! ## Theorem 1.1 (`thm:basis`): enumeration and proof

Theorem 1.1 is deduced from Theorem 1.2 and the theorem of M. Riesz (`basis_of_sets`), hence from
the theorems of M. Riesz and Burkholder (`theorem_1_1_of_classical`). The sets `F_k` and the
enumeration do not depend on `p`. -/

section ProofOfTheoremBasis

/-! ### Block enumeration -/

/-- **Enumeration block by block** (pure combinatorics). Let `∅ = F_0 ⊂ F_1 ⊂ …` be finite sets
whose union is the whole infinite type `α`, and `ord : α → β` an injective map into a linearly
ordered set. There is a bijection `e : ℕ ≃ α` which lists the blocks `F_{k+1} ∖ F_k` one after
another, each increasingly with respect to `ord`: if `a = e l` lies in the block `F_{k+1} ∖ F_k`,
then `{e 0, …, e l} = F_k ∪ {x ∈ F_{k+1} ∖ F_k : ord x ≤ ord a}`. -/
theorem exists_block_enumeration {α β : Type*} [Infinite α] [DecidableEq α] [LinearOrder β]
    (ord : α → β) (hord : Function.Injective ord) (F : ℕ → Finset α) (h0 : F 0 = ∅)
    (hmono : ∀ k, F k ⊆ F (k + 1)) (hcov : ∀ x, ∃ k, x ∈ F k) :
    ∃ e : ℕ ≃ α, ∀ l, ∃ k, e l ∈ F (k + 1) \ F k ∧
      (Finset.range (l + 1)).map e.toEmbedding =
        F k ∪ (F (k + 1) \ F k).filter fun x => ord x ≤ ord (e l) := by
  classical
  have hmono' : ∀ {j k}, j ≤ k → F j ⊆ F k := by
    intro j k h
    induction k, h using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ k _ ih => exact ih.trans (hmono k)
  -- `κ x`: the least `k` with `x ∈ F_k`
  let κ : α → ℕ := fun x => Nat.find (hcov x)
  have hκ : ∀ x, x ∈ F (κ x) := fun x => Nat.find_spec (hcov x)
  have hκle : ∀ x k, x ∈ F k ↔ κ x ≤ k := fun x k =>
    ⟨fun h => Nat.find_min' (hcov x) h, fun h => hmono' h (hκ x)⟩
  have hκpos : ∀ x, 1 ≤ κ x := by
    intro x
    by_contra h
    have h1 : x ∈ F 0 := (hκle x 0).mpr (by omega)
    rw [h0] at h1
    exact absurd h1 (Finset.notMem_empty x)
  -- the order: first the block number, then `ord`
  let lt : α → α → Prop := fun x y => κ x < κ y ∨ (κ x = κ y ∧ ord x < ord y)
  have htri : ∀ x y, lt x y ∨ x = y ∨ lt y x := by
    intro x y
    rcases lt_trichotomy (κ x) (κ y) with h | h | h
    · exact .inl (.inl h)
    · rcases lt_trichotomy (ord x) (ord y) with h' | h' | h'
      · exact .inl (.inr ⟨h, h'⟩)
      · exact .inr (.inl (hord h'))
      · exact .inr (.inr (.inr ⟨h.symm, h'⟩))
    · exact .inr (.inr (.inl h))
  have htrans : ∀ x y z, lt x y → lt y z → lt x z := by
    rintro x y z (h1 | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩)
    · exact .inl (h1.trans h2)
    · exact .inl (h2 ▸ h1)
    · exact .inl (h1 ▸ h2)
    · exact .inr ⟨h1.trans h2, h1'.trans h2'⟩
  have hirr : ∀ x, ¬ lt x x := by
    rintro x (h | ⟨-, h⟩)
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
  -- the set of predecessors is finite; the number of an element is the number of its predecessors
  let P : α → Finset α := fun y => (F (κ y)).filter fun x => lt x y
  have hP : ∀ x y, x ∈ P y ↔ lt x y := by
    intro x y
    simp only [P, Finset.mem_filter, and_iff_right_iff_imp]
    rintro (h | ⟨h, -⟩)
    · exact (hκle x _).mpr h.le
    · exact (hκle x _).mpr h.le
  let idx : α → ℕ := fun y => (P y).card
  have hidx : ∀ x y, lt x y → idx x < idx y := by
    intro x y h
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).mpr
      ⟨x, (hP x y).mpr h, fun h' => hirr x ((hP x x).mp h')⟩)
    exact (hP z y).mpr (htrans z x y ((hP z x).mp hz) h)
  have hidx' : ∀ x y, idx x < idx y ↔ lt x y := by
    refine fun x y => ⟨fun h => ?_, hidx x y⟩
    rcases htri x y with h' | h' | h'
    · exact h'
    · rw [h'] at h
      exact absurd h (lt_irrefl _)
    · exact absurd (hidx y x h') (not_lt_of_gt h)
  have hinj : Function.Injective idx := by
    intro x y h
    rcases htri x y with h' | h' | h'
    · exact absurd (hidx x y h') (by omega)
    · exact h'
    · exact absurd (hidx y x h') (by omega)
  have hsurj : Function.Surjective idx := by
    intro m
    -- there is an element with number `≥ m`, and then all smaller numbers are taken
    obtain ⟨y, hy⟩ : ∃ y, m ≤ idx y := by
      by_contra h
      push Not at h
      exact not_injective_infinite_finite (fun x : α => (⟨idx x, h x⟩ : Fin m))
        fun x x' hx => hinj (Fin.mk.inj_iff.mp hx)
    rcases hy.eq_or_lt with hy | hy
    · exact ⟨y, hy.symm⟩
    · have himg : (P y).image idx = Finset.range (idx y) := by
        refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_range.mpr (hidx x y ((hP x y).mp hx))
        · rw [Finset.card_range, Finset.card_image_of_injective _ hinj]
      have h1 : m ∈ (P y).image idx := by
        rw [himg]
        exact Finset.mem_range.mpr hy
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h1
      exact ⟨x, hx⟩
  let E : α ≃ ℕ := Equiv.ofBijective idx ⟨hinj, hsurj⟩
  refine ⟨E.symm, fun l => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = E.symm l := ⟨_, rfl⟩
  have hal : idx a = l := by
    rw [ha]
    exact E.apply_symm_apply l
  have hκa := hκpos a
  obtain ⟨k, hk⟩ : ∃ k, κ a = k + 1 := ⟨κ a - 1, by omega⟩
  have hblock : ∀ x, x ∈ F (k + 1) \ F k ↔ κ x = k + 1 := by
    intro x
    rw [Finset.mem_sdiff, hκle, hκle]
    omega
  rw [← ha]
  refine ⟨k, (hblock a).mpr hk, ?_⟩
  ext x
  have h1 : x ∈ (Finset.range (l + 1)).map E.symm.toEmbedding ↔ idx x ≤ idx a := by
    rw [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_range, hal]
    exact Nat.lt_succ_iff
  have h2 : idx x ≤ idx a ↔ κ x ≤ k ∨ (κ x = k + 1 ∧ ord x ≤ ord a) := by
    rw [← not_lt, hidx']
    simp only [lt, hk]
    constructor
    · intro h
      push Not at h
      obtain ⟨h3, h4⟩ := h
      rcases Nat.lt_or_ge k (κ x) with h5 | h5
      · have h6 : κ x = k + 1 := by omega
        exact .inr ⟨h6, h4 h6.symm⟩
      · exact .inl h5
    · rintro (h | ⟨h, h'⟩)
      · push Not
        exact ⟨by omega, fun h3 => by omega⟩
      · push Not
        exact ⟨by omega, fun _ => h'⟩
  rw [h1, h2, Finset.mem_union, Finset.mem_filter, hblock, hκle]

/-! ### The sets `F_k` -/

/-- `ℤ^n ⊂ ℤ^{n+1}` by appending a zero. -/
private def pad (n : ℕ) : (Fin n → ℤ) ↪ (Fin (n + 1) → ℤ) where
  toFun y := fun i => if h : (i : ℕ) < n then y ⟨i, h⟩ else 0
  inj' y z h := by
    funext i
    have h1 := congrFun h i.castSucc
    simpa only [Fin.val_castSucc, i.isLt, dite_true, Fin.eta] using h1

private lemma emb_pad {n : ℕ} (y : Fin n → ℤ) : emb (n + 1) (pad n y) = emb n y := by
  ext j
  rw [emb_apply, emb_apply]
  by_cases h : j < n
  · rw [dite_eq_left h, dite_eq_left (h.trans (Nat.lt_succ_self n))]
    exact dite_eq_left h
  · rw [dite_eq_right h]
    split_ifs with h'
    · exact dite_eq_right h
    · rfl

/-- On `ℤ^n` the lexicographic order of `ℤ^(∞)` coincides with the lexicographic order of `ℤ^n`. -/
theorem toLex_emb_le_iff {n : ℕ} (x a : Fin n → ℤ) :
    toLex (emb n x) ≤ toLex (emb n a) ↔ toLex x ≤ toLex a := by
  have hlt : ∀ x a : Fin n → ℤ, toLex x < toLex a → toLex (emb n x) < toLex (emb n a) := by
    rintro x a ⟨i, h1, h2⟩
    refine Finsupp.Lex.lt_iff.mpr ⟨i, fun j hj => ?_, ?_⟩
    · have hjn : j < n := hj.trans i.isLt
      have h3 : x ⟨j, hjn⟩ = a ⟨j, hjn⟩ := h1 ⟨j, hjn⟩ (Fin.lt_def.mpr hj)
      change emb n x j = emb n a j
      rw [emb_apply, emb_apply, dite_eq_left hjn, dite_eq_left hjn, h3]
    · change emb n x i < emb n a i
      rw [emb_apply_fin, emb_apply_fin]
      exact h2
  constructor
  · intro h
    by_contra h'
    exact absurd h (not_le_of_gt (hlt a x (not_le.mp h')))
  · intro h
    rcases h.eq_or_lt with h | h
    · rw [toLex.injective h]
    · exact (hlt x a h).le

/-- **The sets `F_k`** from the proof of Thm. 1.1: `F_0 = ∅`, `F_k ⊂ ℤ^k`, `F_{k+1} ⊃ F_k`,
`F_{k+1} ⊃ [-k-1, k+1]^{k+1} ∩ ℤ^{k+1}` and `‖F_{k+1}‖_p ≤ C_p` for all `1 < p < ∞`. The set
`F_k` is given here as `G k ⊂ ℤ^k`. The choice is made without reference to `p`. -/
theorem exists_sets (h : Theorem_1_2) : ∃ (C : ℝ≥0∞ → ℝ) (G : ∀ k : ℕ, Finset (Fin k → ℤ)),
    G 0 = ∅ ∧ (∀ k, (G k).map (emb k) ⊆ (G (k + 1)).map (emb (k + 1))) ∧
    (∀ k, ∀ y : Fin (k + 1) → ℤ, (∀ i, |y i| ≤ ((k + 1 : ℕ) : ℤ)) → y ∈ G (k + 1)) ∧
    ∀ k, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ → ‖T p (G (k + 1))‖ ≤ C p := by
  classical
  obtain ⟨C, hC⟩ := h
  choose A hAbox hAnorm using hC
  -- `N` so large that `F_k ⊂ [-N, N]^{k+1}`
  let N : ∀ k, Finset (Fin k → ℤ) → ℕ := fun k S => max (k + 1) (S.sup absMax)
  have hN : ∀ k S, 1 ≤ N k S := fun k S => (Nat.le_add_left 1 k).trans (le_max_left _ _)
  let G : ∀ k, Finset (Fin k → ℤ) := fun k =>
    Nat.rec (motive := fun k => Finset (Fin k → ℤ)) ∅
      (fun k S => A (k + 1) (N k S) (Nat.le_add_left 1 k) (hN k S)) k
  have hG : ∀ k, G (k + 1) =
      A (k + 1) (N k (G k)) (Nat.le_add_left 1 k) (hN k (G k)) := fun _ => rfl
  refine ⟨C, G, rfl, fun k => ?_, fun k y hy => ?_, fun k p _ hp1 hp => ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    refine Finset.mem_map.mpr ⟨pad k y, ?_, emb_pad y⟩
    rw [hG]
    refine hAbox _ _ _ _ _ fun i => ?_
    change |if h : (i : ℕ) < k then y ⟨i, h⟩ else 0| ≤ _
    split_ifs with h
    · have h1 : (y ⟨i, h⟩).natAbs ≤ absMax y :=
        Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ _)
      have h2 : absMax y ≤ (G k).sup absMax := Finset.le_sup (f := absMax) hy
      have h3 : (G k).sup absMax ≤ N k (G k) := le_max_right _ _
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans (h2.trans h3)
    · rw [abs_zero]
      exact Int.natCast_nonneg _
  · rw [hG]
    refine hAbox _ _ _ _ _ fun i => (hy i).trans ?_
    exact_mod_cast le_max_left _ _
  · rw [hG]
    exact hAnorm _ _ _ _ p hp1 hp

/-! ### Partial sums -/

/-- **Estimate of the partial sums**: on `L^p(𝕋^∞)` we have `‖S_j‖ ≤ C_p + 2 C_p ρ_p` for every
`j`, if the initial segments of the enumeration `e` have the form
`F_k ∪ {x ∈ F_{k+1} ∖ F_k : x ≤_lex a}`, `F_k = G k ⊂ ℤ^k`, and `‖F_k‖_p ≤ C_p`. -/
theorem norm_partialSum_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ C : ℝ}
    (hR : RieszBound p ρ) [DecidableEq (ℕ →₀ ℤ)] {G : ∀ k : ℕ, Finset (Fin k → ℤ)} (h0 : G 0 = ∅)
    (hmono : ∀ k, (G k).map (emb k) ⊆ (G (k + 1)).map (emb (k + 1)))
    (hC : ∀ k, ‖T p (G (k + 1))‖ ≤ C) {e : ℕ ≃ (ℕ →₀ ℤ)}
    (he : ∀ l, ∃ k, e l ∈ (G (k + 1)).map (emb (k + 1)) \ (G k).map (emb k) ∧
      (Finset.range (l + 1)).map e.toEmbedding = (G k).map (emb k) ∪
        ((G (k + 1)).map (emb (k + 1)) \ (G k).map (emb k)).filter
          fun x => toLex x ≤ toLex (e l)) (j : ℕ) :
    ‖partialSum p e j‖ ≤ C + 2 * C * ρ := by
  classical
  have hρ : 0 ≤ ρ := RieszBound.nonneg hp hR
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  cases j with
  | zero =>
    have h1 : partialSum p e 0 = 0 := by
      simp [partialSum, TInf, multiplier]
    rw [h1, norm_zero]
    positivity
  | succ l =>
    obtain ⟨k, hmem, hseg⟩ := he l
    obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hmem).1
    -- everything happens in `ℤ^{k+1}`; `H` is `F_k` viewed in `ℤ^{k+1}`
    obtain ⟨H, hH⟩ : ∃ H, H = (G k).map (pad k) := ⟨_, rfl⟩
    have hHmap : H.map (emb (k + 1)) = (G k).map (emb k) := by
      rw [hH, Finset.map_map]
      exact congrArg (fun f => (G k).map f) (Function.Embedding.ext fun y => emb_pad y)
    have hHsub : H ⊆ G (k + 1) := by
      rw [← Finset.map_subset_map (f := emb (k + 1)), hHmap]
      exact hmono k
    have hHnorm : ‖T p H‖ ≤ C := by
      have hproj : MeasurePreserving (fun (θ : Fin (k + 1) → UnitAddCircle) (i : Fin k) =>
          θ i.castSucc) (haarN (k + 1)) (haarN k) := by
        refine ⟨by fun_prop, ?_⟩
        have h1 := (measurePreserving_projT (k + 1)).map_eq
        rw [← h1, Measure.map_map (by fun_prop) (measurePreserving_projT (k + 1)).measurable]
        exact (measurePreserving_projT k).map_eq
      have h1 : ‖T p H‖ ≤ ‖T p (G k)‖ := by
        rw [hH]
        refine norm_multiplier_map_le hproj (pad k) (fun y θ => ?_) (G k)
        simp only [charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
        rw [Fin.prod_univ_castSucc]
        have h2 : pad k y (Fin.last k) = 0 := dite_eq_right (by simp)
        have h3 : ∀ i : Fin k, pad k y i.castSucc = y i := fun i => dite_eq_left i.isLt
        simp only [h2, h3, AddCircle.fourier_zero, mul_one]
      refine h1.trans ?_
      cases k with
      | zero =>
        have h2 : T p (G 0) = 0 := by
          rw [h0]
          simp [T, multiplier]
        rw [h2, norm_zero]
        exact hC0
      | succ k => exact hC k
    have hset : (Finset.range (l + 1)).map e.toEmbedding =
        (H ∪ (G (k + 1) \ H).filter fun x => toLex x ≤ toLex a).map (emb (k + 1)) := by
      rw [hseg, Finset.map_union, hHmap, ← hHmap, ← Finset.map_sdiff, Finset.filter_map, ← hae]
      congr 2
      refine Finset.filter_congr fun x _ => ?_
      exact toLex_emb_le_iff x a
    rw [partialSum, hset]
    refine (norm_TInf_emb_le p _).trans ((norm_T_block_le hp hR hHsub a).trans ?_)
    have h1 : (‖T p (G (k + 1))‖ + ‖T p H‖) * ρ ≤ (C + C) * ρ :=
      mul_le_mul_of_nonneg_right (add_le_add (hC k) hHnorm) hρ
    linarith

/-! ### Proof of Theorem 1.1 -/

/-- **Theorem 1.1 from Theorem 1.2** ("Theorem 1.1 is deduced from the following
dimension-free statement"), using the theorem of M. Riesz for lexicographic
segments. The sets `F_k` and the enumeration `e` are chosen before `p`. -/
theorem basis_of_sets (hR : RieszTheorem) (h : Theorem_1_2) : Theorem_1_1 := by
  classical
  obtain ⟨C, G, h0, hmono, hbox, hC⟩ := exists_sets h
  -- `⋃_k F_k = ℤ^(∞)`
  have hcov : ∀ x : ℕ →₀ ℤ, ∃ k, x ∈ (G k).map (emb k) := by
    intro x
    obtain ⟨k, hk1, hk2⟩ : ∃ k, (∀ j ∈ x.support, j < k + 1) ∧ ∀ j, (x j).natAbs ≤ k + 1 := by
      refine ⟨x.support.sup id + x.support.sup fun j => (x j).natAbs, fun j hj => ?_, fun j => ?_⟩
      · have h1 : j ≤ x.support.sup id := Finset.le_sup (f := id) hj
        omega
      · by_cases hj : j ∈ x.support
        · have h1 : (x j).natAbs ≤ x.support.sup fun j => (x j).natAbs :=
            Finset.le_sup (f := fun j => (x j).natAbs) hj
          omega
        · rw [Finsupp.notMem_support_iff.mp hj]
          simp
    obtain ⟨y, hy⟩ := (mem_range_emb (n := k + 1) x).mpr fun j hj => by
      by_contra h1
      exact absurd (hk1 j (Finsupp.mem_support_iff.mpr h1)) (not_lt.mpr hj)
    refine ⟨k + 1, Finset.mem_map.mpr ⟨y, hbox k y fun i => ?_, hy⟩⟩
    have h1 := hk2 i
    rw [← hy, emb_apply_fin] at h1
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  obtain ⟨e, he⟩ := exists_block_enumeration (fun x : ℕ →₀ ℤ => toLex x) toLex.injective
    (fun k => (G k).map (emb k)) (by simp only [h0, Finset.map_empty]) hmono hcov
  refine ⟨e, fun p _ hp1 hp => ?_⟩
  obtain ⟨ρ, hρ⟩ := hR p hp1 hp
  exact isSchauderBasis_of_partialSum_bounded hp.ne e
    (norm_partialSum_le hp.ne hρ h0 hmono (fun k => hC k p hp1 hp) he)

/-- **Theorem 1.1** (`thm:basis`), deduced from `RieszTheorem`, `BurkholderTheorem` and
`KhintchineTheorem`. There is an enumeration of all characters
of `𝕋^∞` which is a Schauder basis of `L^p(𝕋^∞)` for every `1 < p < ∞`. -/
theorem theorem_1_1_of_classical_of_khintchine (hR : RieszTheorem) (hB : BurkholderTheorem)
    (hK : KhintchineTheorem) : Theorem_1_1 :=
  basis_of_sets hR (theorem_1_2_of_classical_of_khintchine hR hB hK)

/-- **Theorem 1.1** (`thm:basis`), deduced from `RieszTheorem` and `BurkholderTheorem`. There is an
enumeration of all characters of `𝕋^∞` which is a Schauder basis of `L^p(𝕋^∞)` for every
`1 < p < ∞`. The version without hypotheses is `theorem_1_1`. -/
theorem theorem_1_1_of_classical (hR : RieszTheorem) (hB : BurkholderTheorem) : Theorem_1_1 :=
  basis_of_sets hR (theorem_1_2_of_classical hR hB)

end ProofOfTheoremBasis

end CharacterBasis
