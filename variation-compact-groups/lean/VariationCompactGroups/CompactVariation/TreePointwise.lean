import VariationCompactGroups.CompactVariation.Decomposition

/-!
# Positive part: Lemma 4.1, the pointwise part

Paper: `variation-compact-groups.tex`, Part I, §4, steps 1–4.

* `drabina`: abstract form of inequality (4.3) (a ladder over blocks);
* `Rcell`, `card_S_le`: the sets `R_p` and `|S_p| ≤ 3 |R_p|` (step 1);
* `WT`: the majorant `W` of step 4;
* `punkt`: (4.4) and (4.5) together, with the bound `sup |F| ≤ 7σ` included in the right-hand side.

Differences from the paper: the term `sup |F_{j-1}|` does not enter `W`, since it is bounded at once
by the size (the summand `σ` on the right-hand side of (4.5)); the three martingale variations are
taken over all levels `0, …, d`; the first term of `W` is a sum over the maximal tiles of the tree.
-/

open scoped ENNReal ComplexConjugate

noncomputable section

namespace CompactVariation

namespace Drz

open TorusVariation Function

/-! ## Variation: auxiliary facts -/

section War

variable {I : Type*} [LinearOrder I] {r : ℝ}

theorem rVar_mul_unim (c : ℂ) (hc : ‖c‖ = 1) (z : I → ℂ) :
    rVar r (fun i => c * z i) = rVar r z := by
  have hc' : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
  have h : ∀ i j, ‖c * z i - c * z j‖ₑ = ‖z i - z j‖ₑ := fun i j => by
    rw [← mul_sub, enorm_mul, hc', one_mul]
  unfold TorusVariation.rVar
  simp only [h]

theorem rVar_add_cst (z : I → ℂ) (c : ℂ) : rVar r (fun i => z i + c) = rVar r z := by
  unfold TorusVariation.rVar
  simp only [add_sub_add_right_eq_sub]

theorem rVar_sub_cst (z : I → ℂ) (c : ℂ) : rVar r (fun i => z i - c) = rVar r z := by
  simp only [sub_eq_add_neg, rVar_add_cst]

theorem rVar_neg' (z : I → ℂ) : rVar r (fun i => -z i) = rVar r z := by
  have := rVar_mul_unim (r := r) (-1) (by simp) z
  simpa only [neg_one_mul] using this

theorem rVar_cst (hr : 0 < r) (c : ℂ) : rVar r (fun _ : I => c) = 0 := by
  refine le_antisymm (iSup_le fun J => iSup_le fun t => iSup_le fun _ => ?_) zero_le
  simp only [sub_self, enorm_zero, ENNReal.zero_rpow_of_pos hr, Finset.sum_const_zero]
  rw [ENNReal.zero_rpow_of_pos (by positivity)]

theorem rVar_sub_le (hr : 1 ≤ r) (z w : I → ℂ) :
    rVar r (fun i => z i - w i) ≤ rVar r z + rVar r w := by
  have h := TorusVariation.rVar_add_le hr z (fun i => -w i)
  rw [rVar_neg'] at h
  simpa only [← sub_eq_add_neg] using h

theorem rVar_fin2 (hr : 1 ≤ r) (w : Fin 2 → ℂ) (v : ℂ) (h0 : w 0 = v) (h1 : w 1 = 0) :
    rVar r w ≤ 2 * ‖v‖ₑ := by
  have hr0 : 0 < r := by linarith
  refine (TorusVariation.rVar_le_two_mul hr w).trans (le_of_eq ?_)
  rw [Fin.sum_univ_two, h0, h1, enorm_zero, ENNReal.zero_rpow_of_pos hr0, add_zero, one_div,
    ENNReal.rpow_rpow_inv hr0.ne']

/-- Variation of the jump `n ↦ 1_{n ≤ c} v`. -/
theorem rVar_skok (hr : 1 ≤ r) (c : ℕ) (v : ℂ) :
    rVar r (fun n : ℕ => if n ≤ c then v else 0) ≤ 2 * ‖v‖ₑ := by
  have hr0 : 0 < r := by linarith
  have hφ : Monotone fun n : ℕ => if n ≤ c then (0 : Fin 2) else 1 := by
    intro a b hab
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (hab.trans h2) h1
    · exact le_rfl
  have e : (fun n : ℕ => if n ≤ c then v else 0) =
      fun n : ℕ => (![v, 0] : Fin 2 → ℂ) (if n ≤ c then (0 : Fin 2) else 1) := by
    funext n
    split_ifs <;> rfl
  rw [e]
  exact (TorusVariation.rVar_comp_le hr0 hφ (![v, 0] : Fin 2 → ℂ)).trans (rVar_fin2 hr _ v rfl rfl)

/-- Composition with a nonincreasing function does not increase the variation. -/
theorem rVar_comp_anti {J' : Type*} [LinearOrder J'] (hr : 0 < r) {φ : I → J'} (hφ : Antitone φ)
    (z : J' → ℂ) : rVar r (fun i => z (φ i)) ≤ rVar r z := by
  refine iSup_le fun J => iSup_le fun t => iSup_le fun ht => ?_
  set u : ℕ → J' := fun n => φ (t ⟨J - min n J, by omega⟩) with hu
  have humono : Monotone u := fun a b hab =>
    hφ (ht.monotone (Fin.mk_le_mk.2 (by omega)))
  refine le_trans (le_of_eq ?_) (TorusVariation.sum_le_rVar hr z humono J)
  refine congrArg (fun S : ℝ≥0∞ => S ^ (1 / r)) ?_
  set F : ℕ → ℝ≥0∞ := fun n =>
    ‖z (φ (t ⟨min (n + 1) J, by omega⟩)) - z (φ (t ⟨min n J, by omega⟩))‖ₑ ^ r with hF
  have e1 : ∑ j : Fin J, ‖z (φ (t j.succ)) - z (φ (t j.castSucc))‖ₑ ^ r =
      ∑ n ∈ Finset.range J, F n := by
    rw [← Fin.sum_univ_eq_sum_range F J]
    refine Finset.sum_congr rfl fun j _ => ?_
    have a1 : (⟨min ((j : ℕ) + 1) J, by omega⟩ : Fin (J + 1)) = j.succ := by
      ext
      simp only [Fin.val_succ]
      omega
    have a2 : (⟨min (j : ℕ) J, by omega⟩ : Fin (J + 1)) = j.castSucc := by
      ext
      simp only [Fin.val_castSucc]
      omega
    simp only [hF, a1, a2]
  rw [e1, ← Finset.sum_range_reflect F J]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  have a1 : (⟨min (J - 1 - n + 1) J, by omega⟩ : Fin (J + 1)) = ⟨J - min n J, by omega⟩ := by
    ext
    simp only
    omega
  have a2 : (⟨min (J - 1 - n) J, by omega⟩ : Fin (J + 1)) = ⟨J - min (n + 1) J, by omega⟩ := by
    ext
    simp only
    omega
  simp only [hF, hu, a1, a2]
  rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]

theorem rVar_ne_top_fin (hr : 1 ≤ r) {M : ℕ} (w : Fin M → ℂ) : rVar r w ≠ ∞ := by
  have hr0 : 0 < r := by linarith
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_)) (TorusVariation.rVar_le_two_mul hr w)
  exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.rpow_ne_top_of_nonneg hr0.le enorm_ne_top

theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {t : ℝ} (ht : 1 ≤ t) :
    ∑ i ∈ s, a i ^ t ≤ (∑ i ∈ s, a i) ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le ht)]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ ht)

/-- `ℓ^r ≤ ℓ^2` for `r ≥ 2`. -/
theorem lr_le_two {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) (hr : 2 ≤ r) :
    (∑ i ∈ s, a i ^ r) ^ (1 / r) ≤ (∑ i ∈ s, a i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hr0 : 0 < r := by linarith
  have e : ∀ i, a i ^ r = (a i ^ (2 : ℝ)) ^ (r / 2) := fun i => by
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  simp only [e]
  refine (ENNReal.rpow_le_rpow (sum_rpow_le_rpow_sum s _ (by linarith : (1 : ℝ) ≤ r / 2))
    (by positivity)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul]
  congr 1
  field_simp

/-- **(4.3), the ladder.** `κ` divides the axis into consecutive blocks; on block `k` the function
`h` is bounded by `A k` and has variation `≤ A k` there. Then the variation of `h` is
`≤ 3 ‖A‖_{ℓ^r}`. -/
theorem drabina (hr : 1 ≤ r) (κ : I → ℤ) (hκ : Monotone κ) (K : Finset ℤ) (hK : ∀ t, κ t ∈ K)
    (h : I → ℂ) (A : ℤ → ℝ≥0∞) (hsup : ∀ t, ‖h t‖ₑ ≤ A (κ t))
    (hvar : ∀ k, rVar r (fun t : {t // κ t = k} => h t) ≤ A k) :
    rVar r h ≤ 3 * (∑ k ∈ K, A k ^ r) ^ (1 / r) := by
  classical
  have hr0 : 0 < r := by linarith
  refine TorusVariation.rVar_le_of fun u hu n => ?_
  set T : ℝ≥0∞ := (∑ k ∈ K, A k ^ r) ^ (1 / r) with hT
  set f : ℕ → ℝ≥0∞ := fun i => ‖h (u (i + 1)) - h (u i)‖ₑ ^ r with hf
  have hκu : Monotone fun i => κ (u i) := hκ.comp hu
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i => κ (u (i + 1)) = κ (u i)) f]
  set S := (Finset.range n).filter (fun i => κ (u (i + 1)) = κ (u i)) with hS
  set C := (Finset.range n).filter (fun i => ¬ κ (u (i + 1)) = κ (u i)) with hC
  -- increments inside blocks
  have hsame : (∑ i ∈ S, f i) ^ (1 / r) ≤ T := by
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := K) (g := fun i => κ (u i))
      (fun i _ => hK _) f]
    refine Finset.sum_le_sum fun k _ => ?_
    set Sk := S.filter (fun i => κ (u i) = k) with hSk
    rcases Sk.eq_empty_or_nonempty with he | he
    · rw [he, Finset.sum_empty]
      exact zero_le
    set a := Sk.min' he with ha
    set b := Sk.max' he + 1 with hb
    have haS : a ∈ Sk := Sk.min'_mem he
    have hmS : Sk.max' he ∈ Sk := Sk.max'_mem he
    have hak : κ (u a) = k := (Finset.mem_filter.1 haS).2
    have hbk : κ (u b) = k := by
      have h1 := Finset.mem_filter.1 hmS
      have h2 := (Finset.mem_filter.1 h1.1).2
      rw [hb, h2]
      exact h1.2
    have hab : a ≤ b := by
      have := Sk.min'_le _ hmS
      omega
    have hblok : ∀ i, a ≤ i → i ≤ b → κ (u i) = k := fun i h1 h2 =>
      le_antisymm ((hκu h2).trans hbk.le) (hak.ge.trans (hκu h1))
    set v : ℕ → {t // κ t = k} := fun i =>
      ⟨u (max a (min i b)), hblok _ (le_max_left _ _) (max_le hab (min_le_right _ _))⟩ with hv
    have hvm : Monotone v := fun i j hij =>
      Subtype.mk_le_mk.2 (hu (max_le_max le_rfl (min_le_min hij le_rfl)))
    have h1 := (TorusVariation.sum_le_rVar hr0 (fun t : {t // κ t = k} => h t) hvm n).trans (hvar k)
    have h2 := ENNReal.rpow_le_rpow h1 hr0.le
    rw [one_div, ENNReal.rpow_inv_rpow hr0.ne'] at h2
    refine le_trans ?_ h2
    have hsub : Sk ⊆ Finset.range n := fun i hi =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).1
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset hsub)
    refine Finset.sum_congr rfl fun i hi => ?_
    have h3 : a ≤ i := Sk.min'_le _ hi
    have h4 : i + 1 ≤ b := by
      have := Sk.le_max' _ hi
      omega
    have e1 : max a (min i b) = i := by omega
    have e2 : max a (min (i + 1) b) = i + 1 := by omega
    simp only [hf, hv, e1, e2]
  -- increments between blocks
  have hcross : (∑ i ∈ C, f i) ^ (1 / r) ≤ 2 * T := by
    have h1 : ∑ i ∈ C, f i ≤ ∑ i ∈ C, (A (κ (u (i + 1))) + A (κ (u i))) ^ r := by
      refine Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow ?_ hr0.le
      refine le_trans ?_ (add_le_add (hsup (u (i + 1))) (hsup (u i)))
      exact enorm_sub_le
    refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans ?_
    refine (ENNReal.Lp_add_le C (fun i => A (κ (u (i + 1)))) (fun i => A (κ (u i))) hr).trans ?_
    have hlt : ∀ i ∈ C, κ (u i) < κ (u (i + 1)) := fun i hi =>
      lt_of_le_of_ne (hκu (Nat.le_succ i)) (Ne.symm (Finset.mem_filter.1 hi).2)
    have hinj : ∀ g : ℕ → ℕ, (g = id ∨ g = Nat.succ) → (∑ i ∈ C, A (κ (u (g i))) ^ r) ≤
        ∑ k ∈ K, A k ^ r := by
      intro g hg
      have hsm : StrictMonoOn (fun i => κ (u (g i))) (C : Set ℕ) := by
        intro i hi j hj hij
        rcases hg with rfl | rfl
        · exact (hlt i hi).trans_le (hκu (Nat.succ_le_of_lt hij))
        · exact (hκu (Nat.succ_le_of_lt hij)).trans_lt (hlt j hj)
      rw [← Finset.sum_image (f := fun k => A k ^ r) (g := fun i => κ (u (g i))) hsm.injOn]
      refine Finset.sum_le_sum_of_subset fun k hk => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hk
      exact hK _
    rw [two_mul]
    exact add_le_add (ENNReal.rpow_le_rpow (hinj _ (Or.inr rfl)) (by positivity))
      (ENNReal.rpow_le_rpow (hinj _ (Or.inl rfl)) (by positivity))
  refine (ENNReal.rpow_add_le_add_rpow _ _ (by positivity) ?_).trans ?_
  · rw [div_le_one hr0]
    exact hr
  refine (add_le_add hsame hcross).trans (le_of_eq ?_)
  ring

end War

/-! ## Positions relative to `ξ` -/

variable {d m : ℕ} [NeZero m]

/-- The smallest `n` such that `N` agrees with `ξ` at the positions `≥ n`. -/
def lv (ξ N : Fin d → ZMod m) : ℕ :=
  (Finset.univ.filter fun k => N k ≠ ξ k).sup fun k => (k : ℕ) + 1

theorem lv_le_iff {ξ N : Fin d → ZMod m} {n : ℕ} :
    lv ξ N ≤ n ↔ ∀ k : Fin d, n ≤ (k : ℕ) → N k = ξ k := by
  unfold lv
  rw [Finset.sup_le_iff]
  constructor
  · intro h k hk
    by_contra hc
    have := h k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
    omega
  · intro h k hk
    by_contra hc
    exact (Finset.mem_filter.1 hk).2 (h k (by omega))

theorem lv_le_d (ξ N : Fin d → ZMod m) : lv ξ N ≤ d :=
  lv_le_iff.2 fun k hk => absurd k.isLt (not_lt.2 hk)

theorem agree_iff_lv {ξ N : Fin d → ZMod m} {j : Fin d} :
    (∀ k, j < k → N k = ξ k) ↔ lv ξ N ≤ (j : ℕ) + 1 := by
  rw [lv_le_iff]
  exact forall_congr' fun k => by
    rw [Fin.lt_def, Nat.lt_iff_add_one_le]

theorem ne_of_lv_eq {ξ N : Fin d → ZMod m} {j : Fin d} (h : lv ξ N = (j : ℕ) + 1) :
    N j ≠ ξ j := by
  intro hc
  have : lv ξ N ≤ (j : ℕ) := by
    refine lv_le_iff.2 fun k hk => ?_
    rcases hk.eq_or_lt with h1 | h1
    · rw [← Fin.ext h1]
      exact hc
    · exact agree_iff_lv.2 h.le k (Fin.lt_def.2 h1)
  omega

/-- The number of the ladder block: `0` for `N = ξ`, `-(n)` below `ξ`, `n` above. -/
def klucz (ξ N : Fin d → ZMod m) : ℤ := if nu N < nu ξ then -(lv ξ N : ℤ) else (lv ξ N : ℤ)

theorem klucz_natAbs (ξ N : Fin d → ZMod m) : (klucz ξ N).natAbs = lv ξ N := by
  unfold klucz
  split_ifs <;> simp

theorem klucz_mono {ξ N N' : Fin d → ZMod m} (h : nu N ≤ nu N') : klucz ξ N ≤ klucz ξ N' := by
  unfold klucz
  split_ifs with h1 h2 h2
  · have : lv ξ N' ≤ lv ξ N := by
      by_contra hc
      rw [not_le] at hc
      obtain ⟨j, hj⟩ : ∃ j : Fin d, lv ξ N' = (j : ℕ) + 1 :=
        ⟨⟨lv ξ N' - 1, by have := lv_le_d ξ N'; omega⟩, by dsimp only; omega⟩
      have hag := agree_iff_lv.2 hj.le
      have hagN := lv_le_iff.1 (show lv ξ N ≤ (j : ℕ) by omega)
      have hne := ne_of_lv_eq hj
      have hNj : N j = ξ j := hagN j le_rfl
      have hval : (N' j).val ≠ (ξ j).val := fun e => hne (ZMod.val_injective m e)
      rcases lt_or_gt_of_ne hval with h3 | h3
      · have h4 : nu N' < nu N := nu_lt_of j
          (fun k hk => by rw [hag k hk, hagN k (Fin.lt_def.1 hk).le]) (by rwa [hNj])
        omega
      · have h4 : nu ξ < nu N' := nu_lt_of j (fun k hk => (hag k hk).symm) h3
        omega
    omega
  · have h3 : (0 : ℤ) ≤ lv ξ N := Int.natCast_nonneg _
    have h4 : (0 : ℤ) ≤ lv ξ N' := Int.natCast_nonneg _
    omega
  · omega
  · have : lv ξ N ≤ lv ξ N' := by
      by_contra hc
      rw [not_le] at hc
      obtain ⟨j, hj⟩ : ∃ j : Fin d, lv ξ N = (j : ℕ) + 1 :=
        ⟨⟨lv ξ N - 1, by have := lv_le_d ξ N; omega⟩, by dsimp only; omega⟩
      have hag := agree_iff_lv.2 hj.le
      have hagN' := lv_le_iff.1 (show lv ξ N' ≤ (j : ℕ) by omega)
      have hne := ne_of_lv_eq hj
      have hN'j : N' j = ξ j := hagN' j le_rfl
      have hval : (N j).val ≠ (ξ j).val := fun e => hne (ZMod.val_injective m e)
      rcases lt_or_gt_of_ne hval with h3 | h3
      · have h4 : nu N < nu ξ := nu_lt_of j hag h3
        omega
      · have h4 : nu N' < nu N := nu_lt_of j
          (fun k hk => by rw [hag k hk, hagN' k (Fin.lt_def.1 hk).le]) (by rwa [hN'j])
        omega
    omega

/-! ## Increments: `Π_{ξ + A_k} f`, `F_k`, `a^♭` -/

variable (f : (Fin d → ZMod m) → ℂ) (ξ : Fin d → ZMod m)

/-- `Π_{ξ + A_k} f`: the sum over `γ` agreeing with `ξ` at the positions `≥ k`. -/
def Pik (k : ℕ) (x : Fin d → ZMod m) : ℂ :=
  ∑ γ with (∀ i : Fin d, k ≤ (i : ℕ) → γ i = ξ i), hatF f γ * chF d m γ x

/-- `F_k = conj ξ · Π_{ξ + A_k} f`. -/
def Fk (k : ℕ) (x : Fin d → ZMod m) : ℂ := conj (chF d m ξ x) * Pik f ξ k x

theorem norm_chF (γ x : Fin d → ZMod m) : ‖chF d m γ x‖ = 1 := GroupBasis.norm_charF _ _

theorem chF_mul_conj (γ x : Fin d → ZMod m) : chF d m γ x * conj (chF d m γ x) = 1 := by
  rw [Complex.mul_conj', norm_chF]
  simp

theorem Pik_eq (k : ℕ) (x : Fin d → ZMod m) : Pik f ξ k x = chF d m ξ x * Fk f ξ k x := by
  rw [Fk, ← mul_assoc, chF_mul_conj, one_mul]

theorem norm_Pik (k : ℕ) (x : Fin d → ZMod m) : ‖Pik f ξ k x‖ = ‖Fk f ξ k x‖ := by
  rw [Pik_eq, norm_mul, norm_chF, one_mul]

theorem conj_mul_chF (γ x : Fin d → ZMod m) :
    conj (chF d m ξ x) * chF d m γ x = chF d m (γ - ξ) x := by
  unfold chF
  rw [GroupBasis.conj_charF, sub_eq_add_neg, GroupBasis.charF_add_left, mul_comm]

theorem chF_congr {γ x y : Fin d → ZMod m} (h : ∀ i, x i = y i ∨ γ i = 0) :
    chF d m γ x = chF d m γ y := by
  unfold chF GroupBasis.charF
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases h i with h | h
  · rw [h]
  · rw [h, GroupBasis.charZ_zero_left, GroupBasis.charZ_zero_left]

theorem Fk_congr {k : ℕ} {x y : Fin d → ZMod m} (h : ∀ i : Fin d, (i : ℕ) < k → x i = y i) :
    Fk f ξ k x = Fk f ξ k y := by
  unfold Fk Pik
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [mul_left_comm, conj_mul_chF, mul_left_comm (conj (chF d m ξ y)), conj_mul_chF]
  refine congrArg _ (chF_congr fun i => ?_)
  rcases lt_or_ge (i : ℕ) k with hi | hi
  · exact Or.inl (h i hi)
  · right
    rw [Pi.sub_apply, (Finset.mem_filter.1 hγ).2 i hi, sub_self]

theorem Pik_succ (j : Fin d) (x : Fin d → ZMod m) :
    Pik f ξ ((j : ℕ) + 1) x = Pik f ξ j x + (Dminus f ξ j x + Dplus f ξ j x) := by
  unfold Pik Dminus Dplus
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have e1 : (∀ i : Fin d, (j : ℕ) + 1 ≤ (i : ℕ) → γ i = ξ i) = (∀ k, j < k → γ k = ξ k) :=
    propext (forall_congr' fun k => by rw [Fin.lt_def, Nat.lt_iff_add_one_le])
  have e2 : (∀ i : Fin d, (j : ℕ) ≤ (i : ℕ) → γ i = ξ i) ↔
      (∀ k, j < k → γ k = ξ k) ∧ γ j = ξ j := by
    constructor
    · exact fun h => ⟨fun k hk => h k (Fin.lt_def.1 hk).le, h j le_rfl⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases hi.eq_or_lt with h | h
      · rw [← Fin.ext h]
        exact h2
      · exact h1 i (Fin.lt_def.2 h)
  simp only [e1, e2]
  by_cases hA : ∀ k, j < k → γ k = ξ k
  · rw [ite_eq_left hA]
    rcases lt_trichotomy (γ j).val (ξ j).val with h | h | h
    · have hne : γ j ≠ ξ j := fun e => h.ne (congrArg ZMod.val e)
      rw [ite_eq_right (fun c => hne c.2), ite_eq_left ⟨hA, h⟩,
        ite_eq_right (fun c => not_lt.2 h.le c.2), zero_add, add_zero]
    · have he : γ j = ξ j := ZMod.val_injective m h
      rw [ite_eq_left ⟨hA, he⟩, ite_eq_right (fun c => h.not_lt c.2),
        ite_eq_right (fun c => h.not_gt c.2), add_zero, add_zero]
    · have hne : γ j ≠ ξ j := fun e => h.ne' (congrArg ZMod.val e)
      rw [ite_eq_right (fun c => hne c.2), ite_eq_right (fun c => not_lt.2 h.le c.2),
        ite_eq_left ⟨hA, h⟩, zero_add, zero_add]
  · rw [ite_eq_right hA, ite_eq_right (fun c => hA c.1), ite_eq_right (fun c => hA c.1),
      ite_eq_right (fun c => hA c.1), add_zero, add_zero]

/-- The digits of the coset: `x` below `j`, zeros from `j` on. -/
def zw (j : Fin d) (x : Fin d → ZMod m) : Fin d → ZMod m := fun k => if k < j then x k else 0

/-- `a^♭_j` on the coset of the point `x` (formula (4.1)). -/
def aflat (j : Fin d) (x : Fin d → ZMod m) (u : ZMod m) : ℂ :=
  ∑ γ with (∀ k, j < k → γ k = ξ k) ∧ γ j ≠ ξ j,
    hatF f γ * chF d m γ (zw j x) * GroupBasis.charZ m (γ j) u

theorem aflat_congr {j : Fin d} {x y : Fin d → ZMod m} (h : ∀ k, k < j → x k = y k) :
    aflat f ξ j x = aflat f ξ j y := by
  have e : zw j x = zw j y := by
    funext k
    unfold zw
    split_ifs with hk
    · exact h k hk
    · rfl
  funext u
  unfold aflat
  rw [e]

theorem chF_update_zw (j : Fin d) (x γ : Fin d → ZMod m) (v : ZMod m) :
    chF d m γ (update (zw j x) j v) = chF d m γ (zw j x) * GroupBasis.charZ m (γ j) v := by
  have e : update (zw j x) j v = zw j x + Pi.single j v := by
    funext k
    by_cases hk : k = j
    · subst hk
      rw [update_self, Pi.add_apply, Pi.single_eq_same]
      unfold zw
      rw [ite_eq_right (lt_irrefl _), zero_add]
    · rw [update_of_ne hk, Pi.add_apply, Pi.single_eq_of_ne hk, add_zero]
  rw [e]
  unfold chF
  rw [GroupBasis.charF_add_right, GroupBasis.charF_single]

/-- (4.1): `a_j = α_j e(ξ_j ·) + a_j^♭`. -/
theorem af_pelny (hm : 2 ≤ m) (j : Fin d) (x : Fin d → ZMod m) :
    af f (pelny hm j x ξ) =
      Pik f ξ j (zw j x) • GroupBasis.charZ m (ξ j) + aflat f ξ j x := by
  funext u
  have hz : (pelny hm j x ξ).z = zw j x := rfl
  have hj : (pelny hm j x ξ).j = j := rfl
  have hK : update (zw j x) j u ∈ (pelny hm j x ξ).K := (pelny hm j x ξ).update_mem_K u
  have hom : (pelny hm j x ξ).om = Finset.univ.filter fun γ => ∀ k, j < k → γ k = ξ k := by
    ext γ
    rw [mem_pelny_om, Finset.mem_filter]
    simp
  unfold af locf
  rw [hz, hj, ite_eq_left hK, hom]
  simp only [chF_update_zw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold Pik aflat
  rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have e2 : (∀ i : Fin d, (j : ℕ) ≤ (i : ℕ) → γ i = ξ i) ↔
      (∀ k, j < k → γ k = ξ k) ∧ γ j = ξ j := by
    constructor
    · exact fun h => ⟨fun k hk => h k (Fin.lt_def.1 hk).le, h j le_rfl⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases hi.eq_or_lt with h | h
      · rw [← Fin.ext h]
        exact h2
      · exact h1 i (Fin.lt_def.2 h)
  simp only [e2]
  by_cases hA : ∀ k, j < k → γ k = ξ k
  · rw [ite_eq_left hA]
    by_cases hB : γ j = ξ j
    · rw [ite_eq_left ⟨hA, hB⟩, ite_eq_right (fun c => c.2 hB), add_zero, hB, mul_assoc]
    · rw [ite_eq_right (fun c => hB c.2), ite_eq_left ⟨hA, hB⟩, zero_add, mul_assoc]
  · rw [ite_eq_right hA, ite_eq_right (fun c => hA c.1), ite_eq_right (fun c => hA c.1), add_zero]

theorem opD_sum' {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → ZMod m → ℂ) (M : ℕ)
    (u : ZMod m) :
    opD M (fun v => ∑ γ ∈ s, c γ * a γ v) u = ∑ γ ∈ s, c γ * opD M (a γ) u := by
  unfold opD
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun t _ => ?_
  ring

theorem chF_split' (hm : 2 ≤ m) (j : Fin d) {γ : Fin d → ZMod m} (x : Fin d → ZMod m)
    (hγ : ∀ k, j < k → γ k = ξ k) :
    chF d m (pelny hm j x ξ).n x * chF d m γ (zw j x) * GroupBasis.charZ m (γ j) (x j) =
      chF d m γ x := by
  have e : GroupBasis.charZ m (γ j) (x j) = chF d m γ (Pi.single j (x j)) :=
    (GroupBasis.charF_single (mm := fun _ : Fin d => m) γ j (x j)).symm
  rw [e]
  unfold chF GroupBasis.charF
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hn : (pelny hm j x ξ).n k = if j < k then ξ k else 0 := rfl
  rcases lt_trichotomy k j with hk | hk | hk
  · have hz : zw j x k = x k := ite_eq_left hk
    rw [hn, ite_eq_right (not_lt.2 hk.le), hz, Pi.single_eq_of_ne hk.ne]
    simp [GroupBasis.charZ]
  · subst hk
    have hz : zw k x k = 0 := ite_eq_right (lt_irrefl _)
    rw [hn, ite_eq_right (lt_irrefl _), hz, Pi.single_eq_same]
    simp [GroupBasis.charZ]
  · have hz : zw j x k = 0 := ite_eq_right (not_lt.2 hk.le)
    rw [hn, ite_eq_left hk, hz, Pi.single_eq_of_ne hk.ne', hγ k hk]
    simp [GroupBasis.charZ]

/-- `U_j^♭(M)`: the sum over `γ ∈ ω_j(ξ)` with `γ_j < M`, `γ_j ≠ ξ_j`. -/
def Ub (j : Fin d) (M : ℕ) (x : Fin d → ZMod m) : ℂ :=
  ∑ γ with ((∀ k, j < k → γ k = ξ k) ∧ γ j ≠ ξ j) ∧ (γ j).val < M, hatF f γ * chF d m γ x

theorem chF_mul_opD_aflat (hm : 2 ≤ m) (j : Fin d) (M : ℕ) (x : Fin d → ZMod m) :
    chF d m (pelny hm j x ξ).n x * opD M (aflat f ξ j x) (x j) = Ub f ξ j M x := by
  have e : aflat f ξ j x = fun v => ∑ γ with (∀ k, j < k → γ k = ξ k) ∧ γ j ≠ ξ j,
      (hatF f γ * chF d m γ (zw j x)) * GroupBasis.charZ m (γ j) v := rfl
  rw [e, opD_sum', Finset.mul_sum]
  unfold Ub
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ _ => ?_
  by_cases hA : ∀ k, j < k → γ k = ξ k
  · by_cases hB : γ j = ξ j
    · simp [eq_true hA, hB]
    · simp only [eq_true hA, ne_eq, hB, not_false_eq_true, true_and, and_true, ite_true]
      rw [opD_charZ]
      split_ifs
      · rw [← chF_split' ξ hm j x hA]
        ring
      · ring
  · simp [eq_false hA]

theorem Ub_dminus (j : Fin d) (x : Fin d → ZMod m) :
    Ub f ξ j (ξ j).val x = Dminus f ξ j x := by
  unfold Ub Dminus
  refine Finset.sum_congr (Finset.filter_congr fun γ _ => ?_) fun _ _ => rfl
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · exact fun h => ⟨⟨h.1, fun e => h.2.ne (congrArg ZMod.val e)⟩, h.2⟩

/-- `|a^♭_j(u_j(x))| = |Δ_j f(x)|`. -/
theorem norm_aflat (hm : 2 ≤ m) (j : Fin d) (x : Fin d → ZMod m) :
    ‖aflat f ξ j x (x j)‖ = ‖Dminus f ξ j x + Dplus f ξ j x‖ := by
  have h : chF d m (pelny hm j x ξ).n x * aflat f ξ j x (x j) =
      Dminus f ξ j x + Dplus f ξ j x := by
    unfold aflat
    rw [Finset.mul_sum]
    have e : ∑ γ with (∀ k, j < k → γ k = ξ k) ∧ γ j ≠ ξ j,
        chF d m (pelny hm j x ξ).n x * (hatF f γ * chF d m γ (zw j x) * GroupBasis.charZ m (γ j) (x j)) =
        ∑ γ with (∀ k, j < k → γ k = ξ k) ∧ γ j ≠ ξ j, hatF f γ * chF d m γ x := by
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [← chF_split' ξ hm j x (Finset.mem_filter.1 hγ).2.1]
      ring
    rw [e]
    unfold Dminus Dplus
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    by_cases hA : ∀ k, j < k → γ k = ξ k
    · rcases lt_trichotomy (γ j).val (ξ j).val with h | h | h
      · have hne : γ j ≠ ξ j := fun e => h.ne (congrArg ZMod.val e)
        rw [ite_eq_left ⟨hA, hne⟩, ite_eq_left ⟨hA, h⟩,
          ite_eq_right (fun c => not_lt.2 h.le c.2), add_zero]
      · have he : γ j = ξ j := ZMod.val_injective m h
        rw [ite_eq_right (fun c => c.2 he), ite_eq_right (fun c => h.not_lt c.2),
          ite_eq_right (fun c => h.not_gt c.2), add_zero]
      · have hne : γ j ≠ ξ j := fun e => h.ne' (congrArg ZMod.val e)
        rw [ite_eq_left ⟨hA, hne⟩, ite_eq_right (fun c => not_lt.2 h.le c.2),
          ite_eq_left ⟨hA, h⟩, zero_add]
    · rw [ite_eq_right (fun c => hA c.1), ite_eq_right (fun c => hA c.1),
        ite_eq_right (fun c => hA c.1), add_zero]
  rw [← h, norm_mul, norm_chF, one_mul]

/-! ## Tiles over a point -/

/-- The tile of level `j` and height `h` over the point `x`, with `ξ ∈ ω`. -/
def plytka (hm : 2 ≤ m) (j : Fin d) (h : ℕ) (x ξ : Fin d → ZMod m) (hh : h ≤ lisc (x j)) :
    Kafel d m where
  two_le := hm
  j := j
  h := h
  i := idx h (x j)
  z := (pelny hm j x ξ).z
  n := (pelny hm j x ξ).n
  hz := (pelny hm j x ξ).hz
  hn := (pelny hm j x ξ).hn
  hne := ⟨x j, mem_arc.2 rfl⟩
  hmin := minimal_iff_le_lisc.2 hh

theorem mem_plytka_S {hm : 2 ≤ m} {j : Fin d} {h : ℕ} {x ξ y : Fin d → ZMod m}
    {hh : h ≤ lisc (x j)} :
    y ∈ (plytka hm j h x ξ hh).S ↔ (∀ k, k < j → y k = x k) ∧ idx h (y j) = idx h (x j) := by
  rw [Kafel.mem_S, mem_arc]
  refine and_congr (forall₂_congr fun k hk => ?_) Iff.rfl
  have e : (plytka hm j h x ξ hh).z k = x k := ite_eq_left hk
  rw [e]

theorem mem_plytka_om {hm : 2 ≤ m} {j : Fin d} {h : ℕ} {x ξ γ : Fin d → ZMod m}
    {hh : h ≤ lisc (x j)} : γ ∈ (plytka hm j h x ξ hh).om ↔ ∀ k, j < k → γ k = ξ k :=
  mem_pelny_om (hm := hm) (x := x)

theorem self_mem_plytka {hm : 2 ≤ m} {j : Fin d} {h : ℕ} {x ξ : Fin d → ZMod m}
    {hh : h ≤ lisc (x j)} : x ∈ (plytka hm j h x ξ hh).S :=
  mem_plytka_S.2 ⟨fun _ _ => rfl, rfl⟩

theorem h_le_lisc {p : Kafel d m} {x : Fin d → ZMod m} (hx : x ∈ p.S) : p.h ≤ lisc (x p.j) := by
  have hi : idx p.h (x p.j) = p.i := mem_arc.1 (Kafel.mem_S.1 hx).2
  refine minimal_iff_le_lisc.1 ?_
  rw [hi]
  exact p.hmin

theorem eq_plytka {p : Kafel d m} {x ξ : Fin d → ZMod m} (hx : x ∈ p.S) (hξ : ξ ∈ p.om)
    {j : Fin d} {h : ℕ} (hj : p.j = j) (hh : p.h = h) (hl : h ≤ lisc (x j)) :
    p = plytka p.two_le j h x ξ hl := by
  subst hj hh
  have hx' : x ∈ (plytka p.two_le p.j p.h x ξ hl).S := self_mem_plytka
  have hξ' : ξ ∈ (plytka p.two_le p.j p.h x ξ hl).om := mem_plytka_om.2 fun _ _ => rfl
  have hi : p.i = idx p.h (x p.j) := (mem_arc.1 (Kafel.mem_S.1 hx).2).symm
  exact Kafel.ext rfl rfl hi
    (Kafel.z_eq rfl (p.S_subset_K hx) (Kafel.S_subset_K _ hx'))
    (Kafel.n_eq rfl hξ hξ')

theorem plytka_le {hm : 2 ≤ m} {j j' : Fin d} {h h' : ℕ} {x ξ : Fin d → ZMod m}
    {hh : h ≤ lisc (x j)} {hh' : h' ≤ lisc (x j')} (hle : j' < j ∨ (j' = j ∧ h' ≤ h)) :
    plytka hm j h x ξ hh ≤ plytka hm j' h' x ξ hh' := by
  have hjj : j' ≤ j := by
    rcases hle with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  refine ⟨fun y hy => ?_, fun γ hγ => ?_⟩
  · rw [mem_plytka_S] at hy ⊢
    refine ⟨fun k hk => hy.1 k (hk.trans_le hjj), ?_⟩
    rcases hle with h1 | ⟨h1, h2⟩
    · rw [hy.1 _ h1]
    · subst h1
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h2
      rw [← idx_add_div h' t (y j'), ← idx_add_div h' t (x j'), ← ht, hy.2]
  · rw [mem_plytka_om] at hγ ⊢
    exact fun k hk => hγ k (hjj.trans_lt hk)

/-! ## Step 1: the sets `R_p` -/

/-- `R_p`: the points of `S_p` over which `p` is the smallest tile of the tree. -/
def Rcell (Tr : Finset (Kafel d m)) (p : Kafel d m) : Finset (Fin d → ZMod m) :=
  Finset.univ.filter fun x => x ∈ p.S ∧ ∀ q ∈ Tr, x ∈ q.S → p ≤ q

theorem mem_Rcell {Tr : Finset (Kafel d m)} {p : Kafel d m} {x : Fin d → ZMod m} :
    x ∈ Rcell Tr p ↔ x ∈ p.S ∧ ∀ q ∈ Tr, x ∈ q.S → p ≤ q := by
  simp [Rcell]

theorem porown {Tr : Finset (Kafel d m)} {pT : Kafel d m} {ξ : Fin d → ZMod m}
    (hT : CompactVariation.Drzewo Tr pT ξ) {x : Fin d → ZMod m} {p q : Kafel d m} (hp : p ∈ Tr) (hq : q ∈ Tr)
    (hxp : x ∈ p.S) (hxq : x ∈ q.S) : p ≤ q ∨ q ≤ p :=
  Kafel.comparable p q ⟨x, Finset.mem_inter.2 ⟨hxp, hxq⟩⟩
    ⟨ξ, Finset.mem_inter.2 ⟨hT.mem_om hp, hT.mem_om hq⟩⟩

theorem exists_dol {Tr : Finset (Kafel d m)} {pT : Kafel d m} {ξ : Fin d → ZMod m}
    (hT : CompactVariation.Drzewo Tr pT ξ) {x : Fin d → ZMod m} (h : ∃ p ∈ Tr, x ∈ p.S) :
    ∃ p ∈ Tr, x ∈ Rcell Tr p := by
  classical
  have hne : (Tr.filter fun p => x ∈ p.S).Nonempty := by
    obtain ⟨p, hp, hx⟩ := h
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hx⟩⟩
  obtain ⟨p, hp⟩ := Finset.exists_minimal hne
  have hp1 := Finset.mem_filter.1 hp.1
  refine ⟨p, hp1.1, mem_Rcell.2 ⟨hp1.2, fun q hq hxq => ?_⟩⟩
  rcases porown hT hp1.1 hq hp1.2 hxq with h | h
  · exact h
  · exact hp.2 (Finset.mem_filter.2 ⟨hq, hxq⟩) h

theorem exists_gora {Tr : Finset (Kafel d m)} {pT : Kafel d m} {ξ : Fin d → ZMod m}
    (hT : CompactVariation.Drzewo Tr pT ξ) {x : Fin d → ZMod m} (h : ∃ p ∈ Tr, x ∈ p.S) :
    ∃ t ∈ Tr, x ∈ t.S ∧ ∀ q ∈ Tr, x ∈ q.S → q ≤ t := by
  classical
  have hne : (Tr.filter fun p => x ∈ p.S).Nonempty := by
    obtain ⟨p, hp, hx⟩ := h
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hx⟩⟩
  obtain ⟨p, hp⟩ := Finset.exists_maximal hne
  have hp1 := Finset.mem_filter.1 hp.1
  refine ⟨p, hp1.1, hp1.2, fun q hq hxq => ?_⟩
  rcases porown hT hq hp1.1 hxq hp1.2 with h | h
  · exact h
  · exact hp.2 (Finset.mem_filter.2 ⟨hq, hxq⟩) h

theorem Rcell_inj {Tr : Finset (Kafel d m)} {p q : Kafel d m} {x : Fin d → ZMod m} (hp : p ∈ Tr)
    (hq : q ∈ Tr) (hxp : x ∈ Rcell Tr p) (hxq : x ∈ Rcell Tr q) : p = q := by
  rw [mem_Rcell] at hxp hxq
  exact le_antisymm (hxp.2 q hq hxq.1) (hxq.2 p hp hxp.1)

/-! ## Cosets -/

/-- The cardinality of a fibre of `y ↦ y_j` on the coset `K_p`. -/
def wl (p : Kafel d m) : ℕ := (p.K.filter fun y => y p.j = 0).card

theorem suma_warstwy (p : Kafel d m) (g : ZMod m → ℝ) :
    ∑ y ∈ p.K, g (y p.j) = (wl p : ℝ) * ∑ u, g u := by
  have hK : ∀ y ∈ p.K, ∀ v : ZMod m, update y p.j v ∈ p.K := fun y hy v =>
    Kafel.mem_K.2 fun k hk => by rw [update_of_ne hk.ne, Kafel.mem_K.1 hy k hk]
  have hc : ∀ u : ZMod m, (p.K.filter fun y => y p.j = u).card = wl p := by
    intro u
    refine Finset.card_nbij' (fun y => update y p.j 0) (fun y => update y p.j u) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      exact ⟨hK y hy.1 _, update_self _ _ _⟩
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      exact ⟨hK y hy.1 _, update_self _ _ _⟩
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy
      simp only [update_idem]
      rw [← hy.2, update_eq_self]
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy
      simp only [update_idem]
      rw [← hy.2, update_eq_self]
  rw [← Finset.sum_fiberwise p.K (fun y => y p.j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.sum_const, hc,
    nsmul_eq_mul]

theorem suma_warstwy_zb (p : Kafel d m) (B : Finset (ZMod m)) (g : ZMod m → ℝ) :
    ∑ y ∈ p.K with y p.j ∈ B, g (y p.j) = (wl p : ℝ) * ∑ u ∈ B, g u := by
  rw [Finset.sum_filter, suma_warstwy p fun u => if u ∈ B then g u else 0, Finset.sum_ite_mem,
    Finset.univ_inter]

theorem S_eq_filter (p : Kafel d m) : p.S = p.K.filter fun y => y p.j ∈ arc m p.h p.i := by
  ext y
  rw [Finset.mem_filter, Kafel.mem_S, Kafel.mem_K]

theorem Sst_eq_filter (p : Kafel d m) : p.Sst = p.K.filter fun y => y p.j ∈ arcStar m p.h p.i := by
  ext y
  rw [Finset.mem_filter, Kafel.mem_Sst, Kafel.mem_K]

theorem card_warstwy_zb (p : Kafel d m) (B : Finset (ZMod m)) :
    (p.K.filter fun y => y p.j ∈ B).card = wl p * B.card := by
  have h := suma_warstwy_zb p B fun _ => (1 : ℝ)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- **Step 1**: `|S_p| ≤ 3 |R_p|` when `R_p ≠ ∅`. -/
theorem card_S_le {Tr : Finset (Kafel d m)} {pT : Kafel d m} {ξ : Fin d → ZMod m}
    (hT : CompactVariation.Drzewo Tr pT ξ) {p : Kafel d m} (hp : p ∈ Tr) (hR : (Rcell Tr p).Nonempty) :
    p.S.card ≤ 3 * (Rcell Tr p).card := by
  obtain ⟨x0, hx0⟩ := hR
  rw [mem_Rcell] at hx0
  obtain ⟨hx0p, hx0min⟩ := hx0
  have hξp := hT.mem_om hp
  have hhl := h_le_lisc hx0p
  have hpe := eq_plytka hx0p hξp rfl rfl hhl
  have hi0 : idx p.h (x0 p.j) = p.i := mem_arc.1 (Kafel.mem_S.1 hx0p).2
  -- a tile of the tree over `y ∈ S_p` which is not `≥ p` lies below `p`
  have hbelow : ∀ y ∈ p.S, ∀ q ∈ Tr, y ∈ q.S → ¬ p ≤ q →
      q ≤ p ∧ (p.j < q.j ∨ (p.j = q.j ∧ p.h < q.h)) := by
    intro y hy q hq hyq hn
    have hqp : q ≤ p := (porown hT hp hq hy hyq).resolve_left hn
    refine ⟨hqp, ?_⟩
    rcases (Kafel.j_le hqp).lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have hle : p.h ≤ q.h := Kafel.h_le_of h.symm hqp.1
      rcases hle.lt_or_eq with h' | h'
      · exact h'
      · exfalso
        have hyp := h_le_lisc hy
        have e1 := eq_plytka hy hξp rfl rfl hyp
        have e2 := eq_plytka hyq (hT.mem_om hq) h.symm h'.symm hyp
        have : q = p := e2.trans e1.symm
        exact hn this.ge
  by_cases hc : 2 ≤ (arc m p.h p.i).card
  · -- the tile is not a leaf
    set c0 := idx (p.h + 1) (x0 p.j) with hc0
    have hdiv : c0 / 2 = p.i := by
      have := idx_add_div p.h 1 (x0 p.j)
      rw [pow_one] at this
      rw [hc0, this, hi0]
    have hc1 : 2 * p.i ≤ c0 := by omega
    have hc2 : c0 ≤ 2 * p.i + 1 := by omega
    have hsub : (p.K.filter fun y => y p.j ∈ arc m (p.h + 1) c0) ⊆ Rcell Tr p := by
      intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨hyK, hyc⟩ := hy
      have hyi : idx p.h (y p.j) = p.i := by
        have := idx_add_div p.h 1 (y p.j)
        rw [pow_one, mem_arc.1 hyc, hdiv] at this
        exact this.symm
      have hyS : y ∈ p.S := Kafel.mem_S.2 ⟨Kafel.mem_K.1 hyK, mem_arc.2 hyi⟩
      refine mem_Rcell.2 ⟨hyS, fun q hq hyq => ?_⟩
      by_contra hn
      obtain ⟨hqp, hlev⟩ := hbelow y hyS q hq hyq hn
      have hch : p.h + 1 ≤ lisc (y p.j) := by
        have : p.h < lisc (y p.j) := by
          refine two_le_card_iff_lt_lisc.1 ?_
          rw [hyi]
          exact hc
        omega
      set ch : Kafel d m := plytka p.two_le p.j (p.h + 1) y ξ hch with hchdef
      have hqch : q ≤ ch := by
        have e := eq_plytka hyq (hT.mem_om hq) rfl rfl (h_le_lisc hyq)
        rw [e]
        refine plytka_le ?_
        rcases hlev with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2⟩
      have hchp : ch ≤ p := by
        have e := eq_plytka hyS hξp rfl rfl (h_le_lisc hyS)
        conv_rhs => rw [e]
        exact plytka_le (Or.inr ⟨rfl, Nat.le_succ _⟩)
      have hchT : ch ∈ Tr := hT.1 q hq p hp ch hqch hchp
      have hx0ch : x0 ∈ ch.S := by
        refine mem_plytka_S.2 ⟨fun k hk => ?_, ?_⟩
        · rw [(Kafel.mem_S.1 hx0p).1 k hk, (Kafel.mem_S.1 hyS).1 k hk]
        · rw [mem_arc.1 hyc]
      have h1 := hx0min ch hchT hx0ch
      have h2 : p.h + 1 ≤ p.h := Kafel.h_le_of (p := p) (p' := ch) rfl h1.1
      omega
    have h1 := card_warstwy_zb p (arc m (p.h + 1) c0)
    have h2 := card_warstwy_zb p (arc m p.h p.i)
    rw [← S_eq_filter] at h2
    have h3 := card_arc_le_three_mul_child hc hc1 hc2
    have h4 := Finset.card_le_card hsub
    calc p.S.card = wl p * (arc m p.h p.i).card := h2
      _ ≤ wl p * (3 * (arc m (p.h + 1) c0).card) := Nat.mul_le_mul_left _ h3
      _ = 3 * (wl p * (arc m (p.h + 1) c0).card) := by ring
      _ ≤ 3 * (Rcell Tr p).card := by
        rw [← h1]
        exact Nat.mul_le_mul_left _ h4
  · -- the tile is a leaf
    have hsub : p.S ⊆ Rcell Tr p := by
      intro y hy
      refine mem_Rcell.2 ⟨hy, fun q hq hyq => ?_⟩
      by_contra hn
      obtain ⟨hqp, hlev⟩ := hbelow y hy q hq hyq hn
      have hyj : y p.j = x0 p.j :=
        Finset.card_le_one.1 (show (arc m p.h p.i).card ≤ 1 by omega) _ (Kafel.mem_S.1 hy).2 _
          (Kafel.mem_S.1 hx0p).2
      have hyi : idx p.h (y p.j) = p.i := mem_arc.1 (Kafel.mem_S.1 hy).2
      have hleaf : lisc (y p.j) ≤ p.h := by
        by_contra h
        rw [not_le] at h
        have := two_le_card_iff_lt_lisc.2 h
        rw [hyi] at this
        exact hc this
      rcases hlev with hlt | ⟨h1, h2⟩
      swap
      · have h3 := h_le_lisc hyq
        rw [← h1] at h3
        omega
      have hj1 : (p.j : ℕ) + 1 < d := by
        have h1 := Fin.lt_def.1 hlt
        have h2 := q.j.isLt
        omega
      set j1 : Fin d := ⟨(p.j : ℕ) + 1, hj1⟩ with hj1def
      have hpj1 : p.j < j1 := Fin.lt_def.2 (by simp [hj1def])
      set fl : Kafel d m := plytka p.two_le j1 0 y ξ (Nat.zero_le _) with hfl
      have hqfl : q ≤ fl := by
        have e := eq_plytka hyq (hT.mem_om hq) rfl rfl (h_le_lisc hyq)
        rw [e]
        refine plytka_le ?_
        have : j1 ≤ q.j := Fin.le_def.2 (by
          have := Fin.lt_def.1 hlt
          simp only [hj1def]
          omega)
        rcases this.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, Nat.zero_le _⟩
      have hflp : fl ≤ p := by
        have e := eq_plytka hy hξp rfl rfl (h_le_lisc hy)
        conv_rhs => rw [e]
        exact plytka_le (Or.inl hpj1)
      have hflT : fl ∈ Tr := hT.1 q hq p hp fl hqfl hflp
      have hx0fl : x0 ∈ fl.S := by
        refine mem_plytka_S.2 ⟨fun k hk => ?_, by rw [idx_zero, idx_zero]⟩
        have hk' : k ≤ p.j := Fin.le_def.2 (by
          have := Fin.lt_def.1 hk
          simp only [hj1def] at this
          omega)
        rcases hk'.lt_or_eq with h | h
        · rw [(Kafel.mem_S.1 hx0p).1 k h, (Kafel.mem_S.1 hy).1 k h]
        · rw [h, hyj]
      have h1 := hx0min fl hflT hx0fl
      exact absurd (Kafel.j_le h1) (not_le.2 hpj1)
    have := Finset.card_le_card hsub
    omega

/-! ## Step 2: `U_j` -/

/-- `U_j(M)`: the contribution of level `j` to `C_N^T f(x)`. -/
def Uj (f : (Fin d → ZMod m) → ℂ) (Tr : Finset (Kafel d m)) (x : Fin d → ZMod m) (j : Fin d)
    (M : ℕ) : ℂ :=
  ∑ p ∈ Tr with x ∈ p.S ∧ p.j = j, Tp f p M x

theorem CP_eq_sum {Tr : Finset (Kafel d m)} {pT : Kafel d m} {ξ : Fin d → ZMod m}
    (hT : CompactVariation.Drzewo Tr pT ξ) (N x : Fin d → ZMod m) :
    CP Tr f N x = ∑ j : Fin d, if lv ξ N ≤ (j : ℕ) + 1 then Uj f Tr x j (N j).val else 0 := by
  unfold CP Uj
  rw [← Finset.sum_fiberwise _ (fun p : Kafel d m => p.j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hom : ∀ p ∈ Tr, p.j = j → (N ∈ p.om ↔ lv ξ N ≤ (j : ℕ) + 1) := by
    intro p hp hj
    rw [← agree_iff_lv, Kafel.mem_om, hj]
    refine forall₂_congr fun k hk => ?_
    rw [Kafel.mem_om.1 (hT.mem_om hp) k (by rw [hj]; exact hk)]
  rw [Finset.filter_filter]
  split_ifs with h
  · refine Finset.sum_congr (Finset.filter_congr fun p hp => ?_) fun p hp => ?_
    · constructor
      · exact fun c => ⟨c.1.1, c.2⟩
      · exact fun c => ⟨⟨c.1, (hom p hp c.2).2 h⟩, c.2⟩
    · rw [(Finset.mem_filter.1 hp).2.2]
  · rw [Finset.filter_false_of_mem, Finset.sum_empty]
    exact fun p hp c => h ((hom p hp c.2).1 c.1.2)

theorem CP_eq_zero_of_not_om {Tr : Finset (Kafel d m)} {p : Kafel d m} {x N : Fin d → ZMod m}
    (hx : x ∈ Rcell Tr p) (hN : N ∉ p.om) : CP Tr f N x = 0 := by
  unfold CP
  rw [Finset.filter_false_of_mem, Finset.sum_empty]
  intro q hq c
  exact hN (((mem_Rcell.1 hx).2 q hq c.1).2 c.2)

/-- Partial telescoping sum: `E^h_M` for `h ≤ lisc u`, and `D_M` beyond the leaf. -/
def Phi (a : ZMod m → ℂ) (u : ZMod m) (M h : ℕ) : ℂ :=
  if h ≤ lisc u then opE h M a u else opD M a u

theorem sum_Icc_sub (g : ℕ → ℂ) {a b : ℕ} (h : a ≤ b + 1) :
    ∑ t ∈ Finset.Icc a b, (g (t + 1) - g t) = g (b + 1) - g a := by
  rw [← Finset.Ico_add_one_right_eq_Icc a b, Finset.sum_Ico_eq_sum_range]
  have := Finset.sum_range_sub (fun k => g (a + k)) (b + 1 - a)
  simp only [add_zero] at this
  rw [show a + (b + 1 - a) = b + 1 by omega] at this
  exact this

theorem Uj_eq_zero {Tr : Finset (Kafel d m)} {x : Fin d → ZMod m} {p t : Kafel d m}
    (hbot : ∀ q ∈ Tr, x ∈ q.S → p ≤ q) (htop : ∀ q ∈ Tr, x ∈ q.S → q ≤ t) {j : Fin d}
    (hj : j < t.j ∨ p.j < j) (M : ℕ) : Uj f Tr x j M = 0 := by
  unfold Uj
  rw [Finset.filter_false_of_mem, Finset.sum_empty]
  rintro q hq ⟨hxq, rfl⟩
  rcases hj with h | h
  · exact absurd (Kafel.j_le (htop q hq hxq)) (not_le.2 h)
  · exact absurd (Kafel.j_le (hbot q hq hxq)) (not_le.2 h)

/-- Telescoping at one level `t.j ≤ j ≤ p.j`. -/
theorem Uj_eq (hm : 2 ≤ m) {Tr : Finset (Kafel d m)} {pT : Kafel d m} {ξ : Fin d → ZMod m}
    (hT : CompactVariation.Drzewo Tr pT ξ) {x : Fin d → ZMod m} {p t : Kafel d m} (hp : p ∈ Tr) (ht : t ∈ Tr)
    (hxp : x ∈ p.S) (hxt : x ∈ t.S) (hbot : ∀ q ∈ Tr, x ∈ q.S → p ≤ q)
    (htop : ∀ q ∈ Tr, x ∈ q.S → q ≤ t) {j : Fin d} (h1 : t.j ≤ j) (h2 : j ≤ p.j) (M : ℕ) :
    Uj f Tr x j M = chF d m (pelny hm j x ξ).n x *
      (Phi (af f (pelny hm j x ξ)) (x j) M ((if j = p.j then p.h else lisc (x j)) + 1) -
        Phi (af f (pelny hm j x ξ)) (x j) M (if j = t.j then t.h else 0)) := by
  classical
  set lo := if j = t.j then t.h else 0 with hlo
  set up := if j = p.j then p.h else lisc (x j) with hup
  set a := af f (pelny hm j x ξ) with ha
  have hpl : p.h ≤ lisc (x p.j) := h_le_lisc hxp
  have htl : t.h ≤ lisc (x t.j) := h_le_lisc hxt
  have hpe := eq_plytka hxp (hT.mem_om hp) rfl rfl hpl
  have hte := eq_plytka hxt (hT.mem_om ht) rfl rfl htl
  have hupl : up ≤ lisc (x j) := by
    rw [hup]
    split_ifs with h
    · rw [h]
      exact hpl
    · exact le_rfl
  have hloup : lo ≤ up := by
    rw [hlo]
    split_ifs with h
    · rw [hup]
      split_ifs with h'
      · have e : t.j = p.j := h.symm.trans h'
        exact Kafel.h_le_of e.symm (hbot t ht hxt).1
      · rw [h]
        exact htl
    · exact Nat.zero_le _
  set g : ℕ → ℂ := fun k => chF d m (pelny hm j x ξ).n x * (Phi a (x j) M (k + 1) -
    Phi a (x j) M k) with hg
  -- the tile of height `k` at level `j`
  have hmem : ∀ k, lo ≤ k → ∀ hk : k ≤ lisc (x j), k ≤ up → plytka hm j k x ξ hk ∈ Tr := by
    intro k hk1 hk hk2
    refine hT.1 p hp t ht _ ?_ ?_
    · conv_lhs => rw [hpe]
      refine plytka_le ?_
      rcases h2.lt_or_eq with h | h
      · exact Or.inl h
      · rw [hup, ite_eq_left h] at hk2
        exact Or.inr ⟨h, hk2⟩
    · conv_rhs => rw [hte]
      refine plytka_le ?_
      rcases h1.lt_or_eq with h | h
      · exact Or.inl h
      · rw [hlo, ite_eq_left h.symm] at hk1
        exact Or.inr ⟨h, hk1⟩
  have hterm : ∀ k, ∀ hk : k ≤ lisc (x j), Tp f (plytka hm j k x ξ hk) M x = g k := by
    intro k hk
    have hS : x ∈ (plytka hm j k x ξ hk).S := self_mem_plytka
    have e1 : af f (plytka hm j k x ξ hk) = a := rfl
    have e3 : (2 ≤ (arc m k (idx k (x j))).card) = (k < lisc (x j)) :=
      propext two_le_card_iff_lt_lisc
    have eΦ : Phi a (x j) M k = opE k M a (x j) := ite_eq_left hk
    have eΦ1 : Phi a (x j) M (k + 1) =
        if k < lisc (x j) then opE (k + 1) M a (x j) else opD M a (x j) := by
      unfold Phi
      exact if_congr (Nat.add_one_le_iff) rfl rfl
    have e2 : Tp f (plytka hm j k x ξ hk) M x =
        chF d m (pelny hm j x ξ).n x *
          ((if 2 ≤ (arc m k (idx k (x j))).card then opE (k + 1) M a (x j)
            else opD M a (x j)) - opE k M a (x j)) := by
      unfold Tp
      rw [ite_eq_left hS, e1]
      rfl
    rw [e2]
    simp only [hg, eΦ, eΦ1, e3]
  have hsum : Uj f Tr x j M = ∑ k ∈ Finset.Icc lo up, g k := by
    unfold Uj
    symm
    refine Finset.sum_bij
      (fun k hk => plytka hm j k x ξ ((Finset.mem_Icc.1 hk).2.trans hupl))
      (fun k hk => ?_) (fun k hk k' hk' e => ?_) (fun q hq => ?_)
      (fun k hk => (hterm k _).symm)
    · have hk' := Finset.mem_Icc.1 hk
      exact Finset.mem_filter.2 ⟨hmem k hk'.1 _ hk'.2, self_mem_plytka, rfl⟩
    · exact congrArg Kafel.h e
    · rw [Finset.mem_filter] at hq
      obtain ⟨hq, hxq, hqj⟩ := hq
      have hql : q.h ≤ lisc (x j) := by
        have := h_le_lisc hxq
        rwa [hqj] at this
      have hk1 : lo ≤ q.h := by
        rw [hlo]
        split_ifs with h
        · have e : q.j = t.j := hqj.trans h
          exact Kafel.h_le_of e (htop q hq hxq).1
        · exact Nat.zero_le _
      have hk2 : q.h ≤ up := by
        rw [hup]
        split_ifs with h
        · have e : p.j = q.j := h.symm.trans hqj.symm
          exact Kafel.h_le_of e (hbot q hq hxq).1
        · exact hql
      exact ⟨q.h, Finset.mem_Icc.2 ⟨hk1, hk2⟩, (eq_plytka hxq (hT.mem_om hq) hqj rfl hql).symm⟩
  rw [hsum]
  simp only [hg]
  rw [← Finset.mul_sum, sum_Icc_sub (fun k => Phi a (x j) M k) (hloup.trans (Nat.le_succ _))]

/-! ## Step 4: the majorant -/

/-- `I_j(y)`: the leaf of level `j - 1` and the full pair of level `j` over `y` lie in the tree. -/
def Ij (hm : 2 ≤ m) (Tr : Finset (Kafel d m)) (ξ : Fin d → ZMod m) (j : Fin d)
    (y : Fin d → ZMod m) : Prop :=
  (∃ q ∈ Tr, (q.j : ℕ) + 1 = (j : ℕ) ∧ q.h = lisc (y q.j) ∧ y ∈ q.S) ∧ pelny hm j y ξ ∈ Tr

theorem Ij_congr (hm : 2 ≤ m) {Tr : Finset (Kafel d m)} {ξ : Fin d → ZMod m} {j : Fin d}
    {x y : Fin d → ZMod m} (h : ∀ k, k < j → x k = y k) :
    Ij hm Tr ξ j x ↔ Ij hm Tr ξ j y := by
  have key : ∀ x y : Fin d → ZMod m, (∀ k, k < j → x k = y k) →
      Ij hm Tr ξ j x → Ij hm Tr ξ j y := by
    intro x y h ⟨⟨q, hq, hqj, hqh, hxq⟩, hfl⟩
    have hlt : q.j < j := Fin.lt_def.2 (by omega)
    have hyq : y ∈ q.S := by
      rw [Kafel.mem_S] at hxq ⊢
      refine ⟨fun k hk => ?_, ?_⟩
      · rw [← h k (hk.trans hlt)]
        exact hxq.1 k hk
      · rw [← h _ hlt]
        exact hxq.2
    have e : pelny hm j x ξ = pelny hm j y ξ := by
      refine Kafel.ext rfl rfl rfl ?_ rfl
      funext k
      change (if k < j then x k else 0) = (if k < j then y k else 0)
      split_ifs with hk
      · exact h k hk
      · rfl
    exact ⟨⟨q, hq, hqj, by rw [hqh, h _ hlt], hyq⟩, e ▸ hfl⟩
  exact ⟨key x y h, key y x fun k hk => (h k hk).symm⟩

/-- On `R_p` the condition `I_j` holds exactly for the levels `c < j ≤ i`. -/
theorem Ij_iff (hm : 2 ≤ m) {Tr : Finset (Kafel d m)} {pT : Kafel d m} {ξ : Fin d → ZMod m}
    (hT : CompactVariation.Drzewo Tr pT ξ) {y : Fin d → ZMod m} {p t : Kafel d m} (hp : p ∈ Tr) (ht : t ∈ Tr)
    (hyp : y ∈ p.S) (hyt : y ∈ t.S) (hbot : ∀ q ∈ Tr, y ∈ q.S → p ≤ q)
    (htop : ∀ q ∈ Tr, y ∈ q.S → q ≤ t) (j : Fin d) :
    Ij hm Tr ξ j y ↔ t.j < j ∧ j ≤ p.j := by
  have hpl : p.h ≤ lisc (y p.j) := h_le_lisc hyp
  have htl : t.h ≤ lisc (y t.j) := h_le_lisc hyt
  have hpe := eq_plytka hyp (hT.mem_om hp) rfl rfl hpl
  have hte := eq_plytka hyt (hT.mem_om ht) rfl rfl htl
  have hyfl : y ∈ (pelny hm j y ξ).S := mem_pelny_S.2 fun _ _ => rfl
  constructor
  · rintro ⟨⟨q, hq, hqj, _, hyq⟩, hfl⟩
    have h1 : j ≤ p.j := Kafel.j_le (hbot _ hfl hyfl)
    have h2 : t.j ≤ q.j := Kafel.j_le (htop q hq hyq)
    refine ⟨Fin.lt_def.2 ?_, h1⟩
    have := Fin.le_def.1 h2
    omega
  · rintro ⟨h1, h2⟩
    have h1' := Fin.lt_def.1 h1
    have hj0 : (j : ℕ) - 1 < d := by have := j.isLt; omega
    set j0 : Fin d := ⟨(j : ℕ) - 1, hj0⟩ with hj0def
    have hj0j : j0 < j := Fin.lt_def.2 (by simp only [hj0def]; omega)
    have htj0 : t.j ≤ j0 := Fin.le_def.2 (by simp only [hj0def]; omega)
    have hmemq : plytka hm j0 (lisc (y j0)) y ξ le_rfl ∈ Tr := by
      refine hT.1 p hp t ht _ ?_ ?_
      · conv_lhs => rw [hpe]
        exact plytka_le (Or.inl (hj0j.trans_le h2))
      · conv_rhs => rw [hte]
        refine plytka_le ?_
        rcases htj0.lt_or_eq with h | h
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          rw [← h]
          exact htl
    have hmemf : plytka hm j 0 y ξ (Nat.zero_le _) ∈ Tr := by
      refine hT.1 p hp t ht _ ?_ ?_
      · conv_lhs => rw [hpe]
        refine plytka_le ?_
        rcases h2.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, Nat.zero_le _⟩
      · conv_rhs => rw [hte]
        exact plytka_le (Or.inl h1)
    refine ⟨⟨_, hmemq, ?_, rfl, self_mem_plytka⟩, ?_⟩
    · change (j : ℕ) - 1 + 1 = (j : ℕ)
      omega
    · have e := eq_pelny (plytka hm j 0 y ξ (Nat.zero_le _)) rfl self_mem_plytka
        (mem_plytka_om.2 fun _ _ => rfl)
      rw [e] at hmemf
      exact hmemf

/-- The partial sum of the increments over the levels `< k`. -/
def Msum (D : Fin d → (Fin d → ZMod m) → ℂ) (k : ℕ) (x : Fin d → ZMod m) : ℂ :=
  ∑ j : Fin d, if (j : ℕ) < k then D j x else 0

theorem Msum_succ (D : Fin d → (Fin d → ZMod m) → ℂ) (j : Fin d) (x : Fin d → ZMod m) :
    Msum D ((j : ℕ) + 1) x = Msum D j x + D j x := by
  unfold Msum
  have h1 : D j x = ∑ i : Fin d, if i = j then D i x else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ j fun i => D i x, ite_eq_left (Finset.mem_univ _)]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    simp
  · have : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rw [ite_eq_right hij, add_zero]
    exact if_congr (by omega) rfl rfl

/-- The increments of `F_j` at the levels in `I_j`. -/
def DP (hm : 2 ≤ m) (f : (Fin d → ZMod m) → ℂ) (Tr : Finset (Kafel d m)) (ξ : Fin d → ZMod m)
    (j : Fin d) (y : Fin d → ZMod m) : ℂ :=
  open Classical in
  if Ij hm Tr ξ j y then conj (chF d m ξ y) * (Dminus f ξ j y + Dplus f ξ j y) else 0

/-- The increments of `conj ξ · Δ_j^-` at the levels in `I_j`. -/
def DM (hm : 2 ≤ m) (f : (Fin d → ZMod m) → ℂ) (Tr : Finset (Kafel d m)) (ξ : Fin d → ZMod m)
    (j : Fin d) (y : Fin d → ZMod m) : ℂ :=
  open Classical in
  if Ij hm Tr ξ j y then conj (chF d m ξ y) * Dminus f ξ j y else 0

theorem sum_om_congr {j : Fin d} (s : Finset (Fin d → ZMod m))
    (hs : ∀ γ ∈ s, ∀ k, j < k → γ k = ξ k) {x y : Fin d → ZMod m} (h : ∀ k, k ≤ j → x k = y k) :
    conj (chF d m ξ x) * ∑ γ ∈ s, hatF f γ * chF d m γ x =
      conj (chF d m ξ y) * ∑ γ ∈ s, hatF f γ * chF d m γ y := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [mul_left_comm, conj_mul_chF, mul_left_comm (conj (chF d m ξ y)), conj_mul_chF]
  refine congrArg _ (chF_congr fun i => ?_)
  rcases le_or_gt i j with hi | hi
  · exact Or.inl (h i hi)
  · right
    rw [Pi.sub_apply, hs γ hγ i hi, sub_self]

theorem DM_congr (hm : 2 ≤ m) (Tr : Finset (Kafel d m)) {j : Fin d} {x y : Fin d → ZMod m}
    (h : ∀ k, k ≤ j → x k = y k) : DM hm f Tr ξ j x = DM hm f Tr ξ j y := by
  classical
  unfold DM
  refine if_congr (Ij_congr hm fun k hk => h k hk.le) ?_ rfl
  unfold Dminus
  exact sum_om_congr f ξ _ (fun γ hγ => (Finset.mem_filter.1 hγ).2.1) h

theorem DP_congr (hm : 2 ≤ m) (Tr : Finset (Kafel d m)) {j : Fin d} {x y : Fin d → ZMod m}
    (h : ∀ k, k ≤ j → x k = y k) : DP hm f Tr ξ j x = DP hm f Tr ξ j y := by
  classical
  unfold DP
  refine if_congr (Ij_congr hm fun k hk => h k hk.le) ?_ rfl
  unfold Dminus Dplus
  rw [mul_add, mul_add]
  exact congrArg₂ (· + ·)
    (sum_om_congr f ξ _ (fun γ hγ => (Finset.mem_filter.1 hγ).2.1) h)
    (sum_om_congr f ξ _ (fun γ hγ => (Finset.mem_filter.1 hγ).2.1) h)

/-- The maximal tiles of the tree. -/
def maks (Tr : Finset (Kafel d m)) : Finset (Kafel d m) :=
  open Classical in
  Tr.filter fun p => ∀ q ∈ Tr, p ≤ q → q = p

/-- `a_{p} 1_{S_p^*}` as a function of the digit. -/
def obc (f : (Fin d → ZMod m) → ℂ) (p : Kafel d m) (u : ZMod m) : ℂ :=
  if u ∈ arcStar m p.h p.i then af f p u else 0

/-- The first term of the majorant. -/
def Aw (W : (ZMod m → ℂ) → ZMod m → ℝ) (f : (Fin d → ZMod m) → ℂ) (Tr : Finset (Kafel d m))
    (y : Fin d → ZMod m) : ℝ :=
  ∑ p ∈ maks Tr, if y ∈ p.S then W (obc f p) (y p.j) else 0

/-- The second term of the majorant: the square function of `𝒲(a_j^♭)`. -/
def Bw (hm : 2 ≤ m) (W : (ZMod m → ℂ) → ZMod m → ℝ) (f : (Fin d → ZMod m) → ℂ)
    (Tr : Finset (Kafel d m)) (ξ y : Fin d → ZMod m) : ℝ :=
  open Classical in
  Real.sqrt (∑ j, if Ij hm Tr ξ j y then W (aflat f ξ j y) (y j) ^ 2 else 0)

/-- Variation of the martingale with increments `D`. -/
def Vm (r : ℝ) (D : Fin d → (Fin d → ZMod m) → ℂ) (y : Fin d → ZMod m) : ℝ :=
  (rVar r fun k : Fin (d + 1) => Msum D k y).toReal

/-- The majorant `W` of step 4 (without the term `sup |F|`). -/
def WT (r : ℝ) (hm : 2 ≤ m) (W : (ZMod m → ℂ) → ZMod m → ℝ) (f : (Fin d → ZMod m) → ℂ)
    (Tr : Finset (Kafel d m)) (ξ y : Fin d → ZMod m) : ℝ :=
  Aw W f Tr y + Bw hm W f Tr ξ y + Vm r (DP hm f Tr ξ) y + Vm r (DM hm f Tr ξ) y

theorem Aw_nonneg {r q C : ℝ} {W : (ZMod m → ℂ) → ZMod m → ℝ} (hW : Maj m r q C W)
    (f : (Fin d → ZMod m) → ℂ) (Tr : Finset (Kafel d m)) (y : Fin d → ZMod m) :
    0 ≤ Aw W f Tr y := by
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact hW.nonneg _ _
  · exact le_rfl

theorem WT_nonneg {r q C : ℝ} {W : (ZMod m → ℂ) → ZMod m → ℝ} (hW : Maj m r q C W)
    (hm : 2 ≤ m) (f : (Fin d → ZMod m) → ℂ) (Tr : Finset (Kafel d m)) (ξ y : Fin d → ZMod m) :
    0 ≤ WT r hm W f Tr ξ y := by
  have := Aw_nonneg hW f Tr y
  unfold WT Bw Vm
  positivity

/-! ## Variations in `M` -/

section Jedna

variable {r q C : ℝ} {W : (ZMod m → ℂ) → ZMod m → ℝ}

/-- The lower end: `D_M` or `E^{h+1}_M` at the point `u'` is majorised at a point `u` of the same
arc. -/
theorem var_Phi_dol (hW : Maj m r q C W) (a : ZMod m → ℂ) {h i : ℕ} {u u' : ZMod m}
    (hu : u ∈ arc m h i) (hu' : u' ∈ arc m h i) :
    (rVar r fun M : Fin (m + 1) => Phi a u' M (h + 1)) ≤ ENNReal.ofReal (W a u) := by
  have hi : idx h u' = i := mem_arc.1 hu'
  by_cases hh : h + 1 ≤ lisc u'
  · have e : (fun M : Fin (m + 1) => Phi a u' M (h + 1)) =
        fun M : Fin (m + 1) => opE (h + 1) M a u' := funext fun M => ite_eq_left hh
    rw [e]
    have hc : 2 ≤ (arc m h i).card := by
      rw [← hi]
      exact two_le_card_iff_lt_lisc.2 (by omega)
    have h1 := lt_of_two_le_card hc
    have h2 := absZ_sub_mul_lt hu hu'
    refine hW.E a (h + 1) u u' ?_ ?_
    · rw [pow_succ]
      omega
    · rw [pow_succ]
      have : 2 ^ h * 2 * absZ (u - u') = 2 * (absZ (u - u') * 2 ^ h) := by ring
      omega
  · have e : (fun M : Fin (m + 1) => Phi a u' M (h + 1)) =
        fun M : Fin (m + 1) => opD M a u' := funext fun M => ite_eq_right hh
    rw [e]
    have hc : ¬ 2 ≤ (arc m h i).card := by
      rw [← hi]
      intro c
      have := two_le_card_iff_lt_lisc.1 c
      omega
    have : u = u' := Finset.card_le_one.1 (by omega) _ hu _ hu'
    subst this
    exact hW.D a u

/-- The upper end: `E^h_M` for the minimal level `h`. -/
theorem var_opE_gora (hW : Maj m r q C W) (a : ZMod m → ℂ) {h i : ℕ} {u u' : ZMod m}
    (hmin : h = 0 ∨ 2 ≤ (arc m (h - 1) (i / 2)).card) (hu : u ∈ arc m h i)
    (hu' : u' ∈ arc m h i) :
    (rVar r fun M : Fin (m + 1) => opE h M a u') ≤ ENNReal.ofReal (W a u) := by
  have h1 := two_pow_le_two_mul (m := m) hmin
  have h2 := absZ_sub_mul_lt hu hu'
  refine hW.E a h u u' h1 ?_
  have : 2 ^ h * absZ (u - u') = absZ (u - u') * 2 ^ h := by ring
  omega

end Jedna

theorem Phi_zero (a : ZMod m → ℂ) (u : ZMod m) (M : ℕ) : Phi a u M 0 = 0 := by
  unfold Phi
  rw [ite_eq_left (Nat.zero_le _), opE_zero]

theorem Uj_zero (Tr : Finset (Kafel d m)) (x : Fin d → ZMod m) (j : Fin d) :
    Uj f Tr x j 0 = 0 := by
  have hk : ∀ t : ZMod m, kerD m 0 t = 0 := fun t => by
    unfold kerD
    rw [Finset.filter_false_of_mem (fun s _ => Nat.not_lt_zero _), Finset.sum_empty, mul_zero]
  have hD : ∀ (a : ZMod m → ℂ) (u : ZMod m), opD 0 a u = 0 := fun a u => by
    unfold opD
    simp only [hk, zero_mul, Finset.sum_const_zero]
  have hE : ∀ (b : ℕ) (a : ZMod m → ℂ) (u : ZMod m), opE b 0 a u = 0 := fun b a u => by
    unfold opE
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [hk, zero_mul, ite_self]
  refine Finset.sum_eq_zero fun p _ => ?_
  unfold Tp
  split_ifs <;> simp [hD, hE]

theorem Ub_zero (j : Fin d) (x : Fin d → ZMod m) : Ub f ξ j 0 x = 0 := by
  unfold Ub
  rw [Finset.filter_false_of_mem (fun γ _ c => Nat.not_lt_zero _ c.2), Finset.sum_empty]

/-! ## (4.4) and (4.5) -/

theorem rVar_wkl_skok {r : ℝ} (hr : 1 ≤ r) (c : ℕ) (P : Prop) [Decidable P] (v : ℂ) :
    rVar r (fun n : ℕ => if n ≤ c ∧ P then v else 0) ≤ 2 * ‖v‖ₑ := by
  by_cases hP : P
  · simp only [hP, and_true]
    exact rVar_skok hr c v
  · simp only [hP, and_false, ite_false]
    rw [rVar_cst (by linarith : 0 < r)]
    exact zero_le

set_option maxHeartbeats 1600000 in
/-- **(4.4) and (4.5).** For `x, y ∈ R_p` the variation of `l ↦ C_{N_l}^T f(x)` is majorised by
`W(y) + σ`, where `σ` is the size. -/
theorem punkt {r q C : ℝ} (hr : 2 < r) (hq : 1 ≤ q) (hC : 0 ≤ C) {J : ℕ} {s : ℝ}
    {W : (ZMod m → ℂ) → ZMod m → ℝ} (hW : Maj m r q C W) (hm : 2 ≤ m) (L : Lin d m J s)
    {Tr : Finset (Kafel d m)} {pT : Kafel d m} {ξ : Fin d → ZMod m} (hT : CompactVariation.Drzewo Tr pT ξ)
    {σ : ℝ} (hσ : 0 ≤ σ) (hS : SizeLE q Tr f σ) {p : Kafel d m} (hp : p ∈ Tr)
    {x y : Fin d → ZMod m} (hx : x ∈ Rcell Tr p) (hy : y ∈ Rcell Tr p) :
    (rVar r fun l : Fin (J + 1) => CP Tr f (L.N x l) x) ≤
      ENNReal.ofReal ((70 * C + 40) * (WT r hm W f Tr ξ y + σ)) := by
  classical
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr2 : 2 ≤ r := by linarith
  rw [mem_Rcell] at hx hy
  obtain ⟨hxp, hxbot⟩ := hx
  obtain ⟨hyp, hybot⟩ := hy
  obtain ⟨t, ht, hxt, hxtop⟩ := exists_gora hT ⟨p, hp, hxp⟩
  -- the top of the chain is common to `x` and `y`
  have hyt : y ∈ t.S := (hxbot t ht hxt).1 hyp
  have hytop : ∀ u ∈ Tr, y ∈ u.S → u ≤ t := by
    intro u hu hyu
    obtain ⟨t', ht', hyt', hytop'⟩ := exists_gora hT ⟨p, hp, hyp⟩
    have hxt' : x ∈ t'.S := (hybot t' ht' hyt').1 hxp
    have h1 : t' ≤ t := hxtop t' ht' hxt'
    exact (hytop' u hu hyu).trans h1
  have hci : t.j ≤ p.j := Kafel.j_le (hxbot t ht hxt)
  have hxy : ∀ k, k < p.j → x k = y k := fun k hk =>
    ((Kafel.mem_S.1 hxp).1 k hk).trans ((Kafel.mem_S.1 hyp).1 k hk).symm
  have hI : ∀ j, Ij hm Tr ξ j x ↔ t.j < j ∧ j ≤ p.j :=
    Ij_iff hm hT hp ht hxp hxt hxbot hxtop
  have hIy : ∀ j, Ij hm Tr ξ j y ↔ t.j < j ∧ j ≤ p.j :=
    Ij_iff hm hT hp ht hyp hyt hybot hytop
  have hxtj : x t.j ∈ arc m t.h t.i := (Kafel.mem_S.1 hxt).2
  have hytj : y t.j ∈ arc m t.h t.i := (Kafel.mem_S.1 hyt).2
  have hxpj : x p.j ∈ arc m p.h p.i := (Kafel.mem_S.1 hxp).2
  have hypj : y p.j ∈ arc m p.h p.i := (Kafel.mem_S.1 hyp).2
  -- the quantities on the side of `y`
  set A : ℝ := W (obc f t) (y t.j) with hAdef
  have hA0 : 0 ≤ A := hW.nonneg _ _
  have hAw : Aw W f Tr y = A := by
    have htm : t ∈ maks Tr := by
      unfold maks
      refine Finset.mem_filter.2 ⟨ht, fun u hu htu => ?_⟩
      exact le_antisymm (hytop u hu (htu.1 hyt)) htu
    unfold Aw
    rw [Finset.sum_eq_single_of_mem t htm, ite_eq_left hyt]
    intro u hu hut
    refine ite_eq_right fun hyu => hut ?_
    have hu' : u ∈ Tr ∧ ∀ v ∈ Tr, u ≤ v → v = u := by
      unfold maks at hu
      exact Finset.mem_filter.1 hu
    exact (hu'.2 t ht (hytop u hu'.1 hyu)).symm
  set B : ℝ := Bw hm W f Tr ξ y with hBdef
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  set vp : ℝ := Vm r (DP hm f Tr ξ) y with hvp
  set vm : ℝ := Vm r (DM hm f Tr ξ) y with hvm
  have hvp0 : 0 ≤ vp := ENNReal.toReal_nonneg
  have hvm0 : 0 ≤ vm := ENNReal.toReal_nonneg
  have hWT : WT r hm W f Tr ξ y = A + B + vp + vm := by
    unfold WT
    rw [hAw]
  -- `F_k` and the increments depend only on the digits below `i`
  have hMx : ∀ D : Fin d → (Fin d → ZMod m) → ℂ, (∀ j, j < p.j → D j x = D j y) →
      ∀ k : ℕ, k ≤ (p.j : ℕ) → Msum D k x = Msum D k y := by
    intro D hD k hk
    unfold Msum
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · exact hD j (Fin.lt_def.2 (by omega))
    · rfl
  -- `|F_k| ≤ 7σ` for `c < k ≤ i`
  have hF : ∀ k : ℕ, (t.j : ℕ) < k → k ≤ (p.j : ℕ) → ‖Fk f ξ k x‖ ≤ 7 * σ := by
    intro k hk1 hk2
    have hkd : k - 1 < d := by have := p.j.isLt; omega
    set j0 : Fin d := ⟨k - 1, hkd⟩ with hj0
    have htj0 : t.j ≤ j0 := Fin.le_def.2 (by simp only [hj0]; omega)
    have hj0i : j0 < p.j := Fin.lt_def.2 (by simp only [hj0]; omega)
    set lf : Kafel d m := plytka hm j0 (lisc (x j0)) x ξ le_rfl with hlf
    have hlfT : lf ∈ Tr := by
      refine hT.1 p hp t ht _ ?_ ?_
      · have e := eq_plytka hxp (hT.mem_om hp) rfl rfl (h_le_lisc hxp)
        conv_lhs => rw [e]
        exact plytka_le (Or.inl hj0i)
      · have e := eq_plytka hxt (hT.mem_om ht) rfl rfl (h_le_lisc hxt)
        conv_rhs => rw [e]
        refine plytka_le ?_
        rcases htj0.lt_or_eq with h | h
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          rw [← h]
          exact h_le_lisc hxt
    have hval : ∀ z ∈ lf.S, ‖locf f lf z‖ = ‖Fk f ξ k x‖ := by
      intro z hz
      have hzK : z ∈ lf.K := lf.S_subset_K hz
      have hom : lf.om = Finset.univ.filter fun γ => ∀ i : Fin d, k ≤ (i : ℕ) → γ i = ξ i := by
        ext γ
        rw [hlf, mem_plytka_om, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        refine forall_congr' fun i => ?_
        have : j0 < i ↔ k ≤ (i : ℕ) := by
          rw [Fin.lt_def]
          simp only [hj0]
          omega
        rw [this]
      have e : locf f lf z = Pik f ξ k z := by
        unfold locf Pik
        rw [ite_eq_left hzK, hom]
      rw [e, norm_Pik]
      refine congrArg _ (Fk_congr f ξ fun i hi => ?_)
      have hz' := mem_plytka_S.1 (hlf ▸ hz)
      have hi' : i ≤ j0 := Fin.le_def.2 (by simp only [hj0]; omega)
      rcases hi'.lt_or_eq with h | h
      · exact hz'.1 i h
      · have h1 := hz'.2
        have hsing : (arc m (lisc (x j0)) (idx (lisc (x j0)) (x j0))).card ≤ 1 := by
          by_contra c
          exact lt_irrefl _ (two_le_card_iff_lt_lisc.1 (show
            2 ≤ (arc m (lisc (x j0)) (idx (lisc (x j0)) (x j0))).card by omega))
        rw [h]
        exact Finset.card_le_one.1 hsing _ (mem_arc.2 h1) _ (mem_arc.2 rfl)
    have h1 := hS.1 lf hlfT
    have h2 : (lf.S.card : ℝ) * ‖Fk f ξ k x‖ ^ q ≤ ∑ z ∈ lf.Sst, ‖locf f lf z‖ ^ q := by
      have e : ∑ z ∈ lf.S, ‖locf f lf z‖ ^ q = (lf.S.card : ℝ) * ‖Fk f ξ k x‖ ^ q := by
        rw [Finset.sum_congr rfl fun z hz => by rw [hval z hz], Finset.sum_const, nsmul_eq_mul]
      rw [← e]
      exact Finset.sum_le_sum_of_subset_of_nonneg lf.S_subset_Sst fun _ _ _ =>
        Real.rpow_nonneg (norm_nonneg _) _
    have h3 : (lf.Sst.card : ℝ) ≤ 7 * lf.S.card := by exact_mod_cast lf.card_Sst_le
    have h4 : (0 : ℝ) < lf.S.card := by exact_mod_cast Finset.card_pos.2 lf.S_nonempty
    have h5 : ‖Fk f ξ k x‖ ^ q ≤ 7 * σ ^ q := by
      have h6 : (lf.S.card : ℝ) * ‖Fk f ξ k x‖ ^ q ≤ (lf.S.card : ℝ) * (7 * σ ^ q) := by
        refine h2.trans (h1.trans ?_)
        calc σ ^ q * (lf.Sst.card : ℝ) ≤ σ ^ q * (7 * lf.S.card) :=
              mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hσ _)
          _ = (lf.S.card : ℝ) * (7 * σ ^ q) := by ring
      exact le_of_mul_le_mul_left h6 h4
    have h7 : (7 : ℝ) ≤ 7 ^ q := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 7) hq
      rwa [Real.rpow_one] at this
    have h8 : ‖Fk f ξ k x‖ ^ q ≤ (7 * σ) ^ q := by
      rw [Real.mul_rpow (by norm_num) hσ]
      exact h5.trans (mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg hσ _))
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) (by linarith)).1 h8
  -- the functions `g_j` from the ladder blocks
  set g : Fin d → Fin (m + 1) → ℂ := fun j M =>
    if t.j < j ∧ j < p.j then Ub f ξ j M x else Uj f Tr x j M with hg
  have hg0 : ∀ j, g j 0 = 0 := by
    intro j
    simp only [hg, Fin.val_zero]
    split_ifs
    · exact Ub_zero f ξ j x
    · exact Uj_zero f Tr x j
  have hzero : ∀ j : Fin d, j < t.j ∨ p.j < j → ∀ M : ℕ, Uj f Tr x j M = 0 := fun j hj M =>
    Uj_eq_zero f hxbot hxtop hj M
  -- inner levels
  have hUin : ∀ j, t.j < j → j < p.j → ∀ M : ℕ, Uj f Tr x j M =
      chF d m (pelny hm j x ξ).n x * opD M (af f (pelny hm j x ξ)) (x j) := by
    intro j h1 h2 M
    rw [Uj_eq f hm hT hp ht hxp hxt hxbot hxtop h1.le h2.le, ite_eq_right h2.ne,
      ite_eq_right h1.ne', Phi_zero, sub_zero]
    unfold Phi
    rw [ite_eq_right (Nat.not_succ_le_self _)]
  have hUsplit : ∀ j, t.j < j → j < p.j → ∀ M : ℕ, Uj f Tr x j M =
      (if (ξ j).val < M then Pik f ξ j x else 0) + Ub f ξ j M x := by
    intro j h1 h2 M
    rw [hUin j h1 h2 M]
    have hxK : x ∈ (pelny hm j x ξ).K :=
      (pelny hm j x ξ).S_subset_K (mem_pelny_S.2 fun _ _ => rfl)
    refine (chF_mul_opD_af f (pelny hm j x ξ) M hxK).trans ?_
    have hpj : (pelny hm j x ξ).j = j := rfl
    have hom : (pelny hm j x ξ).om = Finset.univ.filter fun γ => ∀ k, j < k → γ k = ξ k := by
      ext γ
      rw [mem_pelny_om, Finset.mem_filter]
      simp
    rw [hpj, hom, Finset.filter_filter]
    unfold Pik Ub
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    have e2 : ∀ γ : Fin d → ZMod m, (∀ i : Fin d, (j : ℕ) ≤ (i : ℕ) → γ i = ξ i) ↔
        (∀ k, j < k → γ k = ξ k) ∧ γ j = ξ j := by
      intro γ
      constructor
      · exact fun h => ⟨fun k hk => h k (Fin.lt_def.1 hk).le, h j le_rfl⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases hi.eq_or_lt with h | h
        · rw [← Fin.ext h]
          exact h2
        · exact h1 i (Fin.lt_def.2 h)
    have e3 : (if (ξ j).val < M then ∑ γ : Fin d → ZMod m,
        (if ∀ i : Fin d, (j : ℕ) ≤ (i : ℕ) → γ i = ξ i then hatF f γ * chF d m γ x else 0)
        else 0) = ∑ γ : Fin d → ZMod m, if (ξ j).val < M then
        (if ∀ i : Fin d, (j : ℕ) ≤ (i : ℕ) → γ i = ξ i then hatF f γ * chF d m γ x else 0)
        else 0 := by
      split_ifs
      · rfl
      · rw [Finset.sum_const_zero]
    rw [e3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [e2]
    by_cases hA : ∀ k, j < k → γ k = ξ k
    · by_cases hB : γ j = ξ j
      · have hB' : (γ j).val = (ξ j).val := congrArg ZMod.val hB
        by_cases hM : (ξ j).val < M
        · rw [ite_eq_left ⟨hA, hB' ▸ hM⟩, ite_eq_left hM, ite_eq_left ⟨hA, hB⟩,
            ite_eq_right (fun c => c.1.2 hB), add_zero]
        · rw [ite_eq_right (fun c => hM (hB' ▸ c.2)), ite_eq_right hM,
            ite_eq_right (fun c => c.1.2 hB), add_zero]
      · have e4 : (if (ξ j).val < M then
            (if (∀ k, j < k → γ k = ξ k) ∧ γ j = ξ j then hatF f γ * chF d m γ x else 0)
            else 0) = 0 := by
          have hn : ¬ ((∀ k, j < k → γ k = ξ k) ∧ γ j = ξ j) := fun c => hB c.2
          simp only [ite_eq_right hn, ite_self]
        rw [e4, zero_add]
        exact if_congr ⟨fun c => ⟨⟨c.1, hB⟩, c.2⟩, fun c => ⟨c.1.1, c.2⟩⟩ rfl rfl
    · have e4 : (if (ξ j).val < M then
          (if (∀ k, j < k → γ k = ξ k) ∧ γ j = ξ j then hatF f γ * chF d m γ x else 0)
          else 0) = 0 := by
        have hn : ¬ ((∀ k, j < k → γ k = ξ k) ∧ γ j = ξ j) := fun c => hA c.1
        simp only [ite_eq_right hn, ite_self]
      rw [ite_eq_right (fun c => hA c.1), e4, ite_eq_right (fun c => hA c.1.1), add_zero]
  -- variation of `g` at the top
  set Vg : Fin d → ℝ≥0∞ := fun j => rVar r (g j) with hVg
  have hgU : ∀ j : Fin d, ¬ (t.j < j ∧ j < p.j) → g j = fun M : Fin (m + 1) => Uj f Tr x j M := by
    intro j hj
    funext M
    exact ite_eq_right hj
  have hVc : Vg t.j ≤ ENNReal.ofReal (2 * A) := by
    have hg' : g t.j = fun M : Fin (m + 1) => Uj f Tr x t.j M :=
      hgU _ fun c => lt_irrefl _ c.1
    set a := af f (pelny hm t.j x ξ) with ha
    set up := if t.j = p.j then p.h else lisc (x t.j) with hup
    have hae : af f t = a := by
      have e := eq_plytka hxt (hT.mem_om ht) rfl rfl (h_le_lisc hxt)
      conv_lhs => rw [e]
      rfl
    have hobc : ∀ v ∈ arcStar m t.h t.i, a v = obc f t v := by
      intro v hv
      unfold obc
      rw [ite_eq_left hv, hae]
    have hcongr := fun (t' : ZMod m) (h' : 2 ^ (t.h + 1) * absZ t' ≤ m) =>
      eq_on_of_arcStar (m := m) hobc hxtj t' h'
    have hker : ∀ M : ℕ, Phi a (x t.j) M (up + 1) - opE t.h M a (x t.j) =
        Phi (obc f t) (x t.j) M (up + 1) - opE t.h M (obc f t) (x t.j) := by
      intro M
      have hle : t.h ≤ up + 1 := by
        rw [hup]
        split_ifs with h
        · have h1 : p.h ≤ t.h → True := fun _ => trivial
          have h2 : t.h ≤ p.h := Kafel.h_le_of h.symm (hxbot t ht hxt).1
          omega
        · have := h_le_lisc hxt
          omega
      unfold Phi
      split_ifs
      · exact opE_sub_opE_congr hle M hcongr
      · exact opD_sub_opE_congr M hcongr
    have hU : ∀ M : ℕ, Uj f Tr x t.j M = chF d m (pelny hm t.j x ξ).n x *
        (Phi (obc f t) (x t.j) M (up + 1) - opE t.h M (obc f t) (x t.j)) := by
      intro M
      rw [Uj_eq f hm hT hp ht hxp hxt hxbot hxtop le_rfl hci, ite_eq_left rfl]
      have e : Phi a (x t.j) M t.h = opE t.h M a (x t.j) := ite_eq_left (h_le_lisc hxt)
      rw [← ha, ← hup, e, hker]
    have h1 : (rVar r fun M : Fin (m + 1) => opE t.h M (obc f t) (x t.j)) ≤ ENNReal.ofReal A :=
      var_opE_gora hW _ t.hmin hytj hxtj
    have h2 : (rVar r fun M : Fin (m + 1) => Phi (obc f t) (x t.j) M (up + 1)) ≤
        ENNReal.ofReal A := by
      by_cases h : t.j = p.j
      · have eu : up = p.h := ite_eq_left h
        have h3 : x t.j ∈ arc m p.h p.i := by rw [h]; exact hxpj
        have h4 : y t.j ∈ arc m p.h p.i := by rw [h]; exact hypj
        rw [eu]
        exact var_Phi_dol hW _ h4 h3
      · have eu : up = lisc (x t.j) := ite_eq_right h
        have e : (fun M : Fin (m + 1) => Phi (obc f t) (x t.j) M (up + 1)) =
            fun M : Fin (m + 1) => opD M (obc f t) (x t.j) := by
          funext M
          rw [eu]
          exact ite_eq_right (Nat.not_succ_le_self _)
        rw [e]
        have hxyc : x t.j = y t.j := hxy _ (lt_of_le_of_ne hci h)
        have h5 := hW.D (obc f t) (x t.j)
        rw [hxyc] at h5 ⊢
        exact h5
    simp only [hVg]
    rw [hg']
    simp only [hU]
    rw [rVar_mul_unim _ (norm_chF _ _)]
    refine (rVar_sub_le hr1 _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add hA0 hA0, two_mul]
  have hVi : t.j < p.j → Vg p.j ≤ ENNReal.ofReal (7 * C * σ + B) := by
    intro hci'
    have hg' : g p.j = fun M : Fin (m + 1) => Uj f Tr x p.j M :=
      hgU _ fun c => lt_irrefl _ c.2
    set a := af f (pelny hm p.j x ξ) with ha
    have hU : ∀ M : ℕ, Uj f Tr x p.j M =
        chF d m (pelny hm p.j x ξ).n x * Phi a (x p.j) M (p.h + 1) := by
      intro M
      rw [Uj_eq f hm hT hp ht hxp hxt hxbot hxtop hci le_rfl, ite_eq_left rfl,
        ite_eq_right hci'.ne', Phi_zero, sub_zero]
    simp only [hVg]
    rw [hg']
    simp only [hU]
    rw [rVar_mul_unim _ (norm_chF _ _)]
    refine (var_Phi_dol hW a hypj hxpj).trans (ENNReal.ofReal_le_ofReal ?_)
    set α := Pik f ξ p.j (zw p.j x) with hα
    have haa : a = α • GroupBasis.charZ m (ξ p.j) + aflat f ξ p.j x := af_pelny f ξ hm p.j x
    have h1 := hW.add (α • GroupBasis.charZ m (ξ p.j)) (aflat f ξ p.j x) (y p.j)
    rw [← haa, hW.smul] at h1
    have h2 := hW.char (ξ p.j) (y p.j)
    have h3 : ‖α‖ ≤ 7 * σ := by
      have e : Fk f ξ p.j (zw p.j x) = Fk f ξ p.j x :=
        Fk_congr f ξ fun i hi => ite_eq_left (Fin.lt_def.2 hi)
      rw [hα, norm_Pik, e]
      exact hF _ (Fin.lt_def.1 hci') le_rfl
    have h4 : W (aflat f ξ p.j x) (y p.j) ≤ B := by
      have e : aflat f ξ p.j x = aflat f ξ p.j y := aflat_congr f ξ hxy
      rw [e, hBdef]
      unfold Bw
      refine le_trans ?_ (Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => ?_)
        (Finset.mem_univ p.j)))
      · rw [ite_eq_left ((hIy p.j).2 ⟨hci', le_rfl⟩), Real.sqrt_sq (hW.nonneg _ _)]
      · split_ifs
        · positivity
        · exact le_rfl
    have h5 : ‖α‖ * W (GroupBasis.charZ m (ξ p.j)) (y p.j) ≤ (7 * σ) * C :=
      mul_le_mul h3 h2 (hW.nonneg _ _) (by positivity)
    have e6 : (7 * σ) * C = 7 * C * σ := by ring
    linarith
  -- inner levels of the ladder
  have hVj : ∀ j, t.j < j → j < p.j → Vg j ≤ ENNReal.ofReal (W (aflat f ξ j y) (y j)) := by
    intro j h1 h2
    have hg' : g j = fun M : Fin (m + 1) => chF d m (pelny hm j x ξ).n x *
        opD M (aflat f ξ j x) (x j) := by
      funext M
      rw [chF_mul_opD_aflat]
      exact ite_eq_left ⟨h1, h2⟩
    simp only [hVg]
    rw [hg', rVar_mul_unim _ (norm_chF _ _)]
    have e1 : aflat f ξ j x = aflat f ξ j y := aflat_congr f ξ fun k hk => hxy k (hk.trans h2)
    have e2 : x j = y j := hxy j h2
    rw [e1, e2]
    exact hW.D _ _
  have hVout : ∀ j, j < t.j ∨ p.j < j → Vg j = 0 := by
    intro j hj
    have hg' : g j = fun _ : Fin (m + 1) => (0 : ℂ) := by
      have hn : ¬ (t.j < j ∧ j < p.j) := by
        rintro ⟨c1, c2⟩
        rcases hj with h | h
        · exact lt_asymm h c1
        · exact lt_asymm h c2
      rw [hgU j hn]
      funext M
      exact hzero j hj M
    simp only [hVg]
    rw [hg']
    exact rVar_cst hr0 0
  -- decomposition into the ladder
  set u : Fin d → ℂ := fun j => Uj f Tr x j (ξ j).val with hu
  set Φ : ℕ → ℂ := fun n => ∑ j : Fin d, if n ≤ (j : ℕ) then u j else 0 with hΦ
  set gQ : ℕ → ℂ := fun n =>
    ∑ j : Fin d, if n = (j : ℕ) + 1 ∧ t.j < j ∧ j < p.j then Pik f ξ j x else 0 with hgQ
  set κ : Fin (J + 1) → ℤ := fun l => klucz ξ (L.N x l) with hκ
  have hκm : Monotone κ := fun a b hab => klucz_mono (L.mono x hab)
  set hh : Fin (J + 1) → ℂ := fun l => ∑ j : Fin d,
    if lv ξ (L.N x l) = (j : ℕ) + 1 then Uj f Tr x j (L.N x l j).val -
      (if 0 < κ l ∧ t.j < j ∧ j < p.j then Pik f ξ j x else 0) else 0 with hhh
  have hκa : ∀ l, (κ l).natAbs = lv ξ (L.N x l) := fun l => klucz_natAbs _ _
  have hhg : ∀ l, ∀ j : Fin d, lv ξ (L.N x l) = (j : ℕ) + 1 →
      Uj f Tr x j (L.N x l j).val - (if 0 < κ l ∧ t.j < j ∧ j < p.j then Pik f ξ j x else 0) =
        g j ⟨(L.N x l j).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩ := by
    intro l j hlv
    set N := L.N x l with hN
    by_cases hin : t.j < j ∧ j < p.j
    · have hne := ne_of_lv_eq hlv
      have hag := agree_iff_lv.2 hlv.le
      have hval : (N j).val ≠ (ξ j).val := fun e => hne (ZMod.val_injective m e)
      have hsign : 0 < κ l ↔ (ξ j).val < (N j).val := by
        have h1 : (0 : ℤ) < (lv ξ N : ℤ) := by rw [hlv]; positivity
        have h2 : κ l = if nu N < nu ξ then -(lv ξ N : ℤ) else (lv ξ N : ℤ) := rfl
        rcases lt_or_gt_of_ne hval with h | h
        · have h3 : nu N < nu ξ := nu_lt_of j hag h
          rw [h2, ite_eq_left h3]
          constructor
          · intro c
            omega
          · intro c
            omega
        · have h3 : nu ξ < nu N := nu_lt_of j (fun k hk => (hag k hk).symm) h
          rw [h2, ite_eq_right (not_lt.2 h3.le)]
          exact ⟨fun _ => h, fun _ => h1⟩
      have e : g j ⟨(N j).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩ = Ub f ξ j (N j).val x :=
        ite_eq_left hin
      rw [e, hUsplit j hin.1 hin.2]
      have e2 : (if 0 < κ l ∧ t.j < j ∧ j < p.j then Pik f ξ j x else 0) =
          if (ξ j).val < (N j).val then Pik f ξ j x else 0 :=
        if_congr ⟨fun c => hsign.1 c.1, fun c => ⟨hsign.2 c, hin⟩⟩ rfl rfl
      rw [e2]
      ring
    · rw [ite_eq_right (fun c => hin c.2), sub_zero]
      exact (ite_eq_right hin).symm
  have hz : ∀ l, CP Tr f (L.N x l) x = (Φ (lv ξ (L.N x l)) +
      (if 0 < κ l then gQ (lv ξ (L.N x l)) else 0)) + hh l := by
    intro l
    rw [CP_eq_sum f hT]
    have e : (if 0 < κ l then gQ (lv ξ (L.N x l)) else 0) = ∑ j : Fin d,
        if lv ξ (L.N x l) = (j : ℕ) + 1 then
          (if 0 < κ l ∧ t.j < j ∧ j < p.j then Pik f ξ j x else 0) else 0 := by
      by_cases hk : 0 < κ l
      · rw [ite_eq_left hk]
        simp only [hgQ]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ite_and]
        simp only [hk, true_and]
      · rw [ite_eq_right hk]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        rw [ite_eq_right (fun c : 0 < κ l ∧ t.j < j ∧ j < p.j => hk c.1), ite_self]
    rw [e]
    simp only [hΦ, hhh]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    set n := lv ξ (L.N x l) with hn
    by_cases h1 : n ≤ (j : ℕ)
    · have h2 : (L.N x l) j = ξ j := lv_le_iff.1 h1 j le_rfl
      rw [ite_eq_left (show n ≤ (j : ℕ) + 1 by omega), ite_eq_left h1,
        ite_eq_right (show ¬ n = (j : ℕ) + 1 by omega),
        ite_eq_right (show ¬ n = (j : ℕ) + 1 by omega), add_zero, add_zero, h2]
    · by_cases h3 : n = (j : ℕ) + 1
      · rw [ite_eq_left h3.le, ite_eq_right h1, ite_eq_left h3, ite_eq_left h3]
        ring
      · rw [ite_eq_right (show ¬ n ≤ (j : ℕ) + 1 by omega), ite_eq_right h1, ite_eq_right h3,
          ite_eq_right h3, add_zero, add_zero]
  -- (i) variation of the parts inside the blocks
  set Ak : ℤ → ℝ≥0∞ := fun k => ∑ j : Fin d, if k.natAbs = (j : ℕ) + 1 then Vg j else 0 with hAk
  have hAkj : ∀ k : ℤ, ∀ j : Fin d, k.natAbs = (j : ℕ) + 1 → Ak k = Vg j := by
    intro k j hk
    simp only [hAk]
    rw [Finset.sum_eq_single j]
    · exact ite_eq_left hk
    · intro i _ hij
      refine ite_eq_right fun c => hij (Fin.ext ?_)
      omega
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hhh0 : ∀ l, lv ξ (L.N x l) = 0 → hh l = 0 := by
    intro l h0
    simp only [hhh]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
    omega
  have hhhj : ∀ l, ∀ j : Fin d, lv ξ (L.N x l) = (j : ℕ) + 1 →
      hh l = g j ⟨(L.N x l j).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩ := by
    intro l j hlv
    rw [← hhg l j hlv]
    simp only [hhh]
    rw [Finset.sum_eq_single j]
    · exact ite_eq_left hlv
    · intro i _ hij
      refine ite_eq_right fun c => hij (Fin.ext ?_)
      omega
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hlvj : ∀ l, lv ξ (L.N x l) ≠ 0 → ∃ j : Fin d, lv ξ (L.N x l) = (j : ℕ) + 1 := by
    intro l h0
    have := lv_le_d ξ (L.N x l)
    exact ⟨⟨lv ξ (L.N x l) - 1, by omega⟩, by dsimp only; omega⟩
  have hdrab : rVar r hh ≤ 3 * (∑ k ∈ Finset.Icc (-(d : ℤ)) d, Ak k ^ r) ^ (1 / r) := by
    refine drabina hr1 κ hκm _ (fun l => ?_) hh Ak (fun l => ?_) (fun k => ?_)
    · have h1 := hκa l
      have h2 := lv_le_d ξ (L.N x l)
      rw [Finset.mem_Icc]
      omega
    · by_cases h0 : lv ξ (L.N x l) = 0
      · rw [hhh0 l h0, enorm_zero]
        exact zero_le
      · obtain ⟨j, hj⟩ := hlvj l h0
        rw [hhhj l j hj, hAkj (κ l) j (by rw [hκa, hj])]
        have h1 := TorusVariation.enorm_sub_le_rVar hr0 (g j) (Fin.zero_le
          (⟨(L.N x l j).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩ : Fin (m + 1)))
        rwa [hg0, sub_zero] at h1
    · by_cases h0 : k.natAbs = 0
      · have e : (fun s : {s // κ s = k} => hh s) = fun _ => (0 : ℂ) := by
          funext s
          refine hhh0 _ ?_
          rw [← hκa, s.2, h0]
        rw [e, rVar_cst hr0]
        exact zero_le
      by_cases hne : Nonempty {s // κ s = k}
      swap
      · refine iSup_le fun J' => iSup_le fun τ => ?_
        exact absurd ⟨τ 0⟩ hne
      obtain ⟨s0, hs0⟩ := hne
      have hk0 : lv ξ (L.N x s0) = k.natAbs := by rw [← hκa, hs0]
      obtain ⟨j, hj⟩ := hlvj s0 (by rw [hk0]; exact h0)
      have hkj : k.natAbs = (j : ℕ) + 1 := by rw [← hk0, hj]
      have hsj : ∀ s : {s // κ s = k}, lv ξ (L.N x s.1) = (j : ℕ) + 1 := by
        intro s
        rw [← hκa, s.2, hkj]
      set φ : {s // κ s = k} → Fin (m + 1) := fun s =>
        ⟨(L.N x s.1 j).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩ with hφ
      have hφm : Monotone φ := by
        intro a b hab
        refine Fin.mk_le_mk.2 ?_
        by_contra hc
        rw [not_le] at hc
        have h1 : nu (L.N x b.1) < nu (L.N x a.1) := by
          refine nu_lt_of j (fun i hi => ?_) hc
          rw [agree_iff_lv.2 (hsj b).le i hi, agree_iff_lv.2 (hsj a).le i hi]
        exact absurd (L.mono x (show a.1 ≤ b.1 from hab)) (not_le.2 h1)
      have e : (fun s : {s // κ s = k} => hh s) = fun s => g j (φ s) := by
        funext s
        exact hhhj s.1 j (hsj s)
      rw [e, hAkj k j hkj]
      exact TorusVariation.rVar_comp_le hr0 hφm (g j)
  have hsumA : (∑ k ∈ Finset.Icc (-(d : ℤ)) d, Ak k ^ r) ^ (1 / r) ≤
      2 * (∑ j : Fin d, Vg j ^ r) ^ (1 / r) := by
    have h1 : ∀ k : ℤ, Ak k ^ r = ∑ j : Fin d, if k.natAbs = (j : ℕ) + 1 then Vg j ^ r else 0 := by
      intro k
      by_cases h : ∃ j : Fin d, k.natAbs = (j : ℕ) + 1
      · obtain ⟨j, hj⟩ := h
        rw [hAkj k j hj, Finset.sum_eq_single j]
        · rw [ite_eq_left hj]
        · intro i _ hij
          refine ite_eq_right fun c => hij (Fin.ext ?_)
          omega
        · intro h
          exact absurd (Finset.mem_univ _) h
      · push Not at h
        have e : Ak k = 0 := by
          simp only [hAk]
          exact Finset.sum_eq_zero fun j _ => ite_eq_right (h j)
        rw [e, ENNReal.zero_rpow_of_pos hr0]
        exact (Finset.sum_eq_zero fun j _ => ite_eq_right (h j)).symm
    have h2 : ∑ k ∈ Finset.Icc (-(d : ℤ)) d, Ak k ^ r ≤ 2 * ∑ j : Fin d, Vg j ^ r := by
      simp only [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul' ?_ le_rfl
      have h3 : ((Finset.Icc (-(d : ℤ)) d).filter fun k => k.natAbs = (j : ℕ) + 1) ⊆
          {((j : ℕ) + 1 : ℤ), -((j : ℕ) + 1 : ℤ)} := by
        intro k hk
        rw [Finset.mem_filter] at hk
        rw [Finset.mem_insert, Finset.mem_singleton]
        omega
      have h4 : ({((j : ℕ) + 1 : ℤ), -((j : ℕ) + 1 : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
      exact_mod_cast (Finset.card_le_card h3).trans h4
    refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / r)]
    refine mul_le_mul' ?_ le_rfl
    have := ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (show 1 / r ≤ 1 by rw [div_le_one hr0]; exact hr1)
    rwa [ENNReal.rpow_one] at this
  have hsumV : (∑ j : Fin d, Vg j ^ r) ^ (1 / r) ≤ Vg t.j + Vg p.j + ENNReal.ofReal B := by
    set v1 : Fin d → ℝ≥0∞ := fun j => (if j = t.j then Vg t.j else 0) +
      (if j = p.j then Vg p.j else 0) with hv1
    set v2 : Fin d → ℝ≥0∞ := fun j => if t.j < j ∧ j < p.j then Vg j else 0 with hv2
    have hle : ∀ j, Vg j ≤ v1 j + v2 j := by
      intro j
      by_cases h1 : j = t.j
      · refine le_trans ?_ le_self_add
        simp only [hv1, ite_eq_left h1]
        rw [h1]
        exact le_self_add
      by_cases h2 : j = p.j
      · refine le_trans ?_ le_self_add
        simp only [hv1, ite_eq_left h2]
        rw [h2]
        exact le_add_self
      by_cases h3 : t.j < j ∧ j < p.j
      · refine le_trans ?_ le_add_self
        simp only [hv2, ite_eq_left h3, le_refl]
      · have h4 : j < t.j ∨ p.j < j := by
          rcases lt_or_ge j t.j with h | h
          · exact Or.inl h
          · refine Or.inr (lt_of_le_of_ne ?_ (Ne.symm h2))
            by_contra c
            exact h3 ⟨lt_of_le_of_ne h (Ne.symm h1), not_le.1 c⟩
        rw [hVout j h4]
        exact zero_le
    have hsingle : ∀ (i : Fin d) (c : ℝ≥0∞),
        (∑ j : Fin d, (if j = i then c else 0) ^ r) ^ (1 / r) = c := by
      intro i c
      have e : ∀ j : Fin d, (if j = i then c else 0) ^ r = if j = i then c ^ r else 0 := by
        intro j
        split_ifs
        · rfl
        · exact ENNReal.zero_rpow_of_pos hr0
      simp only [e]
      rw [Finset.sum_ite_eq' Finset.univ i fun _ => c ^ r, ite_eq_left (Finset.mem_univ _),
        one_div, ENNReal.rpow_rpow_inv hr0.ne']
    have h1 : (∑ j : Fin d, v1 j ^ r) ^ (1 / r) ≤ Vg t.j + Vg p.j := by
      refine (ENNReal.Lp_add_le _ _ _ hr1).trans (le_of_eq ?_)
      rw [hsingle, hsingle]
    have h2 : (∑ j : Fin d, v2 j ^ r) ^ (1 / r) ≤ ENNReal.ofReal B := by
      refine (lr_le_two _ _ hr2).trans ?_
      have h3 : ∑ j : Fin d, v2 j ^ (2 : ℝ) ≤ ENNReal.ofReal B ^ (2 : ℝ) := by
        have e : ENNReal.ofReal B ^ (2 : ℝ) = ∑ j : Fin d,
            ENNReal.ofReal (if Ij hm Tr ξ j y then W (aflat f ξ j y) (y j) ^ 2 else 0) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hB0 (by norm_num), Real.rpow_two, hBdef]
          unfold Bw
          have h0 : ∀ j : Fin d, 0 ≤
              (if Ij hm Tr ξ j y then W (aflat f ξ j y) (y j) ^ 2 else 0) := fun j => by
            split_ifs
            · positivity
            · exact le_rfl
          rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => h0 j),
            ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j]
        rw [e]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [hv2]
        split_ifs with hin hI' hI'
        · refine (ENNReal.rpow_le_rpow (hVj j hin.1 hin.2) (by norm_num)).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_rpow_of_nonneg (hW.nonneg _ _) (by norm_num), Real.rpow_two]
        · exact absurd ((hIy j).2 ⟨hin.1, hin.2.le⟩) hI'
        · rw [ENNReal.zero_rpow_of_pos (by norm_num)]
          exact zero_le
        · rw [ENNReal.zero_rpow_of_pos (by norm_num)]
          exact zero_le
      refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans (le_of_eq ?_)
      rw [one_div, ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0)]
    refine (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ =>
      ENNReal.rpow_le_rpow (hle j) hr0.le) (by positivity)).trans ?_
    exact (ENNReal.Lp_add_le _ v1 v2 hr1).trans (add_le_add h1 h2)
  -- (ii) variation of the base values
  have hVp : ∀ (D : Fin d → (Fin d → ZMod m) → ℂ),
      (rVar r fun k : Fin (d + 1) => Msum D k y) = ENNReal.ofReal (Vm r D y) := by
    intro D
    exact (ENNReal.ofReal_toReal (rVar_ne_top_fin hr1 _)).symm
  -- martingales in `x` truncated at level `i` are majorised at `y`
  have hVres : ∀ D : Fin d → (Fin d → ZMod m) → ℂ, (∀ j, j < p.j → D j x = D j y) →
      (rVar r fun k : Fin (d + 1) => Msum D (min (k : ℕ) p.j) x) ≤
        ENNReal.ofReal (Vm r D y) := by
    intro D hD
    have e : (fun k : Fin (d + 1) => Msum D (min (k : ℕ) p.j) x) =
        fun k : Fin (d + 1) => Msum D (min (k : ℕ) p.j) y :=
      funext fun k => hMx D hD _ (min_le_right _ _)
    rw [e, ← hVp D]
    have hφ : Monotone fun k : Fin (d + 1) =>
        (⟨min (k : ℕ) p.j, by have := k.isLt; omega⟩ : Fin (d + 1)) := by
      intro a b hab
      exact Fin.mk_le_mk.2 (min_le_min (Fin.le_def.1 hab) le_rfl)
    exact TorusVariation.rVar_comp_le hr0 hφ fun k : Fin (d + 1) => Msum D k y
  have hxyle : ∀ j, j < p.j → ∀ k, k ≤ j → x k = y k := fun j hj k hk =>
    hxy k (lt_of_le_of_lt hk hj)
  have hSm := hVres (DM hm f Tr ξ) fun j hj => DM_congr f ξ hm Tr (hxyle j hj)
  have hSp := hVres (DP hm f Tr ξ) fun j hj => DP_congr f ξ hm Tr (hxyle j hj)
  have hid : (p.j : ℕ) < d := p.j.isLt
  have hci' : (t.j : ℕ) ≤ (p.j : ℕ) := Fin.le_def.1 hci
  -- `Φ`
  set ξx : ℂ := chF d m ξ x with hξx
  have hξx1 : ‖ξx‖ = 1 := norm_chF _ _
  have hDM : ∀ j, ξx * DM hm f Tr ξ j x = if t.j < j ∧ j ≤ p.j then Dminus f ξ j x else 0 := by
    intro j
    unfold DM
    by_cases h : t.j < j ∧ j ≤ p.j
    · rw [ite_eq_left ((hI j).2 h), ite_eq_left h, ← mul_assoc, hξx, chF_mul_conj, one_mul]
    · rw [ite_eq_right (fun c => h ((hI j).1 c)), ite_eq_right h, mul_zero]
  have hudec : ∀ j, u j = (if j < p.j then ξx * DM hm f Tr ξ j x else 0) +
      (if j = t.j then u t.j else 0) + (if j = p.j ∧ t.j < p.j then u p.j else 0) := by
    intro j
    by_cases h1 : j = t.j
    · have h2 : ¬ (j = p.j ∧ t.j < p.j) := fun c => by
        have := c.2
        rw [← c.1, h1] at this
        exact lt_irrefl _ this
      have h3 : ξx * DM hm f Tr ξ j x = 0 := by
        rw [hDM]
        exact ite_eq_right fun c => (h1 ▸ c.1).false
      rw [h3, ite_self, ite_eq_left h1, ite_eq_right h2, zero_add, add_zero, h1]
    rw [ite_eq_right h1, add_zero]
    by_cases h2 : j = p.j ∧ t.j < p.j
    · rw [ite_eq_left h2, ite_eq_right (show ¬ j < p.j by rw [h2.1]; exact lt_irrefl _), zero_add,
        h2.1]
    rw [ite_eq_right h2, add_zero]
    by_cases h3 : t.j < j ∧ j < p.j
    · rw [ite_eq_left h3.2, hDM, ite_eq_left (show t.j < j ∧ j ≤ p.j from ⟨h3.1, h3.2.le⟩), hu]
      change Uj f Tr x j (ξ j).val = _
      rw [hUsplit j h3.1 h3.2, ite_eq_right (lt_irrefl _), zero_add, Ub_dminus]
    · have h4 : j < t.j ∨ p.j < j := by
        rcases lt_or_ge j t.j with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          have h5 : t.j < j := lt_of_le_of_ne h (Ne.symm h1)
          rcases lt_trichotomy j p.j with h6 | h6 | h6
          · exact absurd ⟨h5, h6⟩ h3
          · exact absurd ⟨h6, h6 ▸ h5⟩ h2
          · exact h6
      have h5 : (if j < p.j then ξx * DM hm f Tr ξ j x else 0) = 0 := by
        split_ifs with h
        · rw [hDM]
          refine ite_eq_right fun c => ?_
          rcases h4 with h4 | h4
          · exact lt_asymm h4 c.1
          · exact lt_asymm h4 h
        · rfl
      rw [h5, hu]
      exact hzero j h4 _
  have hΦn : ∀ n : ℕ, Φ n = (ξx * (Msum (DM hm f Tr ξ) p.j x -
      Msum (DM hm f Tr ξ) (min n p.j) x) + (if n ≤ (t.j : ℕ) then u t.j else 0)) +
      (if n ≤ (p.j : ℕ) ∧ t.j < p.j then u p.j else 0) := by
    intro n
    have h1 : ∀ (i : Fin d) (c : ℂ),
        (∑ j : Fin d, if n ≤ (j : ℕ) then (if j = i then c else 0) else 0) =
          if n ≤ (i : ℕ) then c else 0 := by
      intro i c
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl]
      · intro j _ hj
        rw [ite_eq_right hj, ite_self]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h2 : (∑ j : Fin d, if n ≤ (j : ℕ) then
          (if j < p.j then ξx * DM hm f Tr ξ j x else 0) else 0) =
        ξx * (Msum (DM hm f Tr ξ) p.j x - Msum (DM hm f Tr ξ) (min n p.j) x) := by
      unfold Msum
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j < p.j
      · have hj' : (j : ℕ) < p.j := Fin.lt_def.1 hj
        rw [ite_eq_left hj, ite_eq_left hj']
        by_cases h : n ≤ (j : ℕ)
        · rw [ite_eq_left h, ite_eq_right (show ¬ (j : ℕ) < min n p.j by omega), sub_zero]
        · rw [ite_eq_right h, ite_eq_left (show (j : ℕ) < min n p.j by omega), sub_self, mul_zero]
      · have hj' : ¬ (j : ℕ) < p.j := fun c => hj (Fin.lt_def.2 c)
        rw [ite_eq_right hj, ite_self, ite_eq_right hj',
          ite_eq_right (show ¬ (j : ℕ) < min n p.j by omega), sub_self, mul_zero]
    have h3 : (∑ j : Fin d, if n ≤ (j : ℕ) then
          (if j = p.j ∧ t.j < p.j then u p.j else 0) else 0) =
        if n ≤ (p.j : ℕ) ∧ t.j < p.j then u p.j else 0 := by
      rw [ite_and, ← h1 p.j]
      by_cases h : t.j < p.j
      · simp only [h, and_true, ite_true]
      · simp only [h, and_false, ite_false, ite_self]
    simp only [hΦ]
    rw [← h2, ← h1 t.j (u t.j), ← h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : n ≤ (j : ℕ)
    · simp only [ite_eq_left h]
      exact hudec j
    · simp only [ite_eq_right h, add_zero]
  have hug : ∀ j : Fin d, ¬ (t.j < j ∧ j < p.j) → ‖u j‖ₑ ≤ Vg j := by
    intro j hj
    have h1 := TorusVariation.enorm_sub_le_rVar hr0 (g j) (Fin.zero_le
      (⟨(ξ j).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩ : Fin (m + 1)))
    rw [hg0, sub_zero] at h1
    have e : g j ⟨(ξ j).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩ = u j := by
      rw [hgU j hj]
    rwa [e] at h1
  have huc : ‖u t.j‖ₑ ≤ Vg t.j := hug _ fun c => lt_irrefl _ c.1
  have hui : ‖u p.j‖ₑ ≤ Vg p.j := hug _ fun c => lt_irrefl _ c.2
  have hVΦ : rVar r Φ ≤ ENNReal.ofReal (Vm r (DM hm f Tr ξ) y) + 2 * Vg t.j + 2 * Vg p.j := by
    have e : Φ = fun n => (ξx * (Msum (DM hm f Tr ξ) p.j x -
        Msum (DM hm f Tr ξ) (min n p.j) x) + (if n ≤ (t.j : ℕ) then u t.j else 0)) +
        (if n ≤ (p.j : ℕ) ∧ t.j < p.j then u p.j else 0) := funext hΦn
    rw [e]
    refine (TorusVariation.rVar_add_le hr1 _ _).trans (add_le_add ((TorusVariation.rVar_add_le hr1 _ _).trans
      (add_le_add ?_ ((rVar_skok hr1 _ _).trans (mul_le_mul' le_rfl huc))))
      ((rVar_wkl_skok hr1 _ _ _).trans (mul_le_mul' le_rfl hui)))
    rw [rVar_mul_unim _ hξx1]
    have e2 : (fun n : ℕ => Msum (DM hm f Tr ξ) p.j x - Msum (DM hm f Tr ξ) (min n p.j) x) =
        fun n : ℕ => -Msum (DM hm f Tr ξ) (min n p.j) x + Msum (DM hm f Tr ξ) p.j x :=
      funext fun n => by ring
    rw [e2, rVar_add_cst, rVar_neg']
    have hφ : Monotone fun n : ℕ => (⟨min n d, by omega⟩ : Fin (d + 1)) := by
      intro a b hab
      exact Fin.mk_le_mk.2 (min_le_min hab le_rfl)
    have e3 : (fun n : ℕ => Msum (DM hm f Tr ξ) (min n p.j) x) =
        fun n : ℕ => (fun k : Fin (d + 1) => Msum (DM hm f Tr ξ) (min (k : ℕ) p.j) x)
          ⟨min n d, by omega⟩ := by
      funext n
      have h : min (min n d) (p.j : ℕ) = min n p.j := by omega
      simp only [h]
    rw [e3]
    exact (TorusVariation.rVar_comp_le hr0 hφ
      (fun k : Fin (d + 1) => Msum (DM hm f Tr ξ) (min (k : ℕ) p.j) x)).trans hSm
  -- `gQ`
  have hVQ : rVar r gQ ≤ ENNReal.ofReal (3 * Vm r (DP hm f Tr ξ) y + 28 * σ) := by
    set vp : ℝ := Vm r (DP hm f Tr ξ) y with hvp
    have hgQ1 : ∀ n : ℕ, ∀ j : Fin d, t.j < j → j < p.j → n = (j : ℕ) + 1 →
        gQ n = Pik f ξ j x := by
      intro n j h1 h2 hn
      simp only [hgQ]
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left ⟨hn, h1, h2⟩]
      · intro i _ hij
        refine ite_eq_right fun c => hij (Fin.ext ?_)
        have := c.1
        omega
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hgQ0 : ∀ n : ℕ, ¬ ((t.j : ℕ) + 2 ≤ n ∧ n ≤ (p.j : ℕ)) → gQ n = 0 := by
      intro n hn
      simp only [hgQ]
      refine Finset.sum_eq_zero fun j _ => ite_eq_right fun c => hn ?_
      have h1 := Fin.lt_def.1 c.2.1
      have h2 := Fin.lt_def.1 c.2.2
      have h3 := c.1
      omega
    by_cases hci2 : t.j < p.j
    swap
    · have e : gQ = fun _ => (0 : ℂ) := by
        funext n
        refine hgQ0 n fun c => hci2 (Fin.lt_def.2 ?_)
        omega
      rw [e, rVar_cst hr0]
      exact zero_le
    have hci3 : (t.j : ℕ) < p.j := Fin.lt_def.1 hci2
    set S : ℕ → ℂ := fun k => Msum (DP hm f Tr ξ) k x with hS'
    have hSF : ∀ k : ℕ, (t.j : ℕ) + 1 ≤ k → k ≤ p.j →
        S k - S ((t.j : ℕ) + 1) = Fk f ξ k x - Fk f ξ ((t.j : ℕ) + 1) x := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        intro _
        rw [sub_self, sub_self]
      | succ k hk ih =>
        intro hk2
        have hkd : k < d := by omega
        have h1 := Msum_succ (DP hm f Tr ξ) ⟨k, hkd⟩ x
        have h2 : DP hm f Tr ξ ⟨k, hkd⟩ x = Fk f ξ (k + 1) x - Fk f ξ k x := by
          have hin : t.j < (⟨k, hkd⟩ : Fin d) ∧ (⟨k, hkd⟩ : Fin d) ≤ p.j :=
            ⟨Fin.lt_def.2 (by dsimp only; omega), Fin.le_def.2 (by dsimp only; omega)⟩
          unfold DP
          rw [ite_eq_left ((hI _).2 hin)]
          have h3 : Pik f ξ (k + 1) x = Pik f ξ k x + (Dminus f ξ ⟨k, hkd⟩ x +
              Dplus f ξ ⟨k, hkd⟩ x) := Pik_succ f ξ ⟨k, hkd⟩ x
          unfold Fk
          rw [h3]
          ring
        change S (k + 1) = S k + DP hm f Tr ξ ⟨k, hkd⟩ x at h1
        have h4 := ih (by omega)
        rw [h1, h2]
        linear_combination h4
    set c1 : ℕ := (t.j : ℕ) + 1 with hc1
    set cl : ℕ → ℕ := fun n => max c1 (min (n - 1) p.j) with hcl
    set v : ℂ := ξx * Fk f ξ c1 x with hv
    set w : ℂ := ξx * (S p.j - S c1) with hw
    have e : gQ = fun n => (ξx * (S (cl n) - S c1) +
        ((if n ≤ (p.j : ℕ) then v else 0) - (if n ≤ c1 then v else 0))) -
        (w - (if n ≤ (p.j : ℕ) then w else 0)) := by
      funext n
      by_cases h1 : n ≤ c1
      · have h2 : cl n = c1 := by
          simp only [hcl]
          omega
        have h3 : n ≤ (p.j : ℕ) := by omega
        rw [hgQ0 n (by omega), h2, ite_eq_left h3, ite_eq_left h1, ite_eq_left h3]
        ring
      by_cases h3 : n ≤ (p.j : ℕ)
      · have h2 : cl n = n - 1 := by
          simp only [hcl]
          omega
        have hn1 : n - 1 < d := by omega
        have h4 := hgQ1 n ⟨n - 1, hn1⟩ (Fin.lt_def.2 (by dsimp only; omega))
          (Fin.lt_def.2 (by dsimp only; omega)) (by dsimp only; omega)
        have h5 := hSF (n - 1) (by omega) (by omega)
        rw [h4, h2, ite_eq_left h3, ite_eq_right h1, ite_eq_left h3, h5]
        have h6 : Pik f ξ (n - 1) x = ξx * Fk f ξ (n - 1) x := Pik_eq f ξ _ x
        change Pik f ξ (n - 1) x = _
        rw [h6, hv]
        ring
      · have h2 : cl n = (p.j : ℕ) := by
          simp only [hcl]
          omega
        rw [hgQ0 n (by omega), h2, ite_eq_right h3, ite_eq_right h1, ite_eq_right h3, hw]
        ring
    have hS_cl : (rVar r fun n : ℕ => S (cl n)) ≤ ENNReal.ofReal vp := by
      have hφ : Monotone fun n : ℕ => (⟨min (cl n) d, by omega⟩ : Fin (d + 1)) := by
        intro a b hab
        refine Fin.mk_le_mk.2 (min_le_min ?_ le_rfl)
        simp only [hcl]
        omega
      have e3 : (fun n : ℕ => S (cl n)) =
          fun n : ℕ => (fun k : Fin (d + 1) => Msum (DP hm f Tr ξ) (min (k : ℕ) p.j) x)
            ⟨min (cl n) d, by omega⟩ := by
        funext n
        have h : min (min (cl n) d) (p.j : ℕ) = cl n := by
          simp only [hcl]
          omega
        simp only [h, hS']
      rw [e3]
      exact (TorusVariation.rVar_comp_le hr0 hφ
        (fun k : Fin (d + 1) => Msum (DP hm f Tr ξ) (min (k : ℕ) p.j) x)).trans hSp
    have hw_le : ‖w‖ ≤ vp := by
      have h1 := TorusVariation.enorm_sub_le_rVar hr0
        (fun k : Fin (d + 1) => Msum (DP hm f Tr ξ) (min (k : ℕ) p.j) x)
        (i := ⟨c1, by omega⟩) (j := ⟨(p.j : ℕ), by omega⟩) (Fin.mk_le_mk.2 (by omega))
      have e1 : min (p.j : ℕ) p.j = p.j := by omega
      have e2 : min c1 (p.j : ℕ) = c1 := by omega
      simp only [e1, e2] at h1
      have h2 := h1.trans hSp
      rw [← ofReal_norm] at h2
      have h3 := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ vp from ENNReal.toReal_nonneg)).1 h2
      rw [hw, norm_mul, hξx1, one_mul]
      exact h3
    have hv_le : ‖v‖ ≤ 7 * σ := by
      rw [hv, norm_mul, hξx1, one_mul]
      exact hF c1 (by omega) (by omega)
    have h1 : (rVar r fun n : ℕ => ξx * (S (cl n) - S c1)) ≤ ENNReal.ofReal vp := by
      rw [rVar_mul_unim _ hξx1, rVar_sub_cst]
      exact hS_cl
    have hskv : ∀ c : ℕ, (rVar r fun n : ℕ => if n ≤ c then v else 0) ≤
        ENNReal.ofReal (14 * σ) := by
      intro c
      refine (rVar_skok hr1 c v).trans ?_
      have e14 : (14 : ℝ) * σ = 2 * (7 * σ) := by ring
      rw [e14, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, ← ofReal_norm]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hv_le)
    have h3 : (rVar r fun n : ℕ => w - (if n ≤ (p.j : ℕ) then w else 0)) ≤
        ENNReal.ofReal (2 * vp) := by
      have e4 : (fun n : ℕ => w - (if n ≤ (p.j : ℕ) then w else 0)) =
          fun n : ℕ => -(if n ≤ (p.j : ℕ) then w else 0) + w := funext fun n => by ring
      rw [e4, rVar_add_cst, rVar_neg']
      refine (rVar_skok hr1 _ w).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, ← ofReal_norm]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hw_le)
    rw [e]
    refine (rVar_sub_le hr1 _ _).trans ((add_le_add ((TorusVariation.rVar_add_le hr1 _ _).trans
      (add_le_add h1 ((rVar_sub_le hr1 _ _).trans (add_le_add (hskv _) (hskv _))))) h3).trans
      (le_of_eq ?_))
    have hvp0' : 0 ≤ vp := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add hvp0' (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  -- assembly
  have hΦlv : (rVar r fun l : Fin (J + 1) => Φ (lv ξ (L.N x l))) ≤ 2 * rVar r Φ := by
    have e : (fun l : Fin (J + 1) => Φ (lv ξ (L.N x l))) =
        fun l => (Φ (-κ l).toNat + Φ (κ l).toNat) - Φ 0 := by
      funext l
      have h := hκa l
      rcases le_total 0 (κ l) with h0 | h0
      · have h1 : (-κ l).toNat = 0 := by omega
        have h2 : (κ l).toNat = lv ξ (L.N x l) := by omega
        rw [h1, h2]
        ring
      · have h1 : (κ l).toNat = 0 := by omega
        have h2 : (-κ l).toNat = lv ξ (L.N x l) := by omega
        rw [h1, h2]
        ring
    rw [e, rVar_sub_cst, two_mul]
    have ha : Antitone fun l : Fin (J + 1) => (-κ l).toNat := fun a b hab => by
      have h1 : κ a ≤ κ b := hκm hab
      dsimp only
      omega
    have hb : Monotone fun l : Fin (J + 1) => (κ l).toNat := fun a b hab => by
      have h1 : κ a ≤ κ b := hκm hab
      dsimp only
      omega
    exact (TorusVariation.rVar_add_le hr1 _ _).trans (add_le_add (rVar_comp_anti hr0 ha Φ)
      (TorusVariation.rVar_comp_le hr0 hb Φ))
  have hQlv : (rVar r fun l : Fin (J + 1) => if 0 < κ l then gQ (lv ξ (L.N x l)) else 0) ≤
      rVar r gQ := by
    have e : (fun l : Fin (J + 1) => if 0 < κ l then gQ (lv ξ (L.N x l)) else 0) =
        fun l => gQ (κ l).toNat := by
      funext l
      have h := hκa l
      split_ifs with h0
      · have h2 : (κ l).toNat = lv ξ (L.N x l) := by omega
        rw [h2]
      · have h2 : (κ l).toNat = 0 := by omega
        rw [h2]
        simp only [hgQ]
        exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun c => by
          have := c.1
          omega).symm
    have hb : Monotone fun l : Fin (J + 1) => (κ l).toNat := fun a b hab => by
      have h1 : κ a ≤ κ b := hκm hab
      dsimp only
      omega
    rw [e]
    exact TorusVariation.rVar_comp_le hr0 hb gQ
  have hVh : rVar r hh ≤ 6 * (Vg t.j + Vg p.j + ENNReal.ofReal B) := by
    have e : (6 : ℝ≥0∞) = 3 * 2 := by norm_num
    rw [e, mul_assoc]
    exact hdrab.trans (mul_le_mul' le_rfl (hsumA.trans (mul_le_mul' le_rfl hsumV)))
  have htot : (rVar r fun l : Fin (J + 1) => CP Tr f (L.N x l) x) ≤
      2 * rVar r Φ + rVar r gQ + 6 * (Vg t.j + Vg p.j + ENNReal.ofReal B) := by
    have e : (fun l : Fin (J + 1) => CP Tr f (L.N x l) x) =
        fun l => (Φ (lv ξ (L.N x l)) + (if 0 < κ l then gQ (lv ξ (L.N x l)) else 0)) + hh l :=
      funext hz
    rw [e]
    exact (TorusVariation.rVar_add_le hr1 _ _).trans (add_le_add ((TorusVariation.rVar_add_le hr1 _ _).trans
      (add_le_add hΦlv hQlv)) hVh)
  -- computation of the constants
  have hsum2 : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ Vg t.j ≤ ENNReal.ofReal a ∧
      Vg p.j ≤ ENNReal.ofReal b ∧ a + b ≤ 4 * A + 7 * C * σ + B := by
    have hCσ : 0 ≤ 7 * C * σ := by positivity
    by_cases h : t.j < p.j
    · exact ⟨2 * A, 7 * C * σ + B, by positivity, by positivity, hVc, hVi h, by linarith⟩
    · have e : p.j = t.j := le_antisymm (not_lt.1 h) hci
      refine ⟨2 * A, 2 * A, by positivity, by positivity, hVc, ?_, by linarith⟩
      rw [e]
      exact hVc
  obtain ⟨a, b, ha0, hb0, hVa, hVb, hab⟩ := hsum2
  refine htot.trans ?_
  have h1 : rVar r Φ ≤ ENNReal.ofReal (vm + 2 * a + 2 * b) := by
    refine hVΦ.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hvm0 (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hVa)) (mul_le_mul' le_rfl hVb)
  have h2 : 6 * (Vg t.j + Vg p.j + ENNReal.ofReal B) ≤ ENNReal.ofReal (6 * (a + b + B)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (by positivity) hB0, ENNReal.ofReal_add ha0 hb0]
    exact mul_le_mul' le_rfl (add_le_add (add_le_add hVa hVb) le_rfl)
  refine (add_le_add (add_le_add (mul_le_mul' le_rfl h1) hVQ) h2).trans ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  change 2 * (vm + 2 * a + 2 * b) + (3 * vp + 28 * σ) + 6 * (a + b + B) ≤
    (70 * C + 40) * (WT r hm W f Tr ξ y + σ)
  rw [hWT]
  have h3 : 0 ≤ C * A := mul_nonneg hC hA0
  have h4 : 0 ≤ C * B := mul_nonneg hC hB0
  have h5 : 0 ≤ C * vp := mul_nonneg hC hvp0
  have h6 : 0 ≤ C * vm := mul_nonneg hC hvm0
  have h7 : 0 ≤ C * σ := mul_nonneg hC hσ
  have e1 : (70 * C + 40) * (A + B + vp + vm + σ) =
      70 * (C * A) + 70 * (C * B) + 70 * (C * vp) + 70 * (C * vm) + 70 * (C * σ) +
        40 * A + 40 * B + 40 * vp + 40 * vm + 40 * σ := by ring
  rw [e1]
  have e2 : 7 * C * σ = 7 * (C * σ) := by ring
  rw [e2] at hab
  linarith

end Drz

end CompactVariation

#print axioms CompactVariation.Drz.drabina
#print axioms CompactVariation.Drz.card_S_le
#print axioms CompactVariation.Drz.punkt
