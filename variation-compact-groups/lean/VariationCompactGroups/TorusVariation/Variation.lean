import VariationCompactGroups.TorusVariation.Definitions
import VariationCompactGroups.TorusMaximal.Enumeration

/-!
# Calculus of the strong `r`-variation

Properties of `TorusVariation.rVar` (definition: the supremum over finite STRICTLY increasing
lists). UNCONDITIONAL. From `variation-bounds`.

* `sum_le_rVar`, `rVar_le_of`: non-decreasing lists suffice (repetitions give zero increments);
* `disjoint_le`: a sum over disjoint intervals `[s_i, e_i]` is `≤ V^r`, for arbitrarily chosen
  intervals (this is where independent partitions inside blocks enter);
* `varNorm`: `V^r` as a `TorusMaximal.SeqNorm`, `r ≥ 1`;
* `paste`: pasting variations (the counterpart of Lemma 4.2, `lem:paste`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusVariation

section General

variable {I E : Type*} [LinearOrder I] [SeminormedAddCommGroup E] {r : ℝ}

/-- A non-decreasing list `u_0 ≤ … ≤ u_n` shortens to a strictly increasing one with the same sum of
increments. -/
theorem exists_strictMono (hr : 0 < r) (z : I → E) {u : ℕ → I} (hu : Monotone u) : ∀ n : ℕ,
    ∃ (J : ℕ) (t : Fin (J + 1) → I), StrictMono t ∧ t (Fin.last J) = u n ∧
      ∑ j : Fin J, ‖z (t j.succ) - z (t j.castSucc)‖ₑ ^ r =
        ∑ i ∈ Finset.range n, ‖z (u (i + 1)) - z (u i)‖ₑ ^ r
  | 0 => ⟨0, fun _ => u 0, fun a b h => absurd h (by omega), rfl, by simp⟩
  | n + 1 => by
    obtain ⟨J, t, ht, hl, hs⟩ := exists_strictMono hr z hu n
    rcases (hu (Nat.le_succ n)).eq_or_lt with h | h
    · refine ⟨J, t, ht, by rw [hl]; exact h, ?_⟩
      rw [Finset.sum_range_succ, hs]
      have h' : u (n + 1) = u n := h.symm
      rw [h', sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hr, add_zero]
    · refine ⟨J + 1, Fin.snoc t (u (n + 1)), ?_, by simp, ?_⟩
      · rw [Fin.strictMono_iff_lt_succ]
        intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hl]
          exact h
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact ht (Fin.castSucc_lt_succ)
      · rw [Fin.sum_univ_castSucc, Finset.sum_range_succ, ← hs]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hl]

/-- The sum of increments along any non-decreasing list is `≤ V^r`. -/
theorem sum_le_rVar (hr : 0 < r) (z : I → E) {u : ℕ → I} (hu : Monotone u) (n : ℕ) :
    (∑ i ∈ Finset.range n, ‖z (u (i + 1)) - z (u i)‖ₑ ^ r) ^ (1 / r) ≤ rVar r z := by
  obtain ⟨J, t, ht, -, hs⟩ := exists_strictMono hr z hu n
  rw [← hs]
  exact le_iSup_of_le J (le_iSup_of_le t (le_iSup_of_le ht le_rfl))

/-- To bound `V^r` it suffices to bound the sums along non-decreasing lists `ℕ → I`. -/
theorem rVar_le_of {z : I → E} {B : ℝ≥0∞} (h : ∀ u : ℕ → I, Monotone u → ∀ n,
    (∑ i ∈ Finset.range n, ‖z (u (i + 1)) - z (u i)‖ₑ ^ r) ^ (1 / r) ≤ B) : rVar r z ≤ B := by
  refine iSup_le fun J => iSup_le fun t => iSup_le fun ht => ?_
  let u : ℕ → I := fun i => t ⟨min i J, by omega⟩
  have hu : Monotone u := fun a b hab => ht.monotone (by
    rw [Fin.mk_le_mk]
    omega)
  refine le_trans (le_of_eq ?_) (h u hu J)
  congr 1
  rw [← Fin.sum_univ_eq_sum_range fun i => ‖z (u (i + 1)) - z (u i)‖ₑ ^ r]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : u (j + 1) = t j.succ := congrArg t (Fin.ext (by simp))
  have e2 : u j = t j.castSucc := congrArg t (Fin.ext (by simp))
  rw [e1, e2]

theorem rVar_comp_le (hr : 0 < r) {J : Type*} [LinearOrder J] {φ : I → J} (hφ : Monotone φ)
    (z : J → E) : rVar r (fun i => z (φ i)) ≤ rVar r z :=
  rVar_le_of fun _ hu n => sum_le_rVar hr z (hφ.comp hu) n

/-- Subadditivity (Minkowski in `ℓ^r`). -/
theorem rVar_add_le (hr : 1 ≤ r) (z w : I → E) :
    rVar r (fun i => z i + w i) ≤ rVar r z + rVar r w := by
  have hr0 : 0 < r := by linarith
  refine rVar_le_of fun u hu n => ?_
  refine le_trans ?_ ((ENNReal.Lp_add_le (Finset.range n) (fun i => ‖z (u (i + 1)) - z (u i)‖ₑ)
    (fun i => ‖w (u (i + 1)) - w (u i)‖ₑ) hr).trans
      (add_le_add (sum_le_rVar hr0 z hu n) (sum_le_rVar hr0 w hu n)))
  refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  refine ENNReal.rpow_le_rpow ?_ hr0.le
  have e : z (u (i + 1)) + w (u (i + 1)) - (z (u i) + w (u i)) =
      (z (u (i + 1)) - z (u i)) + (w (u (i + 1)) - w (u i)) := by abel
  rw [e]
  exact eNorm_add_le _ _

/-- A single increment is `≤ V^r`. -/
theorem enorm_sub_le_rVar (hr : 0 < r) (z : I → E) {i j : I} (hij : i ≤ j) :
    ‖z j - z i‖ₑ ≤ rVar r z := by
  have hu : Monotone fun n : ℕ => if n = 0 then i else j := by
    refine monotone_nat_of_le_succ fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simpa using hij
    · simp [Nat.pos_iff_ne_zero.mp h]
  have h := sum_le_rVar hr z hu 1
  rw [Finset.sum_range_one, ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one] at h
  simpa using h

/-- **Disjoint intervals.** For `s_0 ≤ e_0 ≤ s_1 ≤ e_1 ≤ …` the sum `∑ |z(e_i) - z(s_i)|^r` is
`≤ V^r(z)^r`: the intervals are completed by the gaps to a single list. -/
theorem disjoint_le (hr : 0 < r) (z : I → E) {s e : ℕ → I} (h1 : ∀ i, s i ≤ e i)
    (h2 : ∀ i, e i ≤ s (i + 1)) (n : ℕ) :
    (∑ i ∈ Finset.range n, ‖z (e i) - z (s i)‖ₑ ^ r) ^ (1 / r) ≤ rVar r z := by
  let u : ℕ → I := fun k => if k % 2 = 0 then s (k / 2) else e (k / 2)
  have hu : Monotone u := by
    refine monotone_nat_of_le_succ fun k => ?_
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have a : (k + 1) % 2 = 1 := by omega
      have b : (k + 1) / 2 = k / 2 := by omega
      simp only [u, h, a, b, ite_true, one_ne_zero, ite_false]
      exact h1 _
    · have a : (k + 1) % 2 = 0 := by omega
      have b : (k + 1) / 2 = k / 2 + 1 := by omega
      simp only [u, h, a, b, ite_true, one_ne_zero, ite_false]
      exact h2 _
  refine le_trans (ENNReal.rpow_le_rpow ?_ (by positivity)) (sum_le_rVar hr z hu (2 * n))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have a : u (2 * n) = s n := by
      simp only [u, Nat.mul_mod_right, ite_true]
      congr 1
      omega
    have b : u (2 * n + 1) = e n := by
      have h : (2 * n + 1) % 2 = 1 := by omega
      simp only [u, h, one_ne_zero, ite_false]
      congr 1
      omega
    rw [a, b]
    exact le_trans (add_le_add ih le_rfl) le_self_add

end General

/-! ## `V^r` as a `SeqNorm` -/

theorem measurable_rVar {I Ω E : Type*} [LinearOrder I] [Countable I] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (r : ℝ)
    {z : Ω → I → E} (hz : ∀ i, Measurable fun ω => z ω i) :
    Measurable fun ω => rVar r (z ω) := by
  refine .iSup fun J => .iSup fun t => .iSup fun _ => ?_
  refine Measurable.pow_const (Finset.measurable_fun_sum _ fun j _ => ?_) _
  exact ((hz _).sub (hz _)).eNorm.pow_const _

/-- `V^r` as a functional in `TorusMaximal.SeqNorm`, for `r ≥ 1`. -/
def varNorm (r : ℝ) (hr : 1 ≤ r) : TorusMaximal.SeqNorm where
  Q _ _ z := rVar r z
  comp_le _ _ _ _ _ hφ z := rVar_comp_le (by linarith) hφ z
  unimod I _ z c hc := by
    have h : ∀ i j, ‖c * z i - c * z j‖ₑ = ‖z i - z j‖ₑ := fun i j => by
      rw [← mul_sub, eNorm_mul, ← ofReal_norm c, hc, ENNReal.ofReal_one, one_mul]
    simp only [rVar, h]
  meas _ _ _ _ _ _ hz := measurable_rVar r hz
  add_le _ _ z w := rVar_add_le hr z w
  fin_le M := by
    have hr0 : 0 < r := by linarith
    refine ⟨(M : ℝ≥0∞) ^ (1 / r) * 2, by finiteness, fun w B hw => ?_⟩
    refine iSup_le fun J => iSup_le fun t => iSup_le fun ht => ?_
    have hJ : J + 1 ≤ M := by
      have := Fintype.card_le_of_injective t ht.injective
      simpa using this
    calc (∑ j : Fin J, ‖w (t j.succ) - w (t j.castSucc)‖ₑ ^ r) ^ (1 / r)
        ≤ (∑ _j : Fin J, (2 * B) ^ r) ^ (1 / r) := by
          refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ =>
            ENNReal.rpow_le_rpow ?_ hr0.le) (by positivity)
          rw [two_mul]
          exact eNorm_sub_le.trans (add_le_add (hw _) (hw _))
      _ = (J : ℝ≥0∞) ^ (1 / r) * (2 * B) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
      _ ≤ (M : ℝ≥0∞) ^ (1 / r) * (2 * B) := by
          refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by positivity)) le_rfl
          exact_mod_cast (Nat.le_succ J).trans hJ
      _ = _ := by rw [mul_assoc]
  nat_le z := by
    refine iSup_le fun J => iSup_le fun t => iSup_le fun ht => ?_
    refine le_iSup_of_le (t (Fin.last J) + 1) ?_
    have hlt : ∀ j, t j < t (Fin.last J) + 1 := fun j =>
      Nat.lt_succ_of_le (ht.monotone (Fin.le_last j))
    let t' : Fin (J + 1) → Fin (t (Fin.last J) + 1) := fun j => ⟨t j, hlt j⟩
    have ht' : StrictMono t' := fun a b hab => ht hab
    exact le_iSup_of_le J (le_iSup_of_le t' (le_iSup_of_le ht' le_rfl))

/-! ## Khintchine's inequality for complex numbers -/

/-- The scalar Khintchine inequality (from `TorusBasis.kahane_khintchine` for `ℂ` as a space over
`ℝ`). Signs are subsets `t ⊆ {0, …, n-1}`. -/
theorem khin {P : ℝ} (hP : 0 < P) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ) (z : ℕ → ℂ),
    A⁻¹ * (∑ j ∈ Finset.range n, ‖z j‖ ^ 2) ^ (P / 2) ≤
      (∑ t ∈ (Finset.range n).powerset,
        ‖∑ j ∈ Finset.range n, (if j ∈ t then z j else -z j)‖ ^ P) / 2 ^ n ∧
    (∑ t ∈ (Finset.range n).powerset,
        ‖∑ j ∈ Finset.range n, (if j ∈ t then z j else -z j)‖ ^ P) / 2 ^ n ≤
      A * (∑ j ∈ Finset.range n, ‖z j‖ ^ 2) ^ (P / 2) := by
  obtain ⟨A, hA1, hA⟩ := TorusBasis.kahane_khintchine.{0, 0} hP
  refine ⟨A, hA1, fun n z => ?_⟩
  have h := hA ℕ ℂ (Finset.range n) z
  rw [Finset.card_range] at h
  exact h

/-! ## Pasting variations -/

/-- The variation of a sequence is `≤ 2 ‖·‖_{ℓ^r}` (for a finite sequence `w_0, …, w_{M-1}`). -/
theorem rVar_le_two_mul {E : Type*} [SeminormedAddCommGroup E] {r : ℝ} (hr : 1 ≤ r) {M : ℕ}
    (w : Fin M → E) : rVar r w ≤ 2 * (∑ i, ‖w i‖ₑ ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  refine iSup_le fun J => iSup_le fun t => iSup_le fun ht => ?_
  have h1 : ∀ f : Fin J → Fin (J + 1), Function.Injective f →
      (∑ j, ‖w (t (f j))‖ₑ ^ r) ^ (1 / r) ≤ (∑ i, ‖w i‖ₑ ^ r) ^ (1 / r) := by
    classical
    intro f hf
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [← Finset.sum_image (s := Finset.univ) (g := fun j => t (f j)) (f := fun i => ‖w i‖ₑ ^ r)
      fun a _ b _ h => hf (ht.injective h)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc (∑ j : Fin J, ‖w (t j.succ) - w (t j.castSucc)‖ₑ ^ r) ^ (1 / r)
      ≤ (∑ j : Fin J, (‖w (t j.succ)‖ₑ + ‖w (t j.castSucc)‖ₑ) ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ =>
          ENNReal.rpow_le_rpow eNorm_sub_le hr0.le) (by positivity)
    _ ≤ _ := ENNReal.Lp_add_le _ _ _ hr
    _ ≤ _ := add_le_add (h1 _ (Fin.succ_injective J)) (h1 _ (Fin.castSucc_injective J))
    _ = _ := (two_mul _).symm

/-- **Pasting variations** (the counterpart of Lemma 4.2). Let `κ : ℕ → ℕ` be non-decreasing (the
block number), `z_N = α(κ_N) + β_N`, and let `β` within a block have increments like those of a
sequence `Z` on a set `I` along the positions `pos N`, counted from the start of the block
`st (κ_N)`, where `β = 0`. Then `V^r(z) ≤ V^r(α) + 3 V^r(Z)`. The partitions inside different blocks
are arbitrary and independent: they are handled by `disjoint_le`. -/
theorem paste {E : Type*} [SeminormedAddCommGroup E] {r : ℝ} (hr : 1 ≤ r) {I : Type*}
    [LinearOrder I] {κ : ℕ → ℕ} (hκ : Monotone κ) (α : ℕ → E) (β : ℕ → E) (Z : I → E)
    (pos : ℕ → I) (st : ℕ → I) (hpos : Monotone pos) (h1 : ∀ N, st (κ N) ≤ pos N)
    (h2 : ∀ N M, κ N < κ M → pos N ≤ st (κ M))
    (h3 : ∀ N, ‖β N‖ₑ = ‖Z (pos N) - Z (st (κ N))‖ₑ)
    (h4 : ∀ N M, κ N = κ M → ‖β M - β N‖ₑ = ‖Z (pos M) - Z (pos N)‖ₑ) :
    rVar r (fun N : ℕ => α (κ N) + β N) ≤ rVar r α + 3 * rVar r Z := by
  classical
  have hr0 : 0 < r := by linarith
  refine (rVar_add_le hr (fun N => α (κ N)) β).trans
    (add_le_add (rVar_comp_le hr0 hκ α) (rVar_le_of fun u hu n => ?_))
  -- three families of disjoint intervals
  let A : ℕ → ℝ≥0∞ := fun i => if κ (u i) = κ (u (i + 1)) then ‖β (u (i + 1)) - β (u i)‖ₑ else 0
  let B : ℕ → ℝ≥0∞ := fun i => if κ (u i) = κ (u (i + 1)) then 0 else ‖β (u i)‖ₑ
  let C : ℕ → ℝ≥0∞ := fun i => if κ (u i) = κ (u (i + 1)) then 0 else ‖β (u (i + 1))‖ₑ
  have hle : ∀ i, κ (u i) ≤ κ (u (i + 1)) := fun i => hκ (hu (Nat.le_succ i))
  have hA : (∑ i ∈ Finset.range n, A i ^ r) ^ (1 / r) ≤ rVar r Z := by
    have h := disjoint_le hr0 Z (s := fun i => pos (u i))
      (e := fun i => if κ (u i) = κ (u (i + 1)) then pos (u (i + 1)) else pos (u i))
      (fun i => by
        split_ifs
        exacts [hpos (hu (Nat.le_succ i)), le_rfl])
      (fun i => by
        split_ifs
        exacts [le_rfl, hpos (hu (Nat.le_succ i))]) n
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [A]
    split_ifs with hi
    · rw [h4 _ _ hi]
    · rw [sub_self, eNorm_zero]
  have hB : (∑ i ∈ Finset.range n, B i ^ r) ^ (1 / r) ≤ rVar r Z := by
    have h := disjoint_le hr0 Z (s := fun i => st (κ (u i)))
      (e := fun i => if κ (u i) = κ (u (i + 1)) then st (κ (u i)) else pos (u i))
      (fun i => by
        split_ifs
        exacts [le_rfl, h1 _])
      (fun i => by
        split_ifs with hi
        · rw [hi]
        · exact h2 _ _ (lt_of_le_of_ne (hle i) hi)) n
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B]
    split_ifs with hi
    · rw [sub_self, eNorm_zero]
    · rw [h3]
  have hC : (∑ i ∈ Finset.range n, C i ^ r) ^ (1 / r) ≤ rVar r Z := by
    have h := disjoint_le hr0 Z
      (s := fun i => if κ (u i) = κ (u (i + 1)) then pos (u (i + 1)) else st (κ (u (i + 1))))
      (e := fun i => pos (u (i + 1)))
      (fun i => by
        split_ifs
        exacts [le_rfl, h1 _])
      (fun i => by
        split_ifs with hi
        · exact hpos (hu (Nat.le_succ (i + 1)))
        · exact h2 _ _ (lt_of_le_of_ne (hle (i + 1)) hi)) n
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [C]
    split_ifs with hi
    · rw [sub_self, eNorm_zero]
    · rw [h3]
  have hsum : ∀ i, ‖β (u (i + 1)) - β (u i)‖ₑ ≤ A i + (B i + C i) := by
    intro i
    simp only [A, B, C]
    split_ifs
    · simp
    · rw [zero_add, add_comm ‖β (u i)‖ₑ]
      exact eNorm_sub_le
  calc (∑ i ∈ Finset.range n, ‖β (u (i + 1)) - β (u i)‖ₑ ^ r) ^ (1 / r)
      ≤ (∑ i ∈ Finset.range n, (A i + (B i + C i)) ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ =>
          ENNReal.rpow_le_rpow (hsum i) hr0.le) (by positivity)
    _ ≤ (∑ i ∈ Finset.range n, A i ^ r) ^ (1 / r) +
        (∑ i ∈ Finset.range n, (B i + C i) ^ r) ^ (1 / r) := ENNReal.Lp_add_le _ _ _ hr
    _ ≤ rVar r Z + (rVar r Z + rVar r Z) := add_le_add hA
        ((ENNReal.Lp_add_le _ _ _ hr).trans (add_le_add hB hC))
    _ = 3 * rVar r Z := by ring

end TorusVariation
