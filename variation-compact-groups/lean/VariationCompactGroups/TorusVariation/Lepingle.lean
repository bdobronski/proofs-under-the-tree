import VariationCompactGroups.TorusVariation.Variation
import Mathlib.Probability.Martingale.OptionalSampling

/-!
# Lépingle's inequality (unweighted) as a THEOREM

`TorusVariation.lepingleTheorem : LepingleTheorem`, UNCONDITIONAL. The paper `variation-bounds`
cites it from Zorin-Kranich (arXiv:1908.05937, Theorem 1.1 with weight `1`). The proof is a variant
of his proof (ibid., Section 2).

* Pathwise part. For a path `a_0, …, a_n` and `ε > 0` the anchor `anc ε a t` changes to `a_t` when
  `|a_t - anchor| ≥ 2 ε N_t`, `N_t = max_{s ≤ t} |a_s|`. Every increment `|a_t - a_s|` is comparable
  with a jump of the anchor on the interval `(s, t]` for `ε = 2^{-(m+2)}` with a suitable `m`
  (`exists_jump`). Hence `V^r(a) ≤ 2 N_n + 8 ∑_m 2^{-m(r-2)/2} S_m`, where `S_m` is the square
  function of the jumps of the anchor (`path_bound`).
* Probabilistic part. The jumps of the anchor are increments of the martingale sampled at stopping
  times, so `‖S_m‖_p ≤ b ‖X_n‖_p` (Burkholder's square function inequality and the optional sampling
  theorem from Mathlib); `N_n`
  is estimated by Doob.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace TorusVariation

open TorusBasis TorusMaximal

/-! ## Pathwise part -/

section Path

variable (ε : ℝ) (a : ℕ → ℂ)

/-- `N_t = max_{s ≤ t} |a_s|`. -/
def mx (t : ℕ) : ℝ := (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one fun s => ‖a s‖

/-- The anchor: the last value from which the path has moved away by at least `2 ε N_t`. -/
def anc : ℕ → ℂ
  | 0 => a 0
  | t + 1 => if ε * (2 * mx a (t + 1)) ≤ ‖a (t + 1) - anc t‖ then a (t + 1) else anc t

/-- The number of jumps of the anchor up to time `t`. -/
def cnt : ℕ → ℕ
  | 0 => 0
  | t + 1 => if ε * (2 * mx a (t + 1)) ≤ ‖a (t + 1) - anc ε a t‖ then cnt t + 1 else cnt t

variable {ε a}

theorem norm_le_mx {s t : ℕ} (h : s ≤ t) : ‖a s‖ ≤ mx a t :=
  Finset.le_sup' (fun s => ‖a s‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem mx_nonneg (t : ℕ) : 0 ≤ mx a t := (norm_nonneg _).trans (norm_le_mx (Nat.zero_le t))

theorem mx_mono {s t : ℕ} (h : s ≤ t) : mx a s ≤ mx a t :=
  Finset.sup'_le _ _ fun _ hk => norm_le_mx ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans h)

theorem exists_mx (t : ℕ) : ∃ s ≤ t, mx a t = ‖a s‖ := by
  obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (t + 1))
    Finset.nonempty_range_add_one fun s => ‖a s‖
  exact ⟨s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), h⟩

theorem norm_sub_anc (hε : 0 ≤ ε) (t : ℕ) : ‖a t - anc ε a t‖ ≤ ε * (2 * mx a t) := by
  have h0 : 0 ≤ ε * (2 * mx a t) := mul_nonneg hε (by have := mx_nonneg (a := a) t; linarith)
  cases t with
  | zero => simpa [anc] using h0
  | succ t =>
    rw [anc]
    split_ifs with h
    · rw [sub_self, norm_zero]
      exact h0
    · exact (not_le.mp h).le

/-- With no jumps on `(i, t]` the anchor is constant. -/
theorem anc_const {i t : ℕ} (hit : i ≤ t)
    (h : ∀ j, i ≤ j → j < t → ¬ ε * (2 * mx a (j + 1)) ≤ ‖a (j + 1) - anc ε a j‖) :
    anc ε a t = anc ε a i := by
  induction t, hit using Nat.le_induction with
  | base => rfl
  | succ t hit ih =>
    rw [anc, ite_eq_right (h t hit (Nat.lt_succ_self t))]
    exact ih fun j h1 h2 => h j h1 (h2.trans (Nat.lt_succ_self t))

/-- If `|a_t - a_s| > 4 ε N_t`, then the anchor jumps on `(s, t]`, and the last jump is
`≥ ε N_t`. -/
theorem exists_jump (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) {s t : ℕ} (hst : s ≤ t)
    (h : 2 * (ε * (2 * mx a t)) < ‖a t - a s‖) :
    ∃ i, s ≤ i ∧ i < t ∧ ε * mx a t ≤ ‖anc ε a (i + 1) - anc ε a i‖ := by
  classical
  let P : ℕ → Prop := fun i => s ≤ i ∧ i < t ∧ ε * (2 * mx a (i + 1)) ≤ ‖a (i + 1) - anc ε a i‖
  have hmt := mx_nonneg (a := a) t
  -- there is a jump
  have hex : ∃ i, P i := by
    by_contra hno
    have hc : anc ε a t = anc ε a s := anc_const hst fun j h1 h2 h3 => hno ⟨j, h1, h2, h3⟩
    have h1 := norm_sub_anc (a := a) hε t
    have h2 := norm_sub_anc (a := a) hε s
    have h3 : ε * (2 * mx a s) ≤ ε * (2 * mx a t) :=
      mul_le_mul_of_nonneg_left (by linarith [mx_mono (a := a) hst]) hε
    have h4 : ‖a t - a s‖ ≤ ‖a t - anc ε a t‖ + ‖a s - anc ε a s‖ := by
      have e : a t - a s = (a t - anc ε a t) - (a s - anc ε a s) := by rw [hc]; ring
      rw [e]
      exact norm_sub_le _ _
    linarith
  -- the last jump
  obtain ⟨i₀, hi₀⟩ := hex
  let i := Nat.findGreatest P t
  have hi : P i := Nat.findGreatest_spec hi₀.2.1.le hi₀
  have hlast : ∀ j, i < j → j < t → ¬ P j := fun j h1 h2 => Nat.findGreatest_is_greatest h1 h2.le
  obtain ⟨h1, h2, h3⟩ := hi
  have hanc : anc ε a (i + 1) = a (i + 1) := by rw [anc, ite_eq_left h3]
  refine ⟨i, h1, h2, ?_⟩
  -- `N_{i+1} ≥ N_t / 2`
  have hhalf : mx a t / 2 ≤ mx a (i + 1) := by
    obtain ⟨τ, hτ, hτm⟩ := exists_mx (a := a) t
    rcases le_or_gt τ (i + 1) with hτi | hτi
    · have := norm_le_mx (a := a) hτi
      rw [← hτm] at this
      linarith
    · obtain ⟨σ, rfl⟩ : ∃ σ, τ = σ + 1 := ⟨τ - 1, by omega⟩
      have hσ : anc ε a σ = anc ε a (i + 1) := anc_const (by omega) fun j h4 h5 h6 =>
        hlast j (by omega) (by omega) ⟨by omega, by omega, h6⟩
      have hno : ¬ ε * (2 * mx a (σ + 1)) ≤ ‖a (σ + 1) - anc ε a σ‖ := fun h6 =>
        hlast σ (by omega) (by omega) ⟨by omega, by omega, h6⟩
      rw [hσ, hanc, not_le] at hno
      have h4 : mx a (σ + 1) = mx a t := le_antisymm (mx_mono hτ) (hτm ▸ norm_le_mx le_rfl)
      rw [h4] at hno
      have h5 : ‖a (σ + 1)‖ ≤ ‖a (σ + 1) - a (i + 1)‖ + ‖a (i + 1)‖ := by
        have := norm_add_le (a (σ + 1) - a (i + 1)) (a (i + 1))
        rwa [sub_add_cancel] at this
      have h6 : ε * (2 * mx a t) ≤ mx a t / 2 := by nlinarith
      have h7 := norm_le_mx (a := a) (le_refl (i + 1))
      rw [← hτm] at h5
      linarith
  rw [hanc]
  refine le_trans ?_ h3
  nlinarith

end Path

/-- The scale `ε_m = 2^{-(m+2)}`. -/
def ee (m : ℕ) : ℝ := (1 / 2) ^ (m + 2)

theorem ee_pos (m : ℕ) : 0 < ee m := by unfold ee; positivity

theorem ee_le (m : ℕ) : ee m ≤ 1 / 4 := by
  have h : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [ee, pow_add]
  linarith

/-- The square function of the jumps of the anchor at scale `m`. -/
def SS (n m : ℕ) (a : ℕ → ℂ) : ℝ≥0∞ :=
  (∑ i ∈ Finset.range n, ‖anc (ee m) a (i + 1) - anc (ee m) a i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

/-- **Pathwise estimate**: `V^r(a_0, …, a_n) ≤ 2 N_n + 8 ∑_m (2^{-m})^{(r-2)/2} S_m`. -/
theorem path_bound {r : ℝ} (hr : 2 < r) (n : ℕ) (a : ℕ → ℂ) :
    rVar r (fun j : Fin (n + 1) => a j) ≤ ENNReal.ofReal (2 * mx a n) +
      8 * ∑' m : ℕ, ENNReal.ofReal ((1 / 2) ^ m) ^ ((r - 2) / 2) * SS n m a := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r - 2 := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = ENNReal.ofReal (2 * mx a n) := ⟨_, rfl⟩
  obtain ⟨Sg, hSg⟩ : ∃ Sg, Sg =
    ∑' m : ℕ, ENNReal.ofReal ((1 / 2) ^ m) ^ ((r - 2) / 2) * SS n m a := ⟨_, rfl⟩
  let J : ℕ → ℕ → ℝ≥0∞ := fun m i => ‖anc (ee m) a (i + 1) - anc (ee m) a i‖ₑ
  let w : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal ((1 / 2) ^ m)
  let g : ℕ → ℝ≥0∞ := fun i => ∑' m : ℕ, (w m * B) ^ (r - 2) * (8 * J m i) ^ (2 : ℝ)
  -- a single increment
  have hterm : ∀ s t, s ≤ t → t ≤ n → ‖a t - a s‖ₑ ^ r ≤ ∑ i ∈ Finset.Ico s t, g i := by
    intro s t hst htn
    rcases (norm_nonneg (a t - a s)).eq_or_lt with h0 | h0
    · rw [← ofReal_norm, ← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr0]
      exact zero_le
    · have hM : ‖a t - a s‖ ≤ 2 * mx a t := by
        have h1 := norm_sub_le (a t) (a s)
        have h2 := norm_le_mx (a := a) (le_refl t)
        have h3 := norm_le_mx (a := a) hst
        linarith
      have hM0 : 0 < 2 * mx a t := h0.trans_le hM
      obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one (div_pos h0 hM0)
        ((div_le_one hM0).mpr hM) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [lt_div_iff₀ hM0] at hm1
      rw [div_le_iff₀ hM0] at hm2
      obtain ⟨i, hi1, hi2, hi3⟩ := exists_jump (a := a) (ee_pos m).le (ee_le m) hst (by
        refine lt_of_eq_of_lt ?_ hm1
        rw [ee, pow_succ (1 / 2 : ℝ) (m + 1)]
        ring)
      have hJ : ‖a t - a s‖ ≤ 8 * ‖anc (ee m) a (i + 1) - anc (ee m) a i‖ := by
        have e : (1 / 2 : ℝ) ^ m * (2 * mx a t) = 8 * (ee m * mx a t) := by
          rw [ee, pow_add]
          ring
        rw [e] at hm2
        linarith
      have hB' : ‖a t - a s‖ₑ ≤ w m * B := by
        rw [← ofReal_norm, hB, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (hm2.trans ?_)
        exact mul_le_mul_of_nonneg_left (by linarith [mx_mono (a := a) htn]) (by positivity)
      have hJ' : ‖a t - a s‖ₑ ≤ 8 * J m i := by
        have h1 := ENNReal.ofReal_le_ofReal hJ
        rwa [ENNReal.ofReal_mul (by norm_num), ofReal_norm, ofReal_norm,
          ENNReal.ofReal_ofNat] at h1
      calc ‖a t - a s‖ₑ ^ r = ‖a t - a s‖ₑ ^ (r - 2) * ‖a t - a s‖ₑ ^ (2 : ℝ) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ hr2.le (by norm_num), sub_add_cancel]
        _ ≤ (w m * B) ^ (r - 2) * (8 * J m i) ^ (2 : ℝ) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hB' hr2.le) (ENNReal.rpow_le_rpow hJ' (by norm_num))
        _ ≤ g i := ENNReal.le_tsum (f := fun m => (w m * B) ^ (r - 2) * (8 * J m i) ^ (2 : ℝ)) m
        _ ≤ _ := Finset.single_le_sum (f := g) (fun _ _ => zero_le)
            (Finset.mem_Ico.mpr ⟨hi1, hi2⟩)
  -- the sum over increments
  have hsum : ∀ u : ℕ → Fin (n + 1), Monotone u → ∀ L,
      ∑ l ∈ Finset.range L, ‖a (u (l + 1)) - a (u l)‖ₑ ^ r ≤ ∑ i ∈ Finset.range n, g i := by
    intro u hu L
    have h1 : ∀ L, ∑ l ∈ Finset.range L, ‖a (u (l + 1)) - a (u l)‖ₑ ^ r ≤
        ∑ i ∈ Finset.Ico (u 0 : ℕ) (u L), g i := by
      intro L
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ, ← Finset.sum_Ico_consecutive g
          (Fin.le_def.mp (hu (Nat.zero_le L))) (Fin.le_def.mp (hu (Nat.le_succ L)))]
        exact add_le_add ih (hterm _ _ (Fin.le_def.mp (hu (Nat.le_succ L)))
          (Nat.lt_succ_iff.mp (u (L + 1)).isLt))
    refine (h1 L).trans (Finset.sum_le_sum_of_subset fun i hi => ?_)
    have h2 := (Finset.mem_Ico.mp hi).2
    have h3 := (u L).isLt
    exact Finset.mem_range.mpr (by omega)
  -- `∑ g_i ≤ B^{r-2} (8 Sg)²`
  have hG : ∑ i ∈ Finset.range n, g i ≤ B ^ (r - 2) * (8 * Sg) ^ (2 : ℝ) := by
    have e1 : ∑ i ∈ Finset.range n, g i =
        ∑' m : ℕ, B ^ (r - 2) * (8 * (w m ^ ((r - 2) / 2) * SS n m a)) ^ (2 : ℝ) := by
      simp only [g]
      rw [← Summable.tsum_finsetSum fun i _ => ENNReal.summable]
      refine tsum_congr fun m => ?_
      rw [← Finset.mul_sum]
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.mul_rpow_of_nonneg _ _ hr2.le, SS, ← ENNReal.rpow_mul]
      rw [← Finset.mul_sum, show (r - 2) / 2 * 2 = r - 2 by ring,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      ring
    rw [e1, ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    let x : ℕ → ℝ≥0∞ := fun m => 8 * (w m ^ ((r - 2) / 2) * SS n m a)
    have hx : ∑' m, x m = 8 * Sg := by rw [hSg, ENNReal.tsum_mul_left]
    rw [← hx]
    calc ∑' m, x m ^ (2 : ℝ) ≤ ∑' m, x m * ∑' m, x m := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          rw [ENNReal.rpow_two, sq]
          exact mul_le_mul' le_rfl (ENNReal.le_tsum m)
      _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.rpow_two, sq]
  refine rVar_le_of fun u hu L => ?_
  rw [← hB, ← hSg]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B + 8 * Sg := ⟨_, rfl⟩
  rw [← hY]
  calc (∑ l ∈ Finset.range L, ‖a (u (l + 1)) - a (u l)‖ₑ ^ r) ^ (1 / r)
      ≤ (Y ^ (r - 2) * Y ^ (2 : ℝ)) ^ (1 / r) := by
        refine ENNReal.rpow_le_rpow (((hsum u hu L).trans hG).trans ?_) (by positivity)
        exact mul_le_mul' (ENNReal.rpow_le_rpow (hY ▸ le_self_add) hr2.le)
          (ENNReal.rpow_le_rpow (hY ▸ le_add_self) (by norm_num))
    _ = Y := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hr2.le (by norm_num), sub_add_cancel,
          ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-! ## Stopping times -/

section Times

variable (ε : ℝ) (n : ℕ)

/-- The time of the `j`-th jump of the anchor, or `n` if there are fewer jumps. -/
def tau (a : ℕ → ℂ) (j : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨n, .inr rfl⟩ : ∃ t, j ≤ cnt ε a t ∨ t = n)

variable {ε n}

theorem tau_le_iff {a : ℕ → ℂ} {j t : ℕ} :
    tau ε n a j ≤ t ↔ ∃ s ≤ t, j ≤ cnt ε a s ∨ s = n := by
  classical
  unfold tau
  exact Nat.find_le_iff _ _

theorem tau_le (a : ℕ → ℂ) (j : ℕ) : tau ε n a j ≤ n := tau_le_iff.mpr ⟨n, le_rfl, .inr rfl⟩

theorem tau_mono (a : ℕ → ℂ) : Monotone (tau ε n a) := by
  intro j k hjk
  obtain ⟨s, hs, h⟩ := tau_le_iff.mp (le_refl (tau ε n a k))
  exact tau_le_iff.mpr ⟨s, hs, h.imp_left hjk.trans⟩

theorem cnt_mono (a : ℕ → ℂ) : Monotone (cnt ε a) := monotone_nat_of_le_succ fun t => by
  rw [cnt]
  split_ifs
  exacts [Nat.le_succ _, le_rfl]

theorem cnt_le (a : ℕ → ℂ) : ∀ t, cnt ε a t ≤ t
  | 0 => le_rfl
  | t + 1 => by
    have := cnt_le a t
    rw [cnt]
    split_ifs <;> omega

/-- `anchor_t = a_{τ_{cnt t}}` for `t ≤ n`. -/
theorem anc_eq_tau (a : ℕ → ℂ) : ∀ t ≤ n, anc ε a t = a (tau ε n a (cnt ε a t))
  | 0, _ => by
    have h : tau ε n a (cnt ε a 0) = 0 :=
      Nat.le_zero.mp (tau_le_iff.mpr ⟨0, le_rfl, .inl le_rfl⟩)
    rw [h, anc]
  | t + 1, ht => by
    by_cases h : ε * (2 * mx a (t + 1)) ≤ ‖a (t + 1) - anc ε a t‖
    · have hc : cnt ε a (t + 1) = cnt ε a t + 1 := by rw [cnt, ite_eq_left h]
      have hτ : tau ε n a (cnt ε a (t + 1)) = t + 1 := by
        refine le_antisymm (tau_le_iff.mpr ⟨t + 1, le_rfl, .inl le_rfl⟩) ?_
        by_contra hlt
        obtain ⟨s, hs, h'⟩ := tau_le_iff.mp (Nat.lt_succ_iff.mp (not_le.mp hlt))
        rcases h' with h' | h'
        · have := cnt_mono (ε := ε) a hs
          omega
        · omega
      rw [hτ, anc, ite_eq_left h]
    · have hc : cnt ε a (t + 1) = cnt ε a t := by rw [cnt, ite_eq_right h]
      rw [hc, anc, ite_eq_right h]
      exact anc_eq_tau a t (by omega)

/-- The sum of squares of the jumps of the anchor is a sum over the successive times `τ_j`. -/
theorem sum_jumps (a : ℕ → ℂ) : ∀ t ≤ n,
    ∑ i ∈ Finset.range t, ‖anc ε a (i + 1) - anc ε a i‖ ^ 2 =
      ∑ j ∈ Finset.range (cnt ε a t), ‖a (tau ε n a (j + 1)) - a (tau ε n a j)‖ ^ 2
  | 0, _ => by simp [cnt]
  | t + 1, ht => by
    rw [Finset.sum_range_succ, sum_jumps a t (by omega)]
    by_cases h : ε * (2 * mx a (t + 1)) ≤ ‖a (t + 1) - anc ε a t‖
    · have hc : cnt ε a (t + 1) = cnt ε a t + 1 := by rw [cnt, ite_eq_left h]
      rw [hc, Finset.sum_range_succ, ← hc, anc_eq_tau (n := n) a (t + 1) ht,
        anc_eq_tau (n := n) a t (by omega)]
    · have hc : cnt ε a (t + 1) = cnt ε a t := by rw [cnt, ite_eq_right h]
      have ha : anc ε a (t + 1) = anc ε a t := by rw [anc, ite_eq_right h]
      rw [hc, ha, sub_self, norm_zero]
      simp

end Times

/-! ## Probabilistic part -/

section Prob

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℂ}

/-- Measurability of the maximum with respect to any σ-algebra (used for `ℱ_t`). -/
theorem mx_meas {Ω : Type} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ} (t : ℕ)
    (h : ∀ s ≤ t, Measurable (X s)) : Measurable fun ω => mx (fun s => X s ω) t :=
  Finset.measurable_range_sup'' fun s hs => (h s hs).norm

/-- One step of the recursion for the anchor and the counter preserves measurability (used for
`ℱ_{t+1}`). -/
theorem step_meas {Ω : Type} [MeasurableSpace Ω] {N : Ω → ℝ} {x y : Ω → ℂ} {k : Ω → ℕ} (ε : ℝ)
    (hN : Measurable N) (hx : Measurable x) (hy : Measurable y) (hk : Measurable k) :
    Measurable (fun ω => if ε * (2 * N ω) ≤ ‖x ω - y ω‖ then x ω else y ω) ∧
      Measurable fun ω => if ε * (2 * N ω) ≤ ‖x ω - y ω‖ then k ω + 1 else k ω := by
  have hc : MeasurableSet {ω | ε * (2 * N ω) ≤ ‖x ω - y ω‖} :=
    measurableSet_le ((hN.const_mul 2).const_mul ε) (hx.sub hy).norm
  exact ⟨Measurable.ite hc hx hy, Measurable.ite hc (hk.add_const 1) hk⟩

theorem measurable_mx (hX : ∀ t, StronglyMeasurable[ℱ t] (X t)) (t : ℕ) :
    Measurable[ℱ t] fun ω => mx (fun s => X s ω) t :=
  @mx_meas Ω (ℱ t) X t fun s hs => ((hX s).mono (ℱ.mono hs)).measurable

theorem measurable_anc_cnt (hX : ∀ t, StronglyMeasurable[ℱ t] (X t)) (ε : ℝ) : ∀ t,
    Measurable[ℱ t] (fun ω => anc ε (fun s => X s ω) t) ∧
      Measurable[ℱ t] fun ω => cnt ε (fun s => X s ω) t
  | 0 => ⟨(hX 0).measurable, measurable_const⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := measurable_anc_cnt hX ε t
    exact @step_meas Ω (ℱ (t + 1)) _ _ _ _ ε (measurable_mx hX (t + 1)) (hX (t + 1)).measurable
      (h1.mono (ℱ.mono (Nat.le_succ t)) le_rfl) (h2.mono (ℱ.mono (Nat.le_succ t)) le_rfl)

theorem isStoppingTime_tau (hX : ∀ t, StronglyMeasurable[ℱ t] (X t)) (ε : ℝ) (n j : ℕ) :
    IsStoppingTime ℱ fun ω => WithTop.some (tau ε n (fun s => X s ω) j) := by
  intro t
  have e : {ω | WithTop.some (tau ε n (fun s => X s ω) j) ≤ WithTop.some t} =
      ⋃ s ∈ Finset.range (t + 1), {ω | j ≤ cnt ε (fun s => X s ω) s} ∪ {_ω | s = n} := by
    ext ω
    rw [Set.mem_ofPred_eq, WithTop.coe_le_coe, tau_le_iff]
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop]
  change MeasurableSet[ℱ t] {ω | WithTop.some (tau ε n (fun s => X s ω) j) ≤ WithTop.some t}
  rw [e]
  refine Finset.measurableSet_biUnion _ fun s hs => MeasurableSet.union ?_ (.const _)
  have hs' : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  exact ((measurable_anc_cnt hX ε s).2.mono (ℱ.mono hs') le_rfl) (measurableSet_Ici (a := j))

/-- **The square function of the jumps of the anchor**: `‖S_m‖_p ≤ b ‖X_n‖_p`. -/
theorem nrm_SS_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) {b : ℝ} (hb : SqBound p b)
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : Martingale X ℱ μ)
    (hL : ∀ j, MemLp (X j) p μ) (n m : ℕ) :
    nrm p.toReal μ (fun ω => SS n m fun s => X s ω) ≤
      ENNReal.ofReal b * nrm p.toReal μ fun ω => ‖X n ω‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp.ne
  have hXs := hX.stronglyAdapted
  let ε := ee m
  have hτ := isStoppingTime_tau (ℱ := ℱ) hXs ε n
  -- the filtration `ℱ_{τ_j}`
  let G : Filtration ℕ mΩ :=
    { seq := fun j => (hτ j).measurableSpace
      mono' := fun i j hij => IsStoppingTime.measurableSpace_mono (hτ i) (hτ j) fun ω =>
        WithTop.coe_le_coe.mpr (tau_mono _ hij)
      le' := fun j => (hτ j).measurableSpace_le }
  let Y : ℕ → Ω → ℂ := fun j => μ[X n | G j]
  have hY : Martingale Y G μ := martingale_condExp (X n) G μ
  have hYL : ∀ j, MemLp (Y j) p μ := fun j => (hL n).condExp hp1.le
  -- `Y_j = X_{τ_j}` almost everywhere
  have hYX : ∀ j, ∀ᵐ ω ∂μ, Y j ω = X (tau ε n (fun s => X s ω) j) ω := by
    intro j
    have h := hX.stoppedValue_ae_eq_condExp_of_le_const (hτ j) (n := n) fun ω =>
      WithTop.coe_le_coe.mpr (tau_le _ j)
    filter_upwards [h] with ω hω
    exact hω.symm
  have hsq := (hb Ω μ G Y hY hYL n).2
  have hYn : eLpNorm (Y n) p μ ≤ eLpNorm (X n) p μ := eLpNorm_condExp_le_eLpNorm _ hp1.le
  have h1 := hsq.trans (mul_le_mul' le_rfl hYn)
  rw [eLpNorm_eq_nrm hp0 hp.ne (memLp_square_function fun j _ => hYL j).2.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne (hL n).aestronglyMeasurable] at h1
  refine le_trans (nrm_mono hP0.le ?_) h1
  filter_upwards [ae_all_iff.mpr hYX] with ω hω
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℂ, a = fun s => X s ω := ⟨_, rfl⟩
  have e1 : SS n m (fun s => X s ω) =
      ENNReal.ofReal √(∑ i ∈ Finset.range n, ‖anc ε a (i + 1) - anc ε a i‖ ^ 2) := by
    rw [SS, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ha]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ofReal_norm]
  rw [e1, Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  rw [sum_jumps a n le_rfl, Finset.sum_range_succ']
  have hω' : ∀ j, Y j ω = a (tau ε n a j) := fun j => by rw [hω j, ha]
  have e2 : ∀ j, mdiff Y (j + 1) ω = a (tau ε n a (j + 1)) - a (tau ε n a j) := fun j => by
    simp only [mdiff, hω']
  simp only [e2]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (cnt_le a n)) fun _ _ _ => sq_nonneg _) ?_
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Minkowski's inequality for a series. -/
theorem nrm_tsum_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : ℝ} (hP : 1 ≤ P)
    {G : ℕ → α → ℝ≥0∞} (hG : ∀ m, AEMeasurable (G m) μ) :
    nrm P μ (fun x => ∑' m, G m x) ≤ ∑' m, nrm P μ (G m) := by
  have hP0 : 0 < P := by linarith
  have h1 : ∫⁻ x, (∑' m, G m x) ^ P ∂μ ≤ (∑' m, nrm P μ (G m)) ^ P := by
    have e : ∀ x, (∑' m, G m x) ^ P = ⨆ M : ℕ, (∑ m ∈ Finset.range M, G m x) ^ P := by
      intro x
      rw [ENNReal.tsum_eq_iSup_nat]
      exact (ENNReal.orderIsoRpow P hP0).map_iSup _
    simp only [e]
    rw [lintegral_iSup' (fun M => (Finset.aemeasurable_fun_sum _ fun m _ => hG m).pow_const _)
      (.of_forall fun x M M' hM => ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (Finset.range_mono hM)) hP0.le)]
    refine iSup_le fun M => ?_
    rw [← nrm_rpow hP0]
    exact ENNReal.rpow_le_rpow ((nrm_sum_le hP _ fun m _ => hG m).trans
      (ENNReal.sum_le_tsum _)) hP0.le
  calc _ ≤ ((∑' m, nrm P μ (G m)) ^ P) ^ (1 / P) := ENNReal.rpow_le_rpow h1 (by positivity)
    _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne', ENNReal.rpow_one]

end Prob

/-- **Lépingle's inequality** for complex martingales. -/
theorem lepingle_aux {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞) (hr : 2 < r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℂ), Martingale X ℱ μ →
      (∀ j, MemLp (X j) p μ) → ∀ n : ℕ,
      nrm p.toReal μ (fun ω => rVar r fun j : Fin (n + 1) => X j ω) ≤
        C * nrm p.toReal μ fun ω => ‖X n ω‖ₑ := by
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨b, -, hb⟩ := exists_sqBound hp1 hp
  -- `q_m = (2^{-m})^{(r-2)/2}` is a geometric series
  let q : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal ((1 / 2) ^ m) ^ ((r - 2) / 2)
  have hqs : ∑' m, q m ≠ ∞ := by
    let ρ : ℝ := (1 / 2 : ℝ) ^ ((r - 2) / 2)
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    have e : ∀ m, q m = ENNReal.ofReal (ρ ^ m) := by
      intro m
      simp only [q, ρ]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        mul_comm (m : ℝ)]
    simp only [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => pow_nonneg hρ0 m)
      (summable_geometric_of_lt_one hρ0 hρ1)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal (p.toReal / (p.toReal - 1)) := ⟨_, rfl⟩
  have hct : c ≠ ∞ := hc ▸ ENNReal.ofReal_ne_top
  refine ⟨2 * c + 8 * ((∑' m, q m) * ENNReal.ofReal b), by finiteness,
    fun Ω mΩ μ _ ℱ X hX hL n => ?_⟩
  have hXs := hX.stronglyAdapted
  obtain ⟨N, hN⟩ : ∃ N, N = nrm p.toReal μ fun ω => ‖X n ω‖ₑ := ⟨_, rfl⟩
  have hmm : Measurable fun ω => ENNReal.ofReal (2 * mx (fun s => X s ω) n) :=
    (((measurable_mx (ℱ := ℱ) hXs n).mono (ℱ.le n) le_rfl).const_mul 2).ennreal_ofReal
  have hSm : ∀ m, Measurable fun ω => SS n m fun s => X s ω := by
    intro m
    refine Measurable.pow_const (Finset.measurable_fun_sum _ fun i _ => ?_) _
    have h : ∀ t, Measurable fun ω => anc (ee m) (fun s => X s ω) t := fun t =>
      (measurable_anc_cnt (ℱ := ℱ) hXs (ee m) t).1.mono (ℱ.le t) le_rfl
    exact ((h (i + 1)).sub (h i)).eNorm.pow_const _
  -- maximum: Doob
  have h1 : nrm p.toReal μ (fun ω => ENNReal.ofReal (2 * mx (fun s => X s ω) n)) ≤ 2 * (c * N) := by
    have hd := doob hX hp1 hp hL n
    rw [← hc, ← hN] at hd
    have hms : Measurable fun ω => ⨆ j : Fin (n + 1), ‖X j ω‖ₑ := .iSup fun j =>
      ((hXs j).mono (ℱ.le j)).measurable.eNorm
    have hpt : ∀ ω, ENNReal.ofReal (2 * mx (fun s => X s ω) n) ≤
        2 * ⨆ j : Fin (n + 1), ‖X j ω‖ₑ := by
      intro ω
      obtain ⟨s, hs, h⟩ := exists_mx (a := fun s => X s ω) n
      rw [h, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ofReal_norm]
      exact mul_le_mul' le_rfl
        (le_iSup (fun j : Fin (n + 1) => ‖X j ω‖ₑ) ⟨s, Nat.lt_succ_of_le hs⟩)
    refine (nrm_mono hP0.le (.of_forall hpt)).trans ?_
    rw [nrm_const_mul hP0 _ hms.aemeasurable]
    exact mul_le_mul' le_rfl hd
  -- the series of square functions
  have hTm : ∀ m, Measurable fun ω => q m * SS n m fun s => X s ω := fun m => (hSm m).const_mul _
  have hTs : Measurable fun ω => ∑' m, q m * SS n m fun s => X s ω := by
    simp only [ENNReal.tsum_eq_iSup_nat]
    exact .iSup fun M => Finset.measurable_fun_sum _ fun m _ => hTm m
  have h2 : nrm p.toReal μ (fun ω => 8 * ∑' m, q m * SS n m fun s => X s ω) ≤
      8 * ((∑' m, q m) * ENNReal.ofReal b * N) := by
    rw [nrm_const_mul hP0 _ hTs.aemeasurable]
    refine mul_le_mul' le_rfl ((nrm_tsum_le hP1 fun m => (hTm m).aemeasurable).trans ?_)
    rw [mul_assoc, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [nrm_const_mul hP0 _ (hSm m).aemeasurable, hN]
    exact mul_le_mul' le_rfl (nrm_SS_le hp1 hp hb hX hL n m)
  rw [← hN]
  calc _ ≤ _ := nrm_mono hP0.le (.of_forall fun ω => path_bound hr n fun s => X s ω)
    _ ≤ _ := nrm_add_le hP1 hmm.aemeasurable (hTs.const_mul 8).aemeasurable
    _ ≤ 2 * (c * N) + 8 * ((∑' m, q m) * ENNReal.ofReal b * N) := add_le_add h1 h2
    _ = _ := by ring

/-- **Lépingle's inequality** (`LepingleTheorem`), proved. -/
theorem lepingleTheorem : LepingleTheorem := by
  intro p r hp1 hp hr
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨C, hC, h⟩ := lepingle_aux hp1 hp hr
  refine ⟨C.toReal, fun Ω mΩ μ _ ℱ X hX hL n => ?_⟩
  have hint : ∀ j, Integrable (X j) μ := fun j => (hL j).integrable hp1.le
  let ℓ : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  have hm : Martingale (fun j ω => ℓ (X j ω)) ℱ μ :=
    ⟨fun j => ℓ.continuous.comp_stronglyMeasurable (hX.stronglyAdapted j), fun {i j} hij =>
      (ℓ.comp_condExp_comm (hint j)).symm.trans ((hX.condExp_ae_eq hij).fun_comp ℓ)⟩
  have hn : ∀ x : ℝ, ‖ℓ x‖ = ‖x‖ := fun x => Complex.norm_real x
  have hmL : ∀ j, MemLp (fun ω => ℓ (X j ω)) p μ := fun j => (hL j).of_le
    (ℓ.continuous.comp_aestronglyMeasurable (hL j).aestronglyMeasurable)
    (.of_forall fun ω => (hn _).le)
  have h1 := h Ω μ ℱ _ hm hmL n
  have e1 : ∀ ω, (rVar r fun j : Fin (n + 1) => ℓ (X j ω)) =
      rVar r fun j : Fin (n + 1) => X j ω := by
    intro ω
    have h2 : ∀ x y : ℝ, ‖ℓ x - ℓ y‖ₑ = ‖x - y‖ₑ := fun x y => by
      rw [← map_sub, ← ofReal_norm, hn, ofReal_norm]
    simp only [rVar, h2]
  have e2 : ∀ x : ℝ, ‖ℓ x‖ₑ = ‖x‖ₑ := fun x => by rw [← ofReal_norm, hn, ofReal_norm]
  simp only [e1, e2] at h1
  have hmv : Measurable fun ω => rVar r fun j : Fin (n + 1) => X j ω :=
    measurable_rVar r fun j => ((hX.stronglyAdapted j).mono (ℱ.le j)).measurable
  rw [ENNReal.ofReal_toReal hC, eLpNorm_eq_nrm hp0 hp.ne hmv.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne (hL n).aestronglyMeasurable]
  simpa only [eNorm_eq_self] using h1

end TorusVariation

#print axioms TorusVariation.lepingleTheorem
