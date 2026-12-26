import Batteries.Tactic.OpenPrivate
import VariationCompactGroups.TorusMaximal.Definitions

/-!
# Proposition 4.1 (`prop:main`) of `maximal-inequality` for an arbitrary finite family of cylinders

Also used by `variation-bounds`. In the paper the sets `H_m` come from different trees and different
dimensions `≤ n`, and each of them is a cylinder in `ℤ^n`. The proof uses only the form (4.1):
`H_m - ĉ_m = {0} ∪ {y ≠ 0 : y_{i(y)} ∈ J^m_{i(y)}}`, where each `J^m_i` has one of three forms
(`IsWall`). The theorem `cylinders` is therefore stated for an arbitrary finite family of such sets.
The proof repeats the proof of `TorusBasis.proposition_5_1` (there: a single tree).
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusMaximal

open TorusBasis

open private RieszBound.nonneg norm_charN_apply mult_eq_sum_lexProj ind_apply
  isTrigPoly_zero sqrt_sum_norm_sum_le norm_sq_eq_sum
  from VariationCompactGroups.TorusBasis.CharacterBasis

/-- The three forms of the sets `J^m_i`: `[α, -1]` (possibly empty), `[-ρ, ρ] ∖ {0}`, `ℤ ∖ {0}`. -/
def IsWall (J : Set ℤ) : Prop :=
  (∃ α : ℤ, J = Set.Icc α (-1)) ∨ (∃ ρ : ℤ, J = {a | |a| ≤ ρ ∧ a ≠ 0}) ∨ J = {a | a ≠ 0}

/-- The set `{0} ∪ {y ≠ 0 : y_{i(y)} ∈ J_{i(y)}}`, `i(y)` = the index of the first non-zero
coordinate. -/
def Hcen {n : ℕ} (J : Fin n → Set ℤ) : Set (Fin n → ℤ) :=
  {0} ∪ {y | ∃ i, y ∈ firstAt i ∧ y i ∈ J i}

/-- `d_i F = Q_i d_i h` for `F = T_{Hcen J} h`. -/
theorem d_mult_Hcen {n : ℕ} (J : Fin n → Set ℤ) (i : Fin n) {h : C(Fin n → UnitAddCircle, ℂ)}
    (hh : IsTrigPoly h) :
    mult (ind (firstAt i)) (mult (ind (Hcen J)) h) =
      mult (ind {y | y i ∈ J i}) (mult (ind (firstAt i)) h) := by
  classical
  rw [mult_mult hh, mult_mult hh]
  congr 1
  funext y
  simp only [ind_apply]
  by_cases hy : y ∈ firstAt i
  · have hy0 : y ≠ 0 := fun h0 => hy.2 (by rw [h0]; rfl)
    have hiff : y ∈ Hcen J ↔ y ∈ {y : Fin n → ℤ | y i ∈ J i} := by
      constructor
      · rintro (h0 | ⟨j, hj, hJ⟩)
        · exact absurd h0 hy0
        · rwa [(existsUnique_firstAt hy0).unique hj hy] at hJ
      · exact fun hJ => .inr ⟨i, hy, hJ⟩
    simp only [hy, ite_true, one_mul, mul_one, hiff]
  · simp only [hy, ite_false, zero_mul, mul_zero]

/-- `d_∞ F = d_∞ h`, since `0 ∈ Hcen J`. -/
theorem dInf_mult_Hcen {n : ℕ} (J : Fin n → Set ℤ) {h : C(Fin n → UnitAddCircle, ℂ)}
    (hh : IsTrigPoly h) : mult (ind {0}) (mult (ind (Hcen J)) h) = mult (ind {0}) h := by
  classical
  rw [mult_mult hh]
  congr 1
  funext y
  simp only [ind_apply]
  by_cases hy : y ∈ ({0} : Set (Fin n → ℤ))
  · have : y ∈ Hcen J := .inl hy
    simp only [hy, this, ite_true, one_mul]
  · simp only [hy, ite_false, zero_mul]

/-- **Step 3, decomposition of the walls**: `Q_i d_i h = ∑_{s=1}^4 τ^s P_{w^s} d_i h`. -/
theorem IsWall.decomposition {J : Set ℤ} (hJ : IsWall J) {n : ℕ} (K : ℕ) (i : Fin n) :
    ∃ (τ : Fin 4 → ℤ) (w : Fin 4 → Fin n → ℤ),
      (∀ s, τ s = -1 ∨ τ s = 0 ∨ τ s = 1) ∧
      ∀ h : C(Fin n → UnitAddCircle, ℂ), IsTrigPoly h →
        (∀ y, fhat h y ≠ 0 → ∀ l, |y l| < (K : ℤ)) →
        mult (ind {y | y i ∈ J}) (mult (ind (firstAt i)) h) =
          ∑ s, (τ s : ℂ) • lexProj (w s) (mult (ind (firstAt i)) h) := by
  classical
  suffices hsuff : ∃ (τ : Fin 4 → ℤ) (w : Fin 4 → Fin n → ℤ),
      (∀ s, τ s = -1 ∨ τ s = 0 ∨ τ s = 1) ∧ ∀ y ∈ firstAt i, (∀ l, |y l| < (K : ℤ)) →
        (if y i ∈ J then (1 : ℝ) else 0) =
          ∑ s, (τ s : ℝ) * (if toLex y ≥ toLex (w s) then 1 else 0) by
    obtain ⟨τ, w, hτ, hw⟩ := hsuff
    refine ⟨τ, w, hτ, fun h hh hK => mult_eq_sum_lexProj (hh.mult _) τ w fun y hy => ?_⟩
    rw [fhat_mult hh, ind_apply] at hy
    have hyi : y ∈ firstAt i := by
      by_contra h'
      rw [ite_eq_right h', Complex.ofReal_zero, zero_mul] at hy
      exact hy rfl
    rw [ind_apply]
    exact hw y hyi (hK y fun h' => hy (by rw [h', mul_zero]))
  have hz : ∀ s : Fin 4, (![0, 0, 0, 0] : Fin 4 → ℤ) s = -1 ∨ (![0, 0, 0, 0] : Fin 4 → ℤ) s = 0 ∨
      (![0, 0, 0, 0] : Fin 4 → ℤ) s = 1 := by decide
  rcases hJ with ⟨α, rfl⟩ | ⟨ρ, rfl⟩ | rfl
  · by_cases hα0 : α ≤ 0
    · refine ⟨![1, -1, 0, 0], ![wallVec K i α, wallVec K i 0, 0, 0], by decide,
        fun y hy hK => ?_⟩
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val, ← wall_iff hK hy.1, Set.mem_Icc]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · refine ⟨![0, 0, 0, 0], fun _ => 0, hz, fun y hy hK => ?_⟩
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val, Set.mem_Icc]
      rw [ite_eq_right (by omega)]
      norm_num
  · by_cases hρ0 : 0 ≤ ρ
    · refine ⟨![1, -1, 1, -1],
        ![wallVec K i (-ρ), wallVec K i 0, wallVec K i 1, wallVec K i (ρ + 1)], by decide,
        fun y hy hK => ?_⟩
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val, ← wall_iff hK hy.1, Set.mem_ofPred_eq, abs_le]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · refine ⟨![0, 0, 0, 0], fun _ => 0, hz, fun y hy hK => ?_⟩
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val, Set.mem_ofPred_eq, abs_le]
      rw [ite_eq_right (by omega)]
      norm_num
  · refine ⟨![1, 0, 0, 0], fun _ => wStar n K, by decide, fun y hy hK => ?_⟩
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val, ge_wStar hK, ite_true, Set.mem_ofPred_eq]
    rw [ite_eq_left hy.2]
    norm_num

/-- Steps 2 and 3 together, for one member of the family and one index of the martingale
difference. -/
private lemma exists_step' {n : ℕ} {κ : Type} {h : κ → C(Fin n → UnitAddCircle, ℂ)}
    (hh : ∀ a, IsTrigPoly (h a)) (J : κ → Fin n → Set ℤ) (hJ : ∀ a i, IsWall (J a i)) {K : ℕ}
    (hK1 : 1 ≤ K) (hK : ∀ a y, fhat (h a) y ≠ 0 → ∀ l, |y l| < (K : ℤ)) (q : ℕ × κ) :
    ∃ (u : C(Fin n → UnitAddCircle, ℂ)) (τ : Fin 4 → ℤ) (w : Fin 4 → Fin n → ℤ),
      IsTrigPoly u ∧ (∀ s, τ s = -1 ∨ τ s = 0 ∨ τ s = 1) ∧ (q.1 ≤ n →
        (∀ θ, mdiff (tailProc h) q.1 θ q.2 = u θ) ∧
        ∀ θ, mdiff (tailProc fun a => mult (ind (Hcen (J a))) (h a)) q.1 θ q.2 =
          ∑ s, (τ s : ℂ) * lexProj (w s) u θ) := by
  obtain ⟨j, a⟩ := q
  have hF : ∀ a, IsTrigPoly (mult (ind (Hcen (J a))) (h a)) := fun a => (hh a).mult _
  by_cases hj : j ≤ n
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨mult (ind {0}) (h a), ![1, 0, 0, 0], fun _ => wStar n K, (hh a).mult _, by decide,
        fun _ => ⟨fun θ => mdiff_tailProc_zero θ a, fun θ => ?_⟩⟩
      rw [mdiff_tailProc_zero, dInf_mult_Hcen (J a) (hh a), Fin.sum_univ_four,
        ← dInf_eq_lexProj hK1 (hh a)]
      simp
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, j = n - i := ⟨⟨n - j, by omega⟩, by simp only; omega⟩
      obtain ⟨τ, w, hτ, hw⟩ := (hJ a i).decomposition K i
      refine ⟨mult (ind (firstAt i)) (h a), τ, w, (hh a).mult _, hτ,
        fun _ => ⟨fun θ => ?_, fun θ => ?_⟩⟩
      · simp only [hi]
        exact mdiff_tailProc hh i θ a
      · simp only [hi]
        rw [mdiff_tailProc hF i θ a, d_mult_Hcen (J a) i (hh a), hw (h a) (hh a) (hK a)]
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  · exact ⟨0, 0, 0, isTrigPoly_zero, fun _ => .inr (.inl rfl), fun h' => absurd h' hj⟩

/-- **Proposition 4.1** (`prop:main`) for an arbitrary finite family of cylinders. Let the set
`H_a ⊂ ℤ^n`, after translation by `c_a`, have the form `Hcen (J_a)` with walls `J_{a,i}` as in
(4.1). Then for polynomials `g_a` on `𝕋^n`
`‖(∑_a |T_{H_a} g_a|²)^{1/2}‖_p ≤ 4 ρ b² ‖(∑_a |g_a|²)^{1/2}‖_p`,
with a constant independent of `n`, of the family and of its cardinality. -/
theorem cylinders {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p < ∞) {ρ c A : ℝ}
    (hR : RieszBound p ρ) (hB : BurkholderBound.{0} p c) (hK : KhintchineBound.{0} p A) {n : ℕ}
    {κ : Type} [Fintype κ] (H : κ → Set (Fin n → ℤ)) (ce : κ → Fin n → ℤ) (J : κ → Fin n → Set ℤ)
    (hJ : ∀ a i, IsWall (J a i)) (hH : ∀ a y, y + ce a ∈ H a ↔ y ∈ Hcen (J a))
    (g : κ → C(Fin n → UnitAddCircle, ℂ)) (hg : ∀ a, IsTrigPoly (g a)) :
    eLpNorm (fun θ => √(∑ a, ‖mult (ind (H a)) (g a) θ‖ ^ 2)) p (haarN n) ≤
      ENNReal.ofReal (vMain p ρ c A) *
        eLpNorm (fun θ => √(∑ a, ‖g a θ‖ ^ 2)) p (haarN n) := by
  classical
  have hp' : p ≠ ∞ := hp.ne
  have hρ : 0 ≤ ρ := RieszBound.nonneg hp' hR
  -- step 1
  let h : κ → C(Fin n → UnitAddCircle, ℂ) := fun a => charN (-ce a) * g a
  let F : κ → C(Fin n → UnitAddCircle, ℂ) := fun a => mult (ind (Hcen (J a))) (h a)
  have hh : ∀ a, IsTrigPoly (h a) := fun a => (hg a).charN_mul (ce a)
  have hF : ∀ a, IsTrigPoly (F a) := fun a => (hh a).mult _
  have hLHS : (fun θ => √(∑ a, ‖mult (ind (H a)) (g a) θ‖ ^ 2)) =
      fun θ => √(∑ a : κ, ‖F a θ‖ ^ 2) := by
    funext θ
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    have e : (fun y => ind (H a) (y + ce a)) = ind (Hcen (J a)) := by
      funext y
      rw [ind_apply, ind_apply]
      simp only [hH a y]
    rw [mult_eq_charN_mul (ce a) (ind (H a)) (hg a), mul_apply, norm_mul, norm_charN_apply,
      one_mul, e]
  have hRHS : (fun θ => √(∑ a, ‖g a θ‖ ^ 2)) = fun θ => √(∑ a : κ, ‖h a θ‖ ^ 2) := by
    funext θ
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by
      rw [show h a θ = charN (-ce a) θ * g a θ from rfl, norm_mul, norm_charN_apply, one_mul])
  rw [hLHS, hRHS]
  obtain ⟨b, hb⟩ : ∃ b, b = bBG p c A := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := hb ▸ (square_function hp1 hp' hB hK).1
  -- step 2
  have hsq : ∀ G : κ → C(Fin n → UnitAddCircle, ℂ), (∀ a, IsTrigPoly (G a)) →
      eLpNorm (fun θ => √(∑ a, ‖G a θ‖ ^ 2)) p (haarN n) ≤ ENNReal.ofReal b *
          eLpNorm (fun θ => √(∑ q ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset κ),
            ‖mdiff (tailProc G) q.1 θ q.2‖ ^ 2)) p (haarN n) ∧
        eLpNorm (fun θ => √(∑ q ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset κ),
            ‖mdiff (tailProc G) q.1 θ q.2‖ ^ 2)) p (haarN n) ≤
          ENNReal.ofReal b * eLpNorm (fun θ => √(∑ a, ‖G a θ‖ ^ 2)) p (haarN n) := by
    intro G hG
    have h1 := square_function_finite hp1 hp' hB hK κ (Fin n → UnitAddCircle) (haarN n) n
      (tailFiltration n) (tailProc G) (fun j _ => stronglyMeasurable_tailProc hG j)
      (fun i j hij _ => condExp_tailProc hG hij) (fun j _ => memLp_tailProc hG p j)
    have e1 : (fun θ => √(∑ j ∈ Finset.range (n + 1), ‖mdiff (tailProc G) j θ‖ ^ 2)) =
        fun θ => √(∑ q ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset κ),
          ‖mdiff (tailProc G) q.1 θ q.2‖ ^ 2) := by
      funext θ
      rw [Finset.sum_product]
      simp only [norm_sq_eq_sum]
    have e2 : eLpNorm (fun θ => ∑ j ∈ Finset.range (n + 1), mdiff (tailProc G) j θ) p (haarN n) =
        eLpNorm (fun θ => √(∑ a, ‖G a θ‖ ^ 2)) p (haarN n) := by
      have e3 : (fun θ => ∑ j ∈ Finset.range (n + 1), mdiff (tailProc G) j θ) =
          fun θ => (WithLp.toLp 2 fun a => G a θ : EuclideanSpace ℂ κ) :=
        funext fun θ => sum_mdiff_tailProc hG θ
      have hm : AEStronglyMeasurable
          (fun θ => (WithLp.toLp 2 fun a => G a θ : EuclideanSpace ℂ κ)) (haarN n) := by
        have h2 := (memLp_tailProc hG p n).aestronglyMeasurable
        rwa [show tailProc G n = fun θ => WithLp.toLp 2 fun a => G a θ from
          funext fun θ => tailProc_last hG θ] at h2
      rw [e3, ← eLpNorm_norm]
      · simp only [EuclideanSpace.norm_eq]
      · exact hm
    rw [e1, e2, ← hb] at h1
    refine ⟨?_, h1.2⟩
    have hb0 : ENNReal.ofReal b ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]
      exact zero_lt_one.trans_le hb1
    have h2 := mul_le_mul' (le_refl (ENNReal.ofReal b)) h1.1
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hb0 ENNReal.ofReal_ne_top, one_mul] at h2
  -- step 3
  obtain ⟨K, hK1, hKs⟩ := exists_spec_bound Finset.univ fun a _ => hh a
  choose u τ w hu hτ hstep using
    exists_step' hh J hJ hK1 fun a => hKs a (Finset.mem_univ a)
  obtain ⟨S, hS⟩ : ∃ S, S = Finset.range (n + 1) ×ˢ (Finset.univ : Finset κ) := ⟨_, rfl⟩
  have hSn : ∀ q ∈ S, q.1 ≤ n := fun q hq => by
    rw [hS, Finset.mem_product, Finset.mem_range] at hq
    omega
  have hmid : eLpNorm (fun θ => √(∑ q ∈ S, ‖mdiff (tailProc F) q.1 θ q.2‖ ^ 2)) p (haarN n) ≤
      ENNReal.ofReal (4 * ρ) *
        eLpNorm (fun θ => √(∑ q ∈ S, ‖mdiff (tailProc h) q.1 θ q.2‖ ^ 2)) p (haarN n) := by
    have e1 : (fun θ => √(∑ q ∈ S, ‖mdiff (tailProc h) q.1 θ q.2‖ ^ 2)) =
        fun θ => √(∑ q ∈ S, ‖u q θ‖ ^ 2) :=
      funext fun θ => congrArg _ (Finset.sum_congr rfl fun q hq => by
        rw [(hstep q (hSn q hq)).1 θ])
    have e2 : (fun θ => √(∑ q ∈ S, ‖mdiff (tailProc F) q.1 θ q.2‖ ^ 2)) =
        fun θ => √(∑ q ∈ S, ‖∑ s : Fin 4, (τ q s : ℂ) * lexProj (w q s) (u q) θ‖ ^ 2) :=
      funext fun θ => congrArg _ (Finset.sum_congr rfl fun q hq => by
        rw [(hstep q (hSn q hq)).2 θ])
    rw [e1, e2]
    have hcontF : Continuous fun θ =>
        √(∑ q ∈ S, ‖∑ s : Fin 4, (τ q s : ℂ) * lexProj (w q s) (u q) θ‖ ^ 2) :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun q _ =>
        (continuous_finsetSum _ fun s _ =>
          continuous_const.mul (lexProj (w q s) (u q)).continuous).norm.pow 2)
    have hpt : ∀ θ,
        ‖√(∑ q ∈ S, ‖∑ s : Fin 4, (τ q s : ℂ) * lexProj (w q s) (u q) θ‖ ^ 2)‖ ≤
        ∑ s : Fin 4, √(∑ q ∈ S, ‖lexProj (w q s) (u q) θ‖ ^ 2) := by
      intro θ
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (sqrt_sum_norm_sum_le S Finset.univ _).trans (Finset.sum_le_sum fun s _ => ?_)
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun q _ => ?_)
      have hτ1 : ‖(τ q s : ℂ)‖ ≤ 1 := by
        rcases hτ q s with h' | h' | h' <;> rw [h'] <;> norm_num
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hτ1) 2
    calc eLpNorm (fun θ =>
          √(∑ q ∈ S, ‖∑ s : Fin 4, (τ q s : ℂ) * lexProj (w q s) (u q) θ‖ ^ 2)) p (haarN n)
        ≤ eLpNorm (fun θ => ∑ s : Fin 4, √(∑ q ∈ S, ‖lexProj (w q s) (u q) θ‖ ^ 2)) p
            (haarN n) := eLpNorm_mono_real hcontF.aestronglyMeasurable hpt
      _ ≤ ∑ s : Fin 4, eLpNorm (fun θ => √(∑ q ∈ S, ‖lexProj (w q s) (u q) θ‖ ^ 2)) p
            (haarN n) := by
          have h3 := eLpNorm_sum_le (μ := haarN n) (p := p) (s := (Finset.univ : Finset (Fin 4)))
            (f := fun s θ => √(∑ q ∈ S, ‖lexProj (w q s) (u q) θ‖ ^ 2)) hp1.le
          refine le_trans (le_of_eq (congrArg (fun f => eLpNorm f p (haarN n)) ?_)) h3
          funext θ
          rw [Finset.sum_apply]
      _ ≤ ∑ _s : Fin 4, ENNReal.ofReal ρ *
            eLpNorm (fun θ => √(∑ q ∈ S, ‖u q θ‖ ^ 2)) p (haarN n) :=
          Finset.sum_le_sum fun s _ => eLpNorm_lexProj_family_le hp' hR S (fun q => w q s) hu
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (by norm_num)]
          norm_num
  rw [hS] at hmid
  calc eLpNorm (fun θ => √(∑ a : κ, ‖F a θ‖ ^ 2)) p (haarN n)
      ≤ _ := (hsq F hF).1
    _ ≤ _ := mul_le_mul' le_rfl (hmid.trans (mul_le_mul' le_rfl (hsq h hh).2))
    _ = _ := by
        have hb0 : 0 ≤ b := zero_le_one.trans hb1
        have e : vMain p ρ c A = b * (4 * ρ * b) := by rw [vMain, ← hb]; ring
        rw [e, ENNReal.ofReal_mul hb0, ENNReal.ofReal_mul (show 0 ≤ 4 * ρ by positivity),
          mul_assoc, mul_assoc]

/-- `cylinders` without the assumptions from the literature: M. Riesz, Burkholder and
Kahane–Khintchine are proved in `TorusBasis`. The constant depends only on `p`. -/
theorem exists_cylinders {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ v : ℝ, 0 ≤ v ∧
    ∀ {n : ℕ} {κ : Type} [Fintype κ] (H : κ → Set (Fin n → ℤ)) (ce : κ → Fin n → ℤ)
      (J : κ → Fin n → Set ℤ), (∀ a i, IsWall (J a i)) → (∀ a y, y + ce a ∈ H a ↔ y ∈ Hcen (J a)) →
      ∀ g : κ → C(Fin n → UnitAddCircle, ℂ), (∀ a, IsTrigPoly (g a)) →
      eLpNorm (fun θ => √(∑ a, ‖mult (ind (H a)) (g a) θ‖ ^ 2)) p (haarN n) ≤
        ENNReal.ofReal v * eLpNorm (fun θ => √(∑ a, ‖g a θ‖ ^ 2)) p (haarN n) := by
  have hfact : Fact (1 ≤ p) := ⟨hp1.le⟩
  obtain ⟨ρ, hR⟩ := rieszTheorem p hp1 hp
  obtain ⟨c, hB⟩ := burkholderTheorem p hp1 hp
  obtain ⟨A, hK⟩ := khintchineTheorem p hp1 hp
  have hρ : 0 ≤ ρ := RieszBound.nonneg hp.ne hR
  refine ⟨vMain p ρ c A, ?_, fun H ce J hJ hH g hg => cylinders hp1 hp hR hB hK H ce J hJ hH g hg⟩
  unfold vMain
  positivity

end TorusMaximal
