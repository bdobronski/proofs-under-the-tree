import VariationCompactGroups.CompactVariation.Universal
import VariationCompactGroups.CompactVariation.Chain

/-!
# Positive part: the sets `F_k` in the universal group

Paper: `variation-compact-groups.tex`, Part II, §E4:
`F_0 = ∅`, `F_k = {γ ∈ Γ_k : q_k x(γ) ∈ A^{(k)}}`. Here `Γ_k` is the image of `emb k` in `U` and
`q_k = k!`, so `F (k + 1)` is the image of `{(y, w) : y ∈ (Dr k).A}` under `emb (k + 1)`.

* `F_zero`, `F_mono`, `F_cover`: the sets are finite, increase from `∅` and exhaust `U`;
* `mem_F_iff`: description of `F (k + 1)` in the coordinates of a larger model `Md d`, `k < d`.
-/

open TorusBasis
open scoped Nat

noncomputable section

namespace CompactVariation

/-- The sets `F_k ⊂ U`. -/
def F : ℕ → Finset U
  | 0 => ∅
  | k + 1 => by
    classical
    exact ((finite_A_Dr k).toFinset ×ˢ (Finset.univ : Finset (Fin (k + 1) → ZMod ((k + 1)!)))).image
      (emb (k + 1))

theorem F_zero : F 0 = ∅ := rfl

theorem mem_F_succ {k : ℕ} {u : U} :
    u ∈ F (k + 1) ↔ ∃ z : Md (k + 1), z.1 ∈ (Dr k).A ∧ emb (k + 1) z = u := by
  classical
  unfold F
  rw [Finset.mem_image]
  refine exists_congr fun z => and_congr_left fun _ => ?_
  rw [Finset.mem_product, Set.Finite.mem_toFinset]
  exact and_iff_left (Finset.mem_univ _)

/-! ## Change of model -/

theorem factorial_eq_mul {d k : ℕ} (hk : k < d) : d ! = (k + 1)! * (d ! / (k + 1)!) :=
  (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hk)).symm

theorem factorial_div_pos {d k : ℕ} (hk : k < d) : 0 < d ! / (k + 1)! :=
  Nat.div_pos (Nat.factorial_le hk) (Nat.factorial_pos _)

theorem emb_eq_zero_snd {d : ℕ} (w : ZMod (d !)) (h : qZ (d !) w = 0) : w = 0 := by
  have h1 : repQ (qZ (d !) w) = repQ (qZ (d !) 0) := by rw [h, map_zero]
  rw [repQ_qZ, repQ_qZ, div_left_inj₀ (factorial_pos_rat d).ne'] at h1
  exact ZMod.val_injective _ (by exact_mod_cast h1)

/-- The same element of `U` in the models `k + 1 ≤ d`: the coordinates are multiplied by
`d! / (k+1)!`, and the further ones are zero. -/
theorem emb_eq_emb_iff {d k : ℕ} (hk : k < d) (y : Md d) (z : Md (k + 1)) :
    emb d y = emb (k + 1) z ↔
      (∀ i : Fin d, k + 1 ≤ (i : ℕ) → y.1 i = 0 ∧ y.2 i = 0) ∧
      ∀ i : Fin (k + 1),
        y.1 ⟨i, i.isLt.trans_le hk⟩ = ((d ! / (k + 1)! : ℕ) : ℤ) * z.1 i ∧
        (y.2 ⟨i, i.isLt.trans_le hk⟩).val = (d ! / (k + 1)!) * (z.2 i).val := by
  have hd := factorial_pos_rat d
  have hq := factorial_pos_rat (k + 1)
  have hc : ((d ! : ℕ) : ℚ) = ((k + 1)! : ℕ) * ((d ! / (k + 1)! : ℕ) : ℚ) := by
    exact_mod_cast factorial_eq_mul hk
  have hc0 : (0 : ℚ) < ((d ! / (k + 1)! : ℕ) : ℚ) := by exact_mod_cast factorial_div_pos hk
  -- the quotient as a variable, so that `norm_cast` does not break up the division in `ℕ`
  generalize d ! / (k + 1)! = c at hc hc0 ⊢
  -- `a / d! = b / (k+1)! ↔ a = c b`
  have key : ∀ a b : ℚ, a / (d ! : ℕ) = b / ((k + 1)! : ℕ) ↔
      a = (c : ℚ) * b := fun a b => by
    rw [div_eq_div_iff hd.ne' hq.ne', hc]
    constructor
    · intro h
      refine mul_right_cancel₀ hq.ne' ?_
      rw [h]
      ring
    · rintro rfl
      ring
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · constructor
      · have h1 : (emb d y).1 i = (emb (k + 1) z).1 i := by rw [h]
        rw [emb_fst_fin, emb_fst, dite_eq_right (not_lt.2 hi), div_eq_zero_iff] at h1
        exact_mod_cast h1.resolve_right hd.ne'
      · have h1 : (emb d y).2 i = (emb (k + 1) z).2 i := by rw [h]
        rw [emb_snd_fin, emb_snd, dite_eq_right (not_lt.2 hi)] at h1
        exact emb_eq_zero_snd _ h1
    · constructor
      · have h1 : (emb d y).1 i = (emb (k + 1) z).1 i := by rw [h]
        rw [emb_fst_fin, emb_fst, dite_eq_left (i.isLt.trans_le hk), key] at h1
        exact_mod_cast h1
      · have h1 : (emb d y).2 i = (emb (k + 1) z).2 i := by rw [h]
        rw [emb_snd_fin, emb_snd, dite_eq_left (i.isLt.trans_le hk)] at h1
        have h2 := congrArg repQ h1
        rw [repQ_qZ, repQ_qZ, key] at h2
        exact_mod_cast h2
  · rintro ⟨h0, h1⟩
    refine Prod.ext (Finsupp.ext fun i => ?_) (Finsupp.ext fun i => ?_)
    · rw [emb_fst, emb_fst]
      by_cases hi : i < k + 1
      · rw [dite_eq_left (hi.trans_le hk), dite_eq_left hi, key]
        exact_mod_cast (h1 ⟨i, hi⟩).1
      · rw [dite_eq_right hi]
        split_ifs with hid
        · rw [(h0 ⟨i, hid⟩ (not_lt.1 hi)).1, Int.cast_zero, zero_div]
        · rfl
    · rw [emb_snd, emb_snd]
      by_cases hi : i < k + 1
      · rw [dite_eq_left (hi.trans_le hk), dite_eq_left hi]
        refine repQ_injective ?_
        rw [repQ_qZ, repQ_qZ, key]
        exact_mod_cast (h1 ⟨i, hi⟩).2
      · rw [dite_eq_right hi]
        split_ifs with hid
        · rw [(h0 ⟨i, hid⟩ (not_lt.1 hi)).2, map_zero]
        · rfl

/-- The image of `emb` grows with the model. -/
theorem exists_lift {d k : ℕ} (hk : k < d) (z : Md (k + 1)) :
    ∃ y : Md d, emb d y = emb (k + 1) z := by
  refine ⟨(fun i => if h : (i : ℕ) < k + 1 then ((d ! / (k + 1)! : ℕ) : ℤ) * z.1 ⟨i, h⟩ else 0,
    fun i => if h : (i : ℕ) < k + 1 then
      (((d ! / (k + 1)!) * (z.2 ⟨i, h⟩).val : ℕ) : ZMod (d !)) else 0),
    (emb_eq_emb_iff hk _ z).2 ⟨fun i hi => ?_, fun i => ?_⟩⟩
  · exact ⟨dite_eq_right (not_lt.2 hi), dite_eq_right (not_lt.2 hi)⟩
  · refine ⟨dite_eq_left i.isLt, ?_⟩
    have h1 : (d ! / (k + 1)!) * (z.2 i).val < d ! := by
      conv_rhs => rw [factorial_eq_mul hk, mul_comm]
      exact Nat.mul_lt_mul_of_pos_left (z.2 i).val_lt (factorial_div_pos hk)
    refine (congrArg ZMod.val (dite_eq_left i.isLt)).trans ?_
    exact ZMod.val_cast_of_lt h1

/-- Description of `F (k + 1)` in the coordinates of the model `Md d`, `k < d`: the further
coordinates are zero, all are divisible by `d! / (k+1)!`, and the quotient of the free part lies in
the set `A` of the tree `k`. -/
theorem mem_F_iff {d k : ℕ} (hk : k < d) (y : Md d) : emb d y ∈ F (k + 1) ↔
    (∀ i : Fin d, k + 1 ≤ (i : ℕ) → y.1 i = 0 ∧ y.2 i = 0) ∧
    (∀ i, ((d ! / (k + 1)! : ℕ) : ℤ) ∣ y.1 i ∧ (d ! / (k + 1)!) ∣ (y.2 i).val) ∧
    (fun i : Fin (k + 1) => y.1 ⟨i, i.isLt.trans_le hk⟩ / ((d ! / (k + 1)! : ℕ) : ℤ)) ∈
      (Dr k).A := by
  have hc := factorial_div_pos hk
  have hcz : ((d ! / (k + 1)! : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [mem_F_succ]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨h0, h1⟩ := (emb_eq_emb_iff hk y z).1 h.symm
    refine ⟨h0, fun i => ?_, ?_⟩
    · by_cases hi : (i : ℕ) < k + 1
      · exact ⟨⟨_, (h1 ⟨i, hi⟩).1⟩, ⟨_, (h1 ⟨i, hi⟩).2⟩⟩
      · obtain ⟨h2, h3⟩ := h0 i (not_lt.1 hi)
        rw [h2, h3, ZMod.val_zero]
        exact ⟨dvd_zero _, dvd_zero _⟩
    · have e : (fun i : Fin (k + 1) =>
          y.1 ⟨i, i.isLt.trans_le hk⟩ / ((d ! / (k + 1)! : ℕ) : ℤ)) = z.1 := funext fun i => by
        rw [(h1 i).1, Int.mul_ediv_cancel_left _ hcz]
      rw [e]
      exact hz
  · rintro ⟨h0, hdiv, hA⟩
    refine ⟨(fun i => y.1 ⟨i, i.isLt.trans_le hk⟩ / ((d ! / (k + 1)! : ℕ) : ℤ),
      fun i => (((y.2 ⟨i, i.isLt.trans_le hk⟩).val / (d ! / (k + 1)!) : ℕ) : ZMod ((k + 1)!))),
      hA, ((emb_eq_emb_iff hk y _).2 ⟨h0, fun i => ⟨?_, ?_⟩⟩).symm⟩
    · exact (Int.mul_ediv_cancel' (hdiv _).1).symm
    · have h1 : (y.2 ⟨i, i.isLt.trans_le hk⟩).val / (d ! / (k + 1)!) < (k + 1)! := by
        refine Nat.div_lt_of_lt_mul ?_
        have h2 := (y.2 ⟨i, i.isLt.trans_le hk⟩).val_lt
        have h3 := factorial_eq_mul hk
        rw [mul_comm] at h3
        exact h2.trans_eq h3
      refine Eq.trans ?_ (congrArg (fun t => (d ! / (k + 1)!) * t) (ZMod.val_cast_of_lt h1)).symm
      exact (Nat.mul_div_cancel' (hdiv _).2).symm

/-! ## Monotonicity and exhaustion -/

theorem abs_le_absMaxZ {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |x i| ≤ (absMax x : ℤ) := by
  have h : (x i).natAbs ≤ absMax x := Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

theorem F_mono : Monotone F := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases n with
  | zero => exact Finset.empty_subset _
  | succ k =>
    intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_F_succ.1 hu
    have hk : k < k + 2 := by omega
    obtain ⟨y, hy⟩ := exists_lift hk z
    obtain ⟨h0, h1⟩ := (emb_eq_emb_iff hk y z).1 hy
    have hc : (k + 2)! / (k + 1)! = k + 2 := by
      rw [Nat.factorial_succ (k + 1)]
      exact Nat.mul_div_cancel _ (Nat.factorial_pos _)
    refine mem_F_succ.2 ⟨y, mem_A_of_abs_le fun i => ?_, hy⟩
    by_cases hi : (i : ℕ) < k + 1
    · have h2 := (h1 ⟨i, hi⟩).1
      rw [hc] at h2
      have h3 : |z.1 ⟨i, hi⟩| ≤ (absMax z.1 : ℤ) := abs_le_absMaxZ z.1 ⟨i, hi⟩
      have h4 : (((k + 2) * absMax z.1 : ℕ) : ℤ) ≤ NNq (k + 1) := by
        exact_mod_cast mul_absMax_le_NNq hz
      have h5 : |y.1 i| = ((k + 2 : ℕ) : ℤ) * |z.1 ⟨i, hi⟩| := by
        rw [← Nat.abs_cast (k + 2), ← abs_mul]
        exact congrArg abs h2
      rw [h5]
      refine le_trans ?_ h4
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg _)
    · rw [(h0 i (not_lt.1 hi)).1, abs_zero]
      exact Int.natCast_nonneg _

theorem F_cover (u : U) : ∃ k, u ∈ F k := by
  obtain ⟨d₀, h₀⟩ := exists_emb_one u
  let B : ℕ := u.1.support.sup fun i => ⌈|u.1 i|⌉₊
  have hB : ∀ i, |u.1 i| ≤ (B : ℚ) := fun i => by
    by_cases h : u.1 i = 0
    · rw [h, abs_zero]
      exact Nat.cast_nonneg _
    · have h1 : ⌈|u.1 i|⌉₊ ≤ B :=
        Finset.le_sup (f := fun i => ⌈|u.1 i|⌉₊) (Finsupp.mem_support_iff.2 h)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  obtain ⟨y, hy⟩ := h₀ (d₀ + B + 1) (by omega)
  refine ⟨d₀ + B + 1, mem_F_succ.2 ⟨y, mem_A_of_abs_le fun i => ?_, hy⟩⟩
  have hd := factorial_pos_rat (d₀ + B + 1)
  have h1 := hB i
  rw [← hy, emb_fst_fin, abs_div, abs_of_pos hd, div_le_iff₀ hd] at h1
  have h2 : |y.1 i| ≤ ((B * (d₀ + B + 1)! : ℕ) : ℤ) := by exact_mod_cast h1
  have h3 : B * (d₀ + B + 1)! ≤ NNq (d₀ + B) := by
    refine le_trans ?_ (one_le_NNq' (d₀ + B)).2
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  exact h2.trans (by exact_mod_cast h3)

end CompactVariation

#print axioms CompactVariation.F_zero
#print axioms CompactVariation.F_mono
#print axioms CompactVariation.F_cover
#print axioms CompactVariation.mem_F_iff
