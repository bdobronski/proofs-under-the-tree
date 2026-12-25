import CharacterBasis.Basic

/-!
# Lexicographic order as the sign of an inner product

The arithmetic part of Lemma 2.3 of the paper.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-! ## The arithmetic core of Lemma 2.3 (`lem:lex`)

In the proof of Lemma 2.3 a polynomial with spectrum in `[-K,K]^n` is restricted to a line with
direction `v = (q^{n-1}, …, q, 1)`, `q = 2K+1`. This needs an arithmetic fact: for `|y| ≤ K`
the number `y·v` has the sign of the first nonzero coordinate of `y`, so `y ≥_lex 0 ⟺ y·v ≥ 0`. -/

section LexArithmetic

/-- The vector `v = (q^{n-1}, …, q, 1) ∈ ℤ^n`, where `q = 2K+1`, from the proof of Lemma 2.3.
In the paper `v_l = q^{n-l}` for `l = 1, …, n`; here the coordinates are numbered from `0`,
hence the exponent `n - 1 - l`. -/
def lexVec (K n : ℕ) : Fin n → ℤ := fun l => (2 * (K : ℤ) + 1) ^ (n - 1 - (l : ℕ))

private lemma sum_mul_lexVec_succ (K n : ℕ) (y : Fin (n + 1) → ℤ) :
    ∑ l, y l * lexVec K (n + 1) l =
      y 0 * (2 * (K : ℤ) + 1) ^ n + ∑ l : Fin n, y l.succ * lexVec K n l := by
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [lexVec, Fin.val_succ]
  congr 2
  omega

/-- Bound for the sum: `2 |y·v| ≤ q^n - 1` for `|y| ≤ K`. Applied to the coordinates after the
`i`-th one, it replaces the inequality `|∑_{l>i} y_l q^{n-l}| ≤ K (q^{n-i}-1)/(q-1) < q^{n-i}`
from the paper. -/
private lemma two_mul_abs_sum_mul_lexVec_le (K : ℕ) : ∀ (n : ℕ) (y : Fin n → ℤ),
    (∀ l, |y l| ≤ (K : ℤ)) → 2 * |∑ l, y l * lexVec K n l| ≤ (2 * (K : ℤ) + 1) ^ n - 1
  | 0, y, _ => by simp
  | n + 1, y, hy => by
    have ih := two_mul_abs_sum_mul_lexVec_le K n (fun l => y l.succ) fun l => hy l.succ
    have hq : (0 : ℤ) < (2 * (K : ℤ) + 1) ^ n := by positivity
    rw [sum_mul_lexVec_succ]
    have h1 := abs_add_le (y 0 * (2 * (K : ℤ) + 1) ^ n) (∑ l : Fin n, y l.succ * lexVec K n l)
    rw [abs_mul, abs_of_pos hq] at h1
    have h2 := mul_le_mul_of_nonneg_right (hy 0) hq.le
    rw [pow_succ]
    linarith

/-- **The arithmetic core of Lemma 2.3, (i).** Let `|y_l| ≤ K` for all `l` and let `y_i`
be the first nonzero coordinate of `y`. Then `y·v` has the sign of `y_i`, and since `y_i ≠ 0`,
also `y·v ≠ 0`. -/
theorem sign_sum_mul_lexVec (K : ℕ) : ∀ {n : ℕ} (y : Fin n → ℤ) (i : Fin n),
    (∀ l, |y l| ≤ (K : ℤ)) → (∀ j < i, y j = 0) → y i ≠ 0 →
    ∑ l, y l * lexVec K n l ≠ 0 ∧ Int.sign (∑ l, y l * lexVec K n l) = Int.sign (y i)
  | 0, _, i, _, _, _ => i.elim0
  | n + 1, y, i, hy, h0, hi => by
    rw [sum_mul_lexVec_succ]
    have hq : (0 : ℤ) < (2 * (K : ℤ) + 1) ^ n := by positivity
    induction i using Fin.cases with
    | zero =>
      have ht := two_mul_abs_sum_mul_lexVec_le K n (fun l => y l.succ) fun l => hy l.succ
      have hlt : |∑ l : Fin n, y l.succ * lexVec K n l| < (2 * (K : ℤ) + 1) ^ n := by
        linarith [abs_nonneg (∑ l : Fin n, y l.succ * lexVec K n l)]
      obtain ⟨hl, hu⟩ := abs_lt.mp hlt
      rcases lt_or_gt_of_ne hi with hneg | hpos
      · have h1 : y 0 * (2 * (K : ℤ) + 1) ^ n ≤ -1 * (2 * (K : ℤ) + 1) ^ n :=
          mul_le_mul_of_nonneg_right (by omega) hq.le
        have h2 : y 0 * (2 * (K : ℤ) + 1) ^ n + ∑ l : Fin n, y l.succ * lexVec K n l < 0 := by
          linarith
        exact ⟨h2.ne, by rw [Int.sign_eq_neg_one_of_neg h2, Int.sign_eq_neg_one_of_neg hneg]⟩
      · have h1 : 1 * (2 * (K : ℤ) + 1) ^ n ≤ y 0 * (2 * (K : ℤ) + 1) ^ n :=
          mul_le_mul_of_nonneg_right (by omega) hq.le
        have h2 : 0 < y 0 * (2 * (K : ℤ) + 1) ^ n + ∑ l : Fin n, y l.succ * lexVec K n l := by
          linarith
        exact ⟨h2.ne', by rw [Int.sign_eq_one_of_pos h2, Int.sign_eq_one_of_pos hpos]⟩
    | succ i =>
      rw [h0 0 (Fin.succ_pos i), zero_mul, zero_add]
      exact sign_sum_mul_lexVec K (fun l => y l.succ) i (fun l => hy l.succ)
        (fun j hj => h0 j.succ (Fin.succ_lt_succ_iff.mpr hj)) hi

/-- Sanity check: in Mathlib's lexicographic order on `ℤ^n` the FIRST coordinate is the most
significant one, as in the paper: `y >_lex 0` means that the first nonzero coordinate of `y` is
positive. -/
theorem toLex_pos_iff {n : ℕ} (y : Fin n → ℤ) :
    toLex (0 : Fin n → ℤ) < toLex y ↔ ∃ i, (∀ j < i, y j = 0) ∧ 0 < y i := by
  change (∃ i, (∀ j, j < i → (0 : ℤ) = y j) ∧ (0 : ℤ) < y i) ↔ _
  simp only [eq_comm (a := (0 : ℤ))]

private lemma exists_first_ne_zero {n : ℕ} {y : Fin n → ℤ} (hy : y ≠ 0) :
    ∃ i, (∀ j < i, y j = 0) ∧ y i ≠ 0 := by
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | y i ≠ 0} (Function.ne_iff.mp hy)
  exact ⟨i, fun j hj => not_not.mp fun h => hmin j h hj, hi⟩

/-- **The arithmetic core of Lemma 2.3, (ii).** For `|y| ≤ K` (also for `y = 0`):
`y ≥_lex 0` if and only if `y·v ≥ 0`. -/
theorem toLex_nonneg_iff_sum_mul_lexVec_nonneg (K : ℕ) {n : ℕ} (y : Fin n → ℤ)
    (hy : ∀ l, |y l| ≤ (K : ℤ)) :
    toLex y ≥ toLex (0 : Fin n → ℤ) ↔ ∑ l, y l * lexVec K n l ≥ 0 := by
  rcases eq_or_ne y 0 with rfl | hne
  · simp
  obtain ⟨i, h0, hi⟩ := exists_first_ne_zero hne
  obtain ⟨-, hs⟩ := sign_sum_mul_lexVec K y i hy h0 hi
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · rw [Int.sign_eq_neg_one_of_neg hneg, Int.sign_eq_neg_one_iff_neg] at hs
    have hlt : toLex y < toLex (0 : Fin n → ℤ) := ⟨i, h0, hneg⟩
    exact iff_of_false (not_le_of_gt hlt) (not_le_of_gt hs)
  · rw [Int.sign_eq_one_of_pos hpos, Int.sign_eq_one_iff_pos] at hs
    exact iff_of_true ((toLex_pos_iff y).mpr ⟨i, h0, hpos⟩).le hs.le

end LexArithmetic

end CharacterBasis
