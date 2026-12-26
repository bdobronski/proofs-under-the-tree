import CharacterBasisGroups.Basic
import CharacterBasis.Burkholder

/-!
# Lemma 4.2 (`lem:torsion`): initial segments of the order `≼` on `⨁_j ℤ/m_j`

The module also contains a version of Lemma 4.1 (`lem:moments`), as `rosenthal`. Lemma 3.1
(`CyclicBound`) is a hypothesis here; it is proved in `CharacterBasisGroups.Cyclic`. Norms on the
finite group are written as finite sums over its points.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasisGroups


/-! ## Characters -/

section Characters

variable {m : ℕ} [NeZero m]

theorem norm_charZ (φ x : ZMod m) : ‖charZ m φ x‖ = 1 := Circle.norm_coe _

theorem charZ_zero_left (x : ZMod m) : charZ m 0 x = 1 := by
  simp [charZ]

theorem charZ_add_left (φ φ' x : ZMod m) :
    charZ m (φ + φ') x = charZ m φ x * charZ m φ' x := by
  simp only [charZ, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem charZ_add_right (φ x x' : ZMod m) :
    charZ m φ (x + x') = charZ m φ x * charZ m φ x' := by
  simp only [charZ, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem charZ_comm (φ x : ZMod m) : charZ m φ x = charZ m x φ := by
  rw [charZ, charZ, mul_comm]

theorem conj_charZ (φ x : ZMod m) : conj (charZ m φ x) = charZ m (-φ) x := by
  rw [charZ, charZ, neg_mul, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem sum_charZ (φ : ZMod m) : ∑ x, charZ m φ x = if φ = 0 then (m : ℂ) else 0 := by
  have h := AddChar.sum_mulShift φ (ZMod.isPrimitive_stdAddChar m)
  simpa only [ZMod.stdAddChar_apply, charZ, mul_comm, ZMod.card, Nat.cast_ite,
    Nat.cast_zero] using h

theorem charZ_orth (φ ψ : ZMod m) :
    ∑ x, charZ m φ x * conj (charZ m ψ x) = if φ = ψ then (m : ℂ) else 0 := by
  simp only [conj_charZ, ← charZ_add_left, ← sub_eq_add_neg, sum_charZ, sub_eq_zero]

theorem charZ_one_ne_one {φ : ZMod m} (h : φ ≠ 0) : charZ m φ 1 ≠ 1 := by
  rw [charZ, mul_one, Ne, Circle.coe_eq_one, ← AddChar.map_zero_eq_one (ZMod.toCircle (N := m))]
  exact fun h' => h (ZMod.injective_toCircle h')

variable {r : ℕ} {mm : Fin r → ℕ} [∀ j, NeZero (mm j)]

theorem norm_charF (φ x : ∀ j, ZMod (mm j)) : ‖charF mm φ x‖ = 1 := by
  simp only [charF, norm_prod, norm_charZ, Finset.prod_const_one]

theorem charF_zero_left (x : ∀ j, ZMod (mm j)) : charF mm 0 x = 1 := by
  simp only [charF, Pi.zero_apply, charZ_zero_left, Finset.prod_const_one]

theorem charF_add_left (φ φ' x : ∀ j, ZMod (mm j)) :
    charF mm (φ + φ') x = charF mm φ x * charF mm φ' x := by
  simp only [charF, Pi.add_apply, charZ_add_left, Finset.prod_mul_distrib]

theorem charF_add_right (φ x x' : ∀ j, ZMod (mm j)) :
    charF mm φ (x + x') = charF mm φ x * charF mm φ x' := by
  simp only [charF, Pi.add_apply, charZ_add_right, Finset.prod_mul_distrib]

theorem charF_comm (φ x : ∀ j, ZMod (mm j)) : charF mm φ x = charF mm x φ := by
  simp only [charF, charZ_comm]

theorem conj_charF (φ x : ∀ j, ZMod (mm j)) : conj (charF mm φ x) = charF mm (-φ) x := by
  simp only [charF, map_prod, conj_charZ, Pi.neg_apply]

/-- Translation in one coordinate. -/
theorem charF_single (φ : ∀ j, ZMod (mm j)) (l : Fin r) (t : ZMod (mm l)) :
    charF mm φ (Pi.single l t) = charZ (mm l) (φ l) t := by
  rw [charF, Finset.prod_eq_single l]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, charZ_comm, charZ_zero_left]
  · intro h
    exact absurd (Finset.mem_univ l) h

theorem sum_charF (φ : ∀ j, ZMod (mm j)) :
    ∑ x, charF mm φ x = if φ = 0 then ((Fintype.card (∀ j, ZMod (mm j)) : ℕ) : ℂ) else 0 := by
  simp only [charF]
  rw [← Fintype.prod_sum fun j t => charZ (mm j) (φ j) t]
  simp only [sum_charZ]
  split_ifs with h
  · simp [h, Fintype.card_pi, ZMod.card]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [ite_eq_right_iff]
    exact fun h0 => absurd h0 hj

theorem charF_orth (φ ψ : ∀ j, ZMod (mm j)) :
    ∑ x, charF mm φ x * conj (charF mm ψ x) =
      if φ = ψ then ((Fintype.card (∀ j, ZMod (mm j)) : ℕ) : ℂ) else 0 := by
  simp only [conj_charF, ← charF_add_left, ← sub_eq_add_neg, sum_charF, sub_eq_zero]

end Characters

/-! ## The measure and sums -/

section Sums

theorem unif_singleton {m : ℕ} [NeZero m] (t : ZMod m) :
    unif m {t} = ENNReal.ofReal ((m : ℝ)⁻¹) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [unif, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
    ENNReal.ofReal_inv_of_pos hm, ENNReal.ofReal_natCast]

theorem unifPi_singleton {r : ℕ} (m : Fin r → ℕ) [∀ j, NeZero (m j)] (x : ∀ j, ZMod (m j)) :
    unifPi m {x} = ENNReal.ofReal (∏ j, (m j : ℝ)⁻¹) := by
  rw [unifPi, Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity]
  exact Finset.prod_congr rfl fun j _ => unif_singleton _

theorem prod_inv_pos {r : ℕ} (m : Fin r → ℕ) [∀ j, NeZero (m j)] :
    (0 : ℝ) < ∏ j, (m j : ℝ)⁻¹ :=
  Finset.prod_pos fun j _ => by
    have : (0 : ℝ) < m j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (m j))
    positivity

variable {X E : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [NormedAddCommGroup E]

/-- The `L^p` norm on a finite type in which every point has the same mass `w`. -/
theorem eLpNorm_eq_sum (μ : Measure X) {w : ℝ} (hw : 0 < w)
    (hμ : ∀ x, μ {x} = ENNReal.ofReal w) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : X → E) :
    eLpNorm f p μ = ENNReal.ofReal ((w * ∑ x, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal)) := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp .of_discrete, lintegral_fintype]
  have h1 : ∀ x, ‖f x‖ₑ ^ p.toReal * μ {x} = ENNReal.ofReal (w * ‖f x‖ ^ p.toReal) := by
    intro x
    rw [hμ, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP.le, mul_comm,
      ← ENNReal.ofReal_mul hw.le]
  simp only [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity), ← Finset.mul_sum,
    ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg hw.le (Finset.sum_nonneg fun x _ => by positivity)) (by positivity)]

theorem eLpNorm_le_iff_sum (μ : Measure X) {w : ℝ} (hw : 0 < w)
    (hμ : ∀ x, μ {x} = ENNReal.ofReal w) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {C : ℝ}
    (hC : 0 ≤ C) {F : Type*} [NormedAddCommGroup F] (g : X → E) (f : X → F) :
    eLpNorm g p μ ≤ ENNReal.ofReal C * eLpNorm f p μ ↔
      ∑ x, ‖g x‖ ^ p.toReal ≤ C ^ p.toReal * ∑ x, ‖f x‖ ^ p.toReal := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hSf : 0 ≤ ∑ x, ‖f x‖ ^ p.toReal := Finset.sum_nonneg fun x _ => by positivity
  have hSg : 0 ≤ ∑ x, ‖g x‖ ^ p.toReal := Finset.sum_nonneg fun x _ => by positivity
  have hCP : 0 ≤ C ^ p.toReal := Real.rpow_nonneg hC _
  rw [eLpNorm_eq_sum μ hw hμ hp0 hp, eLpNorm_eq_sum μ hw hμ hp0 hp, ← ENNReal.ofReal_mul hC,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.rpow_nonneg (mul_nonneg hw.le hSf) _))]
  have e : C * (w * ∑ x, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal) =
      (w * (C ^ p.toReal * ∑ x, ‖f x‖ ^ p.toReal)) ^ (1 / p.toReal) := by
    rw [mul_left_comm, Real.mul_rpow hCP (mul_nonneg hw.le hSf), ← Real.rpow_mul hC,
      mul_one_div_cancel hP.ne', Real.rpow_one]
  rw [e, Real.rpow_le_rpow_iff (mul_nonneg hw.le hSg)
    (mul_nonneg hw.le (mul_nonneg hCP hSf)) (by positivity)]
  exact ⟨fun h => le_of_mul_le_mul_left h hw, fun h => mul_le_mul_of_nonneg_left h hw.le⟩

end Sums

/-! ## The substitute for the Burkholder–Rosenthal inequality -/

section RealInequalities

theorem mul_rpow_sub_one' {q u : ℝ} (hq : 1 ≤ q) (hu : 0 ≤ u) : u * u ^ (q - 1) = u ^ q := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · rw [Real.rpow_sub_one hu.ne']
    field_simp

theorem key_step {q a v : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hv : 0 ≤ v) :
    (a + v) ^ q ≤ a ^ q + q * 2 ^ q * (v * a ^ (q - 1) + v ^ q) := by
  have hq0 : 0 ≤ q := by linarith
  have h2 : (0 : ℝ) < 2 ^ q := by positivity
  have haq : 0 ≤ a ^ q := by positivity
  have hvq : 0 ≤ v ^ q := by positivity
  have haq1 : 0 ≤ a ^ (q - 1) := by positivity
  have hc : 0 ≤ q * 2 ^ q := mul_nonneg hq0 h2.le
  rcases le_or_gt v a with h | h
  · rcases ha.eq_or_lt with rfl | ha'
    · have hv0 : v = 0 := le_antisymm h hv
      subst hv0
      rw [add_zero]
      nlinarith [mul_nonneg hc (add_nonneg (mul_nonneg hv haq1) hvq)]
    have hb : 0 < a + v := by linarith
    have hbq : 0 < (a + v) ^ q := by positivity
    have hB := one_add_mul_self_le_rpow_one_add (s := -v / (a + v))
      (by rw [neg_div, neg_le_neg_iff, div_le_one hb]; linarith) hq
    have e1 : 1 + -v / (a + v) = a / (a + v) := by field_simp; ring
    rw [e1, Real.div_rpow ha hb.le] at hB
    have h3 : (a + v) ^ q - q * v * (a + v) ^ (q - 1) ≤ a ^ q := by
      have h' := mul_le_mul_of_nonneg_right hB hbq.le
      rw [div_mul_cancel₀ _ hbq.ne'] at h'
      have e2 : (1 + q * (-v / (a + v))) * (a + v) ^ q =
          (a + v) ^ q - q * v * (a + v) ^ (q - 1) := by
        rw [Real.rpow_sub_one hb.ne']
        field_simp
        ring
      linarith
    have h4 : (a + v) ^ (q - 1) ≤ 2 ^ q * a ^ (q - 1) :=
      calc (a + v) ^ (q - 1) ≤ (2 * a) ^ (q - 1) :=
            Real.rpow_le_rpow hb.le (by linarith) (by linarith)
        _ = 2 ^ (q - 1) * a ^ (q - 1) := Real.mul_rpow (by norm_num) ha
        _ ≤ 2 ^ q * a ^ (q - 1) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) haq1
    have h5 : q * v * (a + v) ^ (q - 1) ≤ q * 2 ^ q * (v * a ^ (q - 1)) :=
      calc q * v * (a + v) ^ (q - 1) ≤ q * v * (2 ^ q * a ^ (q - 1)) :=
            mul_le_mul_of_nonneg_left h4 (mul_nonneg hq0 hv)
        _ = q * 2 ^ q * (v * a ^ (q - 1)) := by ring
    have h6 : 0 ≤ q * 2 ^ q * v ^ q := mul_nonneg hc hvq
    rw [mul_add]
    linarith
  · have h6 : (a + v) ^ q ≤ 2 ^ q * v ^ q :=
      calc (a + v) ^ q ≤ (2 * v) ^ q := Real.rpow_le_rpow (by linarith) (by linarith) hq0
        _ = 2 ^ q * v ^ q := Real.mul_rpow (by norm_num) hv
    have h7 : 2 ^ q * v ^ q ≤ q * 2 ^ q * v ^ q := by
      have h' : 0 ≤ 2 ^ q * v ^ q := by positivity
      nlinarith
    have h8 : 0 ≤ q * 2 ^ q * (v * a ^ (q - 1)) := mul_nonneg hc (mul_nonneg hv haq1)
    rw [mul_add]
    linarith

theorem telescope {q : ℝ} (hq : 1 ≤ q) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) (n : ℕ) :
    (∑ j ∈ Finset.range n, c j) ^ q ≤ q * 2 ^ q *
      ∑ j ∈ Finset.range n, (c j * (∑ i ∈ Finset.range j, c i) ^ (q - 1) + c j ^ q) := by
  induction n with
  | zero => simp [Real.zero_rpow (by linarith : q ≠ 0)]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    have h := key_step hq (Finset.sum_nonneg fun j (_ : j ∈ Finset.range n) => hc j) (hc n)
    linarith

theorem sum_rpow_le {ι : Type*} {q : ℝ} (hq : 1 ≤ q) (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) : ∑ j ∈ s, w j ^ q ≤ (∑ j ∈ s, w j) ^ q := by
  have hW : 0 ≤ ∑ j ∈ s, w j := Finset.sum_nonneg hw
  calc ∑ j ∈ s, w j ^ q = ∑ j ∈ s, w j * w j ^ (q - 1) :=
        Finset.sum_congr rfl fun j hj => (mul_rpow_sub_one' hq (hw j hj)).symm
    _ ≤ ∑ j ∈ s, w j * (∑ j ∈ s, w j) ^ (q - 1) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hw j hj) (Finset.single_le_sum hw hj) (by linarith)) (hw j hj)
    _ = (∑ j ∈ s, w j) ^ q := by rw [← Finset.sum_mul, mul_rpow_sub_one' hq hW]

theorem young {q lam W X : ℝ} (hq : 1 ≤ q) (hlam : 0 < lam) (hW : 0 ≤ W) (hX : 0 ≤ X) :
    W * X ^ (q - 1) ≤ lam ^ (q - 1) * W ^ q + X ^ q / lam := by
  have h1 : 0 ≤ lam ^ (q - 1) * W ^ q := by positivity
  have h2 : 0 ≤ X ^ q / lam := by positivity
  rcases le_or_gt X (lam * W) with h | h
  · have h3 : W * X ^ (q - 1) ≤ lam ^ (q - 1) * W ^ q :=
      calc W * X ^ (q - 1) ≤ W * (lam * W) ^ (q - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX h (by linarith)) hW
        _ = lam ^ (q - 1) * (W * W ^ (q - 1)) := by
            rw [Real.mul_rpow hlam.le hW]; ring
        _ = lam ^ (q - 1) * W ^ q := by rw [mul_rpow_sub_one' hq hW]
    linarith
  · have h3 : W * X ^ (q - 1) ≤ X ^ q / lam :=
      calc W * X ^ (q - 1) ≤ X / lam * X ^ (q - 1) :=
            mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hlam]; linarith) (by positivity)
        _ = X ^ q / lam := by rw [div_mul_eq_mul_div, mul_rpow_sub_one' hq hX]
    linarith

/-- **Lemma 4.1** (`lem:moments`), an elementary substitute for the Burkholder–Rosenthal inequality.
It is used with `q = p/2 ≥ 1`. The expectations are written as sums over a finite set, and the
constant is slightly different from the one in the paper: here `c = q 2^q`. -/
theorem rosenthal {X : Type*} [Fintype X] {q K : ℝ} (hq : 1 ≤ q) (hK : 0 ≤ K) (n : ℕ)
    (v w : ℕ → X → ℝ) (hv : ∀ j x, 0 ≤ v j x) (hw : ∀ j x, 0 ≤ w j x)
    (h1 : ∀ j < n, ∑ x, v j x * (∑ i ∈ Finset.range j, v i x) ^ (q - 1) ≤
      ∑ x, w j x * (∑ i ∈ Finset.range j, v i x) ^ (q - 1))
    (h2 : ∀ j < n, ∑ x, v j x ^ q ≤ K * ∑ x, w j x ^ q) :
    ∑ x, (∑ j ∈ Finset.range n, v j x) ^ q ≤
      2 * (q * 2 ^ q) * ((2 * (q * 2 ^ q)) ^ (q - 1) + K) *
        ∑ x, (∑ j ∈ Finset.range n, w j x) ^ q := by
  have hq0 : 0 ≤ q := by linarith
  have hC : 0 < q * 2 ^ q := by positivity
  set C := q * 2 ^ q with hCdef
  set SX := ∑ x, (∑ j ∈ Finset.range n, v j x) ^ q with hSX
  set SW := ∑ x, (∑ j ∈ Finset.range n, w j x) ^ q with hSW
  have hXn : ∀ x, 0 ≤ ∑ j ∈ Finset.range n, v j x := fun x => Finset.sum_nonneg fun j _ => hv j x
  have hWn : ∀ x, 0 ≤ ∑ j ∈ Finset.range n, w j x := fun x => Finset.sum_nonneg fun j _ => hw j x
  -- step 1
  have s1 : SX ≤ C * ∑ j ∈ Finset.range n,
      (∑ x, v j x * (∑ i ∈ Finset.range j, v i x) ^ (q - 1) + ∑ x, v j x ^ q) := by
    have h : SX ≤ ∑ x, C * ∑ j ∈ Finset.range n,
        (v j x * (∑ i ∈ Finset.range j, v i x) ^ (q - 1) + v j x ^ q) :=
      Finset.sum_le_sum fun x _ => telescope hq (fun j => v j x) (fun j => hv j x) n
    rw [← Finset.mul_sum, Finset.sum_comm] at h
    simpa only [Finset.sum_add_distrib] using h
  have s2 : ∑ j ∈ Finset.range n,
      (∑ x, v j x * (∑ i ∈ Finset.range j, v i x) ^ (q - 1) + ∑ x, v j x ^ q) ≤
      ∑ j ∈ Finset.range n,
        (∑ x, w j x * (∑ i ∈ Finset.range j, v i x) ^ (q - 1) + K * ∑ x, w j x ^ q) :=
    Finset.sum_le_sum fun j hj =>
      add_le_add (h1 j (Finset.mem_range.mp hj)) (h2 j (Finset.mem_range.mp hj))
  have s3 : ∑ j ∈ Finset.range n,
        (∑ x, w j x * (∑ i ∈ Finset.range j, v i x) ^ (q - 1) + K * ∑ x, w j x ^ q) ≤
      ∑ x, ((∑ j ∈ Finset.range n, w j x) * (∑ j ∈ Finset.range n, v j x) ^ (q - 1) +
        K * (∑ j ∈ Finset.range n, w j x) ^ q) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left
      (sum_rpow_le hq _ _ fun j _ => hw j x) hK)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hv i x) ?_ (by linarith)) (hw j x)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (Finset.mem_range.mp hj).le) fun i _ _ => hv i x
  have s4 : ∑ x, ((∑ j ∈ Finset.range n, w j x) * (∑ j ∈ Finset.range n, v j x) ^ (q - 1) +
        K * (∑ j ∈ Finset.range n, w j x) ^ q) ≤
      ((2 * C) ^ (q - 1) + K) * SW + SX / (2 * C) := by
    have h : ∀ x, (∑ j ∈ Finset.range n, w j x) * (∑ j ∈ Finset.range n, v j x) ^ (q - 1) +
        K * (∑ j ∈ Finset.range n, w j x) ^ q ≤
        ((2 * C) ^ (q - 1) + K) * (∑ j ∈ Finset.range n, w j x) ^ q +
          (∑ j ∈ Finset.range n, v j x) ^ q / (2 * C) := by
      intro x
      have hy := young hq (by positivity : 0 < 2 * C) (hWn x) (hXn x)
      rw [add_mul]
      linarith
    refine (Finset.sum_le_sum fun x _ => h x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  have s5 : SX ≤ C * (((2 * C) ^ (q - 1) + K) * SW + SX / (2 * C)) :=
    s1.trans (mul_le_mul_of_nonneg_left (s2.trans (s3.trans s4)) hC.le)
  have e : C * (SX / (2 * C)) = SX / 2 := by field_simp
  rw [mul_add, e] at s5
  have e2 : 2 * C * ((2 * C) ^ (q - 1) + K) * SW = 2 * (C * (((2 * C) ^ (q - 1) + K) * SW)) := by
    ring
  rw [e2]
  linarith

end RealInequalities


/-! ## One variable at a time -/

section Slices

theorem pairing {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I] (χ : I → X → ℂ) (N : ℂ)
    (horth : ∀ i i', ∑ x, χ i x * conj (χ i' x) = if i = i' then N else 0) (a c : I → ℂ) :
    ∑ x, (∑ i, a i * χ i x) * conj (∑ i, c i * χ i x) = N * ∑ i, a i * conj (c i) :=
  calc ∑ x, (∑ i, a i * χ i x) * conj (∑ i, c i * χ i x)
      = ∑ x, ∑ i, ∑ i', (a i * conj (c i')) * (χ i x * conj (χ i' x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [map_mul]
        ring
    _ = ∑ i, ∑ i', (a i * conj (c i')) * ∑ x, χ i x * conj (χ i' x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum]
    _ = N * ∑ i, a i * conj (c i) := by
        simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- Parseval's identity for a finite orthogonal system. -/
theorem parseval {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I] (χ : I → X → ℂ) (N : ℝ)
    (horth : ∀ i i', ∑ x, χ i x * conj (χ i' x) = if i = i' then (N : ℂ) else 0) (a : I → ℂ) :
    ∑ x, ‖∑ i, a i * χ i x‖ ^ 2 = N * ∑ i, ‖a i‖ ^ 2 := by
  have h := pairing χ N horth a a
  simp only [Complex.mul_conj'] at h
  exact_mod_cast h

/-- The interval `{-b, …, -1}` of Lemma 3.1. -/
def Iset {m : ℕ} (b : ZMod m) : Set (ZMod m) :=
  {φ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ b.val ∧ φ = -(k : ZMod m)}

/-- Lemma 3.1 in terms of sums. -/
theorem oneD (h : CyclicBound) {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (m : ℕ) [NeZero m] (b : ZMod m) (γ : ZMod m → ℂ),
      ∑ t, ‖∑ ψ, (Iset b).indicator γ ψ * charZ m ψ t‖ ^ p.toReal ≤
        κ ^ p.toReal * ∑ t, ‖∑ ψ, γ ψ * charZ m ψ t‖ ^ p.toReal := by
  obtain ⟨κ, hκ, hc⟩ := h p hp1 hp
  refine ⟨κ.toReal, ENNReal.toReal_nonneg, fun m _ b γ => ?_⟩
  have hm : (0 : ℝ) < (m : ℝ)⁻¹ := by
    have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    positivity
  have h1 := hc m b.val (ZMod.val_lt b) Finset.univ γ
  rw [← ENNReal.ofReal_toReal hκ] at h1
  exact (eLpNorm_le_iff_sum (unif m) hm unif_singleton (zero_lt_one.trans hp1).ne' hp.ne
    ENNReal.toReal_nonneg _ _).mp h1

theorem oneD_two {m : ℕ} [NeZero m] (I : Set (ZMod m)) (γ : ZMod m → ℂ) :
    ∑ t, ‖∑ ψ, I.indicator γ ψ * charZ m ψ t‖ ^ 2 ≤ ∑ t, ‖∑ ψ, γ ψ * charZ m ψ t‖ ^ 2 := by
  have ho : ∀ φ ψ : ZMod m, ∑ x, charZ m φ x * conj (charZ m ψ x) =
      if φ = ψ then (((m : ℕ) : ℝ) : ℂ) else 0 := fun φ ψ => by
    rw [charZ_orth]
    simp
  rw [parseval (fun ψ t => charZ m ψ t) m ho, parseval (fun ψ t => charZ m ψ t) m ho]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => ?_) (Nat.cast_nonneg m)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2

variable {r : ℕ} (m : Fin r → ℕ) [∀ j, NeZero (m j)]

/-- The polynomial with coefficients `c`. -/
def poly (c : (∀ j, ZMod (m j)) → ℂ) (x : ∀ j, ZMod (m j)) : ℂ := ∑ y, c y * charF m y x

/-- An inequality between sums over the variable `j`, with the other variables fixed, implies the
inequality between the sums over the whole group. -/
theorem slice (j : Fin r) (G H : (∀ j, ZMod (m j)) → ℝ)
    (h : ∀ x, ∑ t : ZMod (m j), G (x + (Pi.single j t : ∀ j, ZMod (m j))) ≤
      ∑ t : ZMod (m j), H (x + (Pi.single j t : ∀ j, ZMod (m j)))) :
    ∑ x, G x ≤ ∑ x, H x := by
  have key : ∀ F : (∀ j, ZMod (m j)) → ℝ,
      ∑ x, ∑ t : ZMod (m j), F (x + (Pi.single j t : ∀ j, ZMod (m j))) = (m j : ℝ) * ∑ x, F x := by
    intro F
    rw [Finset.sum_comm]
    have h' : ∀ t : ZMod (m j),
        ∑ x, F (x + (Pi.single j t : ∀ j, ZMod (m j))) = ∑ x, F x := fun t =>
      Equiv.sum_comp (Equiv.addRight (Pi.single j t : ∀ j, ZMod (m j))) F
    simp only [h', Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hm : (0 : ℝ) < m j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (m j))
  have h' := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h x
  rw [key, key] at h'
  exact le_of_mul_le_mul_left h' hm

theorem poly_slice (z : (∀ j, ZMod (m j)) → ℂ) (j : Fin r) (I : Set (ZMod (m j)))
    (x : ∀ j, ZMod (m j)) (t : ZMod (m j)) :
    poly m ({y | y j ∈ I}.indicator z) (x + Pi.single j t) =
      ∑ ψ, I.indicator (fun ψ => ∑ y with y j = ψ, z y * charF m y x) ψ * charZ (m j) ψ t := by
  rw [poly, ← Finset.sum_fiberwise Finset.univ (fun y : ∀ j, ZMod (m j) => y j)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  by_cases hψ : ψ ∈ I
  · rw [Set.indicator_of_mem hψ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy' : y j = ψ := (Finset.mem_filter.mp hy).2
    rw [Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, hy']; exact hψ), charF_add_right,
      charF_single, hy', mul_assoc]
  · rw [Set.indicator_of_notMem hψ, zero_mul]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hy' : y j = ψ := (Finset.mem_filter.mp hy).2
    rw [Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, hy']; exact hψ), zero_mul]

theorem poly_slice' (z : (∀ j, ZMod (m j)) → ℂ) (j : Fin r)
    (x : ∀ j, ZMod (m j)) (t : ZMod (m j)) :
    poly m z (x + Pi.single j t) =
      ∑ ψ, (∑ y with y j = ψ, z y * charF m y x) * charZ (m j) ψ t := by
  rw [poly, ← Finset.sum_fiberwise Finset.univ (fun y : ∀ j, ZMod (m j) => y j)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' : y j = ψ := (Finset.mem_filter.mp hy).2
  rw [charF_add_right, charF_single, hy', mul_assoc]

theorem slice_cyclic {P κ : ℝ} (j : Fin r) (b : ZMod (m j))
    (h1 : ∀ γ : ZMod (m j) → ℂ, ∑ t, ‖∑ ψ, (Iset b).indicator γ ψ * charZ (m j) ψ t‖ ^ P ≤
      κ ^ P * ∑ t, ‖∑ ψ, γ ψ * charZ (m j) ψ t‖ ^ P)
    (z : (∀ j, ZMod (m j)) → ℂ) :
    ∑ x, ‖poly m ({y | y j ∈ Iset b}.indicator z) x‖ ^ P ≤ κ ^ P * ∑ x, ‖poly m z x‖ ^ P := by
  rw [Finset.mul_sum]
  refine slice m j _ _ fun x => ?_
  have e1 : ∀ t : ZMod (m j), ‖poly m ({y | y j ∈ Iset b}.indicator z) (x + Pi.single j t)‖ ^ P =
      ‖∑ ψ, (Iset b).indicator (fun ψ => ∑ y with y j = ψ, z y * charF m y x) ψ *
        charZ (m j) ψ t‖ ^ P := fun t => by rw [poly_slice]
  have e2 : ∀ t : ZMod (m j), κ ^ P * ‖poly m z (x + Pi.single j t)‖ ^ P =
      κ ^ P * ‖∑ ψ, (∑ y with y j = ψ, z y * charF m y x) * charZ (m j) ψ t‖ ^ P :=
    fun t => by rw [poly_slice']
  rw [Finset.sum_congr rfl fun t _ => e1 t, Finset.sum_congr rfl fun t _ => e2 t,
    ← Finset.mul_sum]
  exact h1 _

theorem slice_parseval (j : Fin r) (I : Set (ZMod (m j))) (z : (∀ j, ZMod (m j)) → ℂ)
    (Z : (∀ j, ZMod (m j)) → ℝ) (hZ : ∀ x, 0 ≤ Z x)
    (hinv : ∀ x (t : ZMod (m j)), Z (x + Pi.single j t) = Z x) :
    ∑ x, ‖poly m ({y | y j ∈ I}.indicator z) x‖ ^ 2 * Z x ≤ ∑ x, ‖poly m z x‖ ^ 2 * Z x := by
  refine slice m j _ _ fun x => ?_
  have e1 : ∀ t : ZMod (m j), ‖poly m ({y | y j ∈ I}.indicator z) (x + Pi.single j t)‖ ^ 2 *
      Z (x + Pi.single j t) =
      ‖∑ ψ, I.indicator (fun ψ => ∑ y with y j = ψ, z y * charF m y x) ψ *
        charZ (m j) ψ t‖ ^ 2 * Z x := fun t => by rw [poly_slice, hinv]
  have e2 : ∀ t : ZMod (m j), ‖poly m z (x + Pi.single j t)‖ ^ 2 * Z (x + Pi.single j t) =
      ‖∑ ψ, (∑ y with y j = ψ, z y * charF m y x) * charZ (m j) ψ t‖ ^ 2 * Z x :=
    fun t => by rw [poly_slice', hinv]
  rw [Finset.sum_congr rfl fun t _ => e1 t, Finset.sum_congr rfl fun t _ => e2 t,
    ← Finset.sum_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (oneD_two I _) (hZ x)

end Slices

/-! ## The martingale and the square function -/

section Martingales

variable {r : ℕ} (m : Fin r → ℕ) [∀ j, NeZero (m j)]

/-- The frequencies whose coordinates with indices `≥ k` vanish. -/
def Lam (k : ℕ) : Set (∀ j, ZMod (m j)) := {y | ∀ l : Fin r, k ≤ (l : ℕ) → y l = 0}

/-- The frequencies whose last nonzero digit has index `k`. -/
def Dk (k : ℕ) : Set (∀ j, ZMod (m j)) := {y | y ∈ Lam m (k + 1) ∧ y ∉ Lam m k}

/-- The martingale differences of the polynomial with coefficients `z`, including the initial term.
-/
def del (z : (∀ j, ZMod (m j)) → ℂ) : ℕ → (∀ j, ZMod (m j)) → ℂ
  | 0 => fun _ => z 0
  | k + 1 => poly m ((Dk m k).indicator z)

/-- The σ-algebra generated by the coordinates with indices `< k`. -/
@[reducible] def coordSigma (k : ℕ) : MeasurableSpace (∀ j, ZMod (m j)) where
  MeasurableSet' s :=
    ∀ x y : ∀ j, ZMod (m j), (∀ l : Fin r, (l : ℕ) < k → x l = y l) → (x ∈ s ↔ y ∈ s)
  measurableSet_empty := fun _ _ _ => Iff.rfl
  measurableSet_compl := fun s hs x y hxy => not_congr (hs x y hxy)
  measurableSet_iUnion := fun f hf x y hxy => by
    simp only [Set.mem_iUnion]
    exact exists_congr fun i => hf i x y hxy

/-- The filtration which reveals the coordinates one after another. -/
def coordFiltration : Filtration ℕ (inferInstance : MeasurableSpace (∀ j, ZMod (m j))) where
  seq := coordSigma m
  mono' := fun _ _ hij _ hs x y hxy => hs x y fun l hl => hxy l (hl.trans_le hij)
  le' := fun _ _ _ => MeasurableSet.of_discrete

/-- The one-dimensional complex `ℓ²` space. -/
abbrev EU := EuclideanSpace ℂ Unit

def e0 : EU := EuclideanSpace.single () 1

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

theorem integral_unifPi (F : (∀ j, ZMod (m j)) → EU) :
    ∫ x, F x ∂unifPi m = (∏ j, (m j : ℝ)⁻¹) • ∑ x, F x := by
  have h := integral_fintype (μ := unifPi m) (f := F) Integrable.of_finite
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [measureReal_def, unifPi_singleton, ENNReal.toReal_ofReal (prod_inv_pos m).le]

/-- A term of the martingale: the part of the polynomial with frequencies in `Lam k`. -/
def Xe (z : (∀ j, ZMod (m j)) → ℂ) (k : ℕ) (x : ∀ j, ZMod (m j)) : EU :=
  poly m ((Lam m k).indicator z) x • e0

theorem charF_congr_of_mem_Lam {k : ℕ} {y : ∀ j, ZMod (m j)} (hy : y ∈ Lam m k)
    {x x' : ∀ j, ZMod (m j)} (h : ∀ l : Fin r, (l : ℕ) < k → x l = x' l) :
    charF m y x = charF m y x' := by
  refine Finset.prod_congr rfl fun l _ => ?_
  rcases lt_or_ge (l : ℕ) k with hl | hl
  · rw [h l hl]
  · rw [hy l hl, charZ_zero_left, charZ_zero_left]

theorem poly_congr_of_support {k : ℕ} (z : (∀ j, ZMod (m j)) → ℂ)
    (hz : ∀ y, y ∉ Lam m k → z y = 0) {x x' : ∀ j, ZMod (m j)}
    (h : ∀ l : Fin r, (l : ℕ) < k → x l = x' l) : poly m z x = poly m z x' := by
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ Lam m k
  · rw [charF_congr_of_mem_Lam m hy h]
  · rw [hz y hy, zero_mul, zero_mul]

theorem del_single (z : (∀ j, ZMod (m j)) → ℂ) {i : ℕ} (l : Fin r) (hi : i ≤ (l : ℕ))
    (x : ∀ j, ZMod (m j)) (t : ZMod (m l)) :
    del m z i (x + (Pi.single l t : ∀ j, ZMod (m j))) = del m z i x := by
  cases i with
  | zero => rfl
  | succ i =>
    refine poly_congr_of_support m (k := i + 1) _
      (fun y hy => Set.indicator_of_notMem (fun h : y ∈ Dk m i => hy h.1) z) fun l' hl' => ?_
    have hne : l' ≠ l := by
      rintro rfl
      omega
    rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]

theorem stronglyMeasurable_of_congr {k : ℕ} (f : (∀ j, ZMod (m j)) → EU)
    (hf : ∀ x x' : ∀ j, ZMod (m j), (∀ l : Fin r, (l : ℕ) < k → x l = x' l) → f x = f x') :
    StronglyMeasurable[coordFiltration m k] f :=
  ⟨fun _ => @SimpleFunc.mk _ (coordSigma m k) _ f
      (fun e x x' h => by rw [Set.mem_preimage, Set.mem_preimage, hf x x' h]) (Set.finite_range f),
    fun _ => tendsto_const_nhds⟩

theorem condExp_char_zero {i : ℕ} {y : ∀ j, ZMod (m j)} {l : Fin r} (hl : i ≤ (l : ℕ))
    (hy : y l ≠ 0) (a : EU) :
    (unifPi m)[fun x => charF m y x • a | coordFiltration m i] =ᵐ[unifPi m] 0 := by
  obtain ⟨g, hg⟩ : ∃ g : ∀ j, ZMod (m j), g = Pi.single l 1 := ⟨_, rfl⟩
  have hzero : ∀ s, MeasurableSet[coordFiltration m i] s →
      ∫ x in s, charF m y x • a ∂unifPi m = 0 := by
    intro s hs
    have hs' : ∀ x x' : ∀ j, ZMod (m j), (∀ l : Fin r, (l : ℕ) < i → x l = x' l) →
        (x ∈ s ↔ x' ∈ s) := hs
    rw [← integral_indicator MeasurableSet.of_discrete, integral_unifPi]
    have hmem : ∀ x : ∀ j, ZMod (m j), x + g ∈ s ↔ x ∈ s := fun x =>
      hs' _ _ fun l' hl' => by
        have hne : l' ≠ l := by
          rintro rfl
          omega
        rw [hg, Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
    have h1 : ∑ x, s.indicator (fun x => charF m y x • a) (x + g) =
        ∑ x, s.indicator (fun x => charF m y x • a) x :=
      Equiv.sum_comp (Equiv.addRight g) _
    have h2 : ∀ x : ∀ j, ZMod (m j), s.indicator (fun x => charF m y x • a) (x + g) =
        charZ (m l) (y l) 1 • s.indicator (fun x => charF m y x • a) x := by
      intro x
      by_cases h : x ∈ s
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem x).mpr h), charF_add_right,
          hg, charF_single, mul_comm, mul_smul]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((hmem x).mp h'),
          smul_zero]
    simp only [h2, ← Finset.smul_sum] at h1
    have h3 : (charZ (m l) (y l) 1 - 1) • ∑ x, s.indicator (fun x => charF m y x • a) x = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    rw [(smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (charZ_one_ne_one hy)), smul_zero]
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((coordFiltration m).le i) Integrable.of_finite
    (fun s _ _ => (integrable_zero _ _ _).integrableOn) (fun s hs _ => ?_)
    aestronglyMeasurable_zero).symm
  rw [hzero s hs]
  simp

omit [∀ j, NeZero (m j)] in
theorem Lam_mono {i j : ℕ} (hij : i ≤ j) : Lam m i ⊆ Lam m j :=
  fun _ hy l hl => hy l (hij.trans hl)

theorem stronglyMeasurable_Xe (z : (∀ j, ZMod (m j)) → ℂ) (k : ℕ) :
    StronglyMeasurable[coordFiltration m k] (Xe m z k) :=
  stronglyMeasurable_of_congr m _ fun x x' h => by
    rw [Xe, Xe, poly_congr_of_support m _ (fun y hy => Set.indicator_of_notMem hy z) h]

theorem condExp_Xe (z : (∀ j, ZMod (m j)) → ℂ) {i j : ℕ} (hij : i ≤ j) :
    (unifPi m)[Xe m z j | coordFiltration m i] =ᵐ[unifPi m] Xe m z i := by
  have hfun : Xe m z j = Xe m z i +
      ∑ y, fun x => charF m y x • ((Lam m j \ Lam m i).indicator z y • e0) := by
    funext x
    rw [Pi.add_apply, Finset.sum_apply]
    simp only [Xe, poly, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have key : (Lam m j).indicator z y =
        (Lam m i).indicator z y + (Lam m j \ Lam m i).indicator z y := by
      by_cases h1 : y ∈ Lam m i
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Lam_mono m hij h1),
          Set.indicator_of_notMem (fun h : y ∈ Lam m j \ Lam m i => h.2 h1), add_zero]
      · by_cases h2 : y ∈ Lam m j
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
            Set.indicator_of_mem (show y ∈ Lam m j \ Lam m i from ⟨h2, h1⟩), zero_add]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem (fun h : y ∈ Lam m j \ Lam m i => h2 h.1), zero_add]
    rw [key, add_mul, add_smul, mul_comm ((Lam m j \ Lam m i).indicator z y),
      mul_smul (charF m y x)]
  rw [hfun]
  have h0 : (unifPi m)[∑ y, fun x => charF m y x • ((Lam m j \ Lam m i).indicator z y • e0) |
      coordFiltration m i] =ᵐ[unifPi m] 0 := by
    refine (condExp_finsetSum (fun y _ => Integrable.of_finite) _).trans ?_
    have h : ∀ y ∈ (Finset.univ : Finset (∀ j, ZMod (m j))),
        (unifPi m)[fun x => charF m y x • ((Lam m j \ Lam m i).indicator z y • e0) |
          coordFiltration m i] =ᵐ[unifPi m] 0 := by
      intro y _
      by_cases hy : y ∈ Lam m i
      · have e : (fun x => charF m y x • ((Lam m j \ Lam m i).indicator z y • e0)) =
            (0 : (∀ j, ZMod (m j)) → EU) := by
          funext x
          rw [Set.indicator_of_notMem (fun h : y ∈ Lam m j \ Lam m i => h.2 hy), zero_smul,
            smul_zero]
          rfl
        rw [e, condExp_zero]
      · have hy' : ∃ l : Fin r, i ≤ (l : ℕ) ∧ y l ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hy hc
        obtain ⟨l, hl, hyl⟩ := hy'
        exact condExp_char_zero m hl hyl _
    filter_upwards [(Finset.eventually_all Finset.univ).mpr h] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun y hy => hx y hy
  refine (condExp_add Integrable.of_finite Integrable.of_finite _).trans ?_
  rw [condExp_of_stronglyMeasurable ((coordFiltration m).le i) (stronglyMeasurable_Xe m z i)
    Integrable.of_finite]
  filter_upwards [h0] with x hx
  rw [Pi.add_apply, hx, Pi.zero_apply, add_zero]

theorem mdiff_Xe (z : (∀ j, ZMod (m j)) → ℂ) (k : ℕ) (x : ∀ j, ZMod (m j)) :
    CharacterBasis.mdiff (Xe m z) k x = del m z k x • e0 := by
  cases k with
  | zero =>
    simp only [CharacterBasis.mdiff, Xe, del]
    congr 1
    rw [poly, Finset.sum_eq_single 0]
    · rw [Set.indicator_of_mem (fun l _ => rfl), charF_zero_left, mul_one]
    · intro y _ hy
      rw [Set.indicator_of_notMem
        (fun h : y ∈ Lam m 0 => hy (funext fun l => h l (Nat.zero_le _))), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | succ k =>
    simp only [CharacterBasis.mdiff, Xe, del, ← sub_smul]
    congr 1
    rw [poly, poly, poly, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← sub_mul]
    congr 1
    by_cases h1 : y ∈ Lam m k
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Lam_mono m (Nat.le_succ k) h1),
        Set.indicator_of_notMem (fun h : y ∈ Dk m k => h.2 h1), sub_self]
    · by_cases h2 : y ∈ Lam m (k + 1)
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem (show y ∈ Dk m k from ⟨h2, h1⟩), sub_zero]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem (fun h : y ∈ Dk m k => h2 h.1), sub_zero]

end Martingales

/-- The square function inequalities (Section 2 of the paper) for the coordinate filtration, in
terms of sums. They follow from `CharacterBasis.square_function_finite`. -/
theorem square_fn {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (r : ℕ) (m : Fin r → ℕ) [∀ j, NeZero (m j)] (z : (∀ j, ZMod (m j)) → ℂ),
      ∑ x, ‖poly m z x‖ ^ p.toReal ≤ B ^ p.toReal *
          ∑ x, (∑ k ∈ Finset.range (r + 1), ‖del m z k x‖ ^ 2) ^ (p.toReal / 2) ∧
      ∑ x, (∑ k ∈ Finset.range (r + 1), ‖del m z k x‖ ^ 2) ^ (p.toReal / 2) ≤
        B ^ p.toReal * ∑ x, ‖poly m z x‖ ^ p.toReal := by
  obtain ⟨c, hc⟩ := CharacterBasis.burkholderTheorem p hp1 hp
  obtain ⟨A, hA⟩ := CharacterBasis.exists_khintchineBound.{0} (zero_lt_one.trans hp1).ne' hp.ne
  have hB1 : 1 ≤ CharacterBasis.bBG p c A := le_max_left _ _
  have hB0 : 0 ≤ CharacterBasis.bBG p c A := zero_le_one.trans hB1
  refine ⟨CharacterBasis.bBG p c A, hB0, fun r m _ z => ?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨h1, h2⟩ := CharacterBasis.square_function_finite hp1 hp.ne hc hA Unit (∀ j, ZMod (m j))
    (unifPi m) r (coordFiltration m) (Xe m z) (fun j _ => stronglyMeasurable_Xe m z j)
    (fun i j hij _ => condExp_Xe m z hij) (fun j _ => MemLp.of_discrete)
  have hLam : (Lam m r).indicator z = z := funext fun y =>
    Set.indicator_of_mem (fun l hl => absurd hl (not_le.mpr l.isLt)) z
  have e1 : (fun ω => ∑ j ∈ Finset.range (r + 1), CharacterBasis.mdiff (Xe m z) j ω) =
      fun x => poly m z x • e0 := by
    funext x
    rw [CharacterBasis.sum_mdiff, Xe, hLam]
  have e2 : (fun ω => √(∑ j ∈ Finset.range (r + 1), ‖CharacterBasis.mdiff (Xe m z) j ω‖ ^ 2)) =
      fun x => √(∑ k ∈ Finset.range (r + 1), ‖del m z k x‖ ^ 2) := by
    funext x
    simp only [mdiff_Xe, norm_smul, norm_e0, mul_one]
  rw [e1, e2] at h1 h2
  have hb0 : ENNReal.ofReal (CharacterBasis.bBG p c A) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    exact zero_lt_one.trans_le hB1
  have h1' : eLpNorm (fun x => poly m z x • e0) p (unifPi m) ≤ ENNReal.ofReal (CharacterBasis.bBG p c A) *
      eLpNorm (fun x => √(∑ k ∈ Finset.range (r + 1), ‖del m z k x‖ ^ 2)) p (unifPi m) := by
    have h3 := mul_le_mul' (le_refl (ENNReal.ofReal (CharacterBasis.bBG p c A))) h1
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hb0 ENNReal.ofReal_ne_top, one_mul] at h3
  have t1 := (eLpNorm_le_iff_sum (unifPi m) (prod_inv_pos m) (unifPi_singleton m) hp0 hp.ne
    hB0 _ _).mp h1'
  have t2 := (eLpNorm_le_iff_sum (unifPi m) (prod_inv_pos m) (unifPi_singleton m) hp0 hp.ne
    hB0 _ _).mp h2
  have n1 : ∀ x, ‖poly m z x • e0‖ = ‖poly m z x‖ := fun x => by
    rw [norm_smul, norm_e0, mul_one]
  have n2 : ∀ x, ‖√(∑ k ∈ Finset.range (r + 1), ‖del m z k x‖ ^ 2)‖ ^ p.toReal =
      (∑ k ∈ Finset.range (r + 1), ‖del m z k x‖ ^ 2) ^ (p.toReal / 2) := fun x => by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Finset.sum_nonneg fun k _ => by positivity)]
    congr 1
    ring
  simp only [n1, n2] at t1 t2
  exact ⟨t1, t2⟩

/-! ## The case `p ≥ 2` -/

section Core

variable {r : ℕ} (m : Fin r → ℕ) [∀ j, NeZero (m j)]

/-- The set `{y | y + b ≼ b}`, that is, the initial segment translated by `-b`. -/
def Eb (b : ∀ j, ZMod (m j)) : Set (∀ j, ZMod (m j)) := {y | LastLE (y + b) b}

theorem val_add_lt_iff {n : ℕ} [NeZero n] (a b : ZMod n) :
    (a + b).val < b.val ↔ a ∈ Iset b := by
  constructor
  · intro h
    refine ⟨b.val - (a + b).val, by omega, Nat.sub_le _ _, ?_⟩
    rw [Nat.cast_sub h.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  · rintro ⟨k, hk1, hk2, rfl⟩
    have e : -(k : ZMod n) + b = ((b.val - k : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hk2, ZMod.natCast_zmod_val]
      ring
    rw [e, ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt (ZMod.val_lt b))]
    omega

/-- The description (4.2) of the translated segment: if the last nonzero digit of `y` has index `j`,
then `y + b ≼ b` if and only if `y_j ∈ {-b_j, …, -1}`. -/
theorem mem_Eb_iff (b : ∀ j, ZMod (m j)) (j : Fin r) {y : ∀ j, ZMod (m j)}
    (hy : y ∈ Dk m (j : ℕ)) : y ∈ Eb m b ↔ y j ∈ Iset (b j) := by
  have hj0 : y j ≠ 0 := by
    intro h0
    refine hy.2 fun l hl => ?_
    rcases Nat.eq_or_lt_of_le hl with h | h
    · rw [← Fin.ext h, h0]
    · exact hy.1 l h
  constructor
  · rintro (h | ⟨j', h1, h2⟩)
    · have hy0 : y = 0 := by simpa using h
      exact absurd (congrFun hy0 j) hj0
    · have hj' : y j' ≠ 0 := by
        intro h0
        rw [Pi.add_apply, h0, zero_add] at h1
        exact lt_irrefl _ h1
      have h2' : ∀ i, j' < i → y i = 0 := fun i hi => by simpa using h2 i hi
      rcases lt_trichotomy j' j with hlt | heq | hgt
      · exact absurd (h2' j hlt) hj0
      · subst heq
        exact (val_add_lt_iff _ _).mp h1
      · exact absurd (hy.1 j' (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))) hj'
  · intro hI
    refine Or.inr ⟨j, (val_add_lt_iff _ _).mpr hI, fun i hi => ?_⟩
    rw [Pi.add_apply, hy.1 i (Nat.succ_le_of_lt (Fin.lt_def.mp hi)), zero_add]

theorem indicator_Dk_Eb (b : ∀ j, ZMod (m j)) (c : (∀ j, ZMod (m j)) → ℂ) (j : Fin r) :
    (Dk m (j : ℕ)).indicator ((Eb m b).indicator c) =
      {y | y j ∈ Iset (b j)}.indicator ((Dk m (j : ℕ)).indicator c) := by
  funext y
  by_cases hy : y ∈ Dk m (j : ℕ)
  · have key := mem_Eb_iff m b j hy
    by_cases hI : y j ∈ Iset (b j)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (key.mpr hI),
        Set.indicator_of_mem (show y ∈ {y | y j ∈ Iset (b j)} from hI), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_mem hy, Set.indicator_of_notMem (fun h => hI (key.mp h)),
        Set.indicator_of_notMem (show y ∉ {y | y j ∈ Iset (b j)} from hI)]
  · by_cases hI : y j ∈ Iset (b j)
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_mem (show y ∈ {y | y j ∈ Iset (b j)} from hI),
        Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (show y ∉ {y | y j ∈ Iset (b j)} from hI)]

end Core

/-- Lemma 4.2 for `p ≥ 2` and the translated segment, in terms of sums. -/
theorem core_ge_two (h : CyclicBound) {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp : p < ∞) : ∃ Y : ℝ, 0 ≤ Y ∧
    ∀ (r : ℕ) (m : Fin r → ℕ) [∀ j, NeZero (m j)] (b : ∀ j, ZMod (m j))
      (c : (∀ j, ZMod (m j)) → ℂ),
      ∑ x, ‖poly m ((Eb m b).indicator c) x‖ ^ p.toReal ≤
        Y ^ p.toReal * ∑ x, ‖poly m c x‖ ^ p.toReal := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp2
  have hP2 : 2 ≤ p.toReal := by
    have h' := ENNReal.toReal_mono hp.ne hp2
    simpa using h'
  have hP0 : 0 < p.toReal := by linarith
  have hq : 1 ≤ p.toReal / 2 := by linarith
  obtain ⟨κ, hκ, hcyc⟩ := oneD h hp1 hp
  obtain ⟨B, hB, hsq⟩ := square_fn hp1 hp
  have hκP : 0 ≤ 1 + κ ^ p.toReal := add_nonneg zero_le_one (Real.rpow_nonneg hκ _)
  have hC : 0 ≤ p.toReal / 2 * 2 ^ (p.toReal / 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg zero_le_two _)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * (p.toReal / 2 * 2 ^ (p.toReal / 2)) *
      ((2 * (p.toReal / 2 * 2 ^ (p.toReal / 2))) ^ (p.toReal / 2 - 1) + (1 + κ ^ p.toReal)) :=
    ⟨_, rfl⟩
  have hK : 0 ≤ K := by
    rw [hKdef]
    exact mul_nonneg (mul_nonneg zero_le_two hC)
      (add_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hC) _) hκP)
  have hBP : 0 ≤ B ^ p.toReal := Real.rpow_nonneg hB _
  have hT : 0 ≤ B ^ p.toReal * K * B ^ p.toReal := mul_nonneg (mul_nonneg hBP hK) hBP
  refine ⟨(B ^ p.toReal * K * B ^ p.toReal) ^ (1 / p.toReal), Real.rpow_nonneg hT _,
    fun r m _ b c => ?_⟩
  have hY : ((B ^ p.toReal * K * B ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal =
      B ^ p.toReal * K * B ^ p.toReal := by
    rw [← Real.rpow_mul hT, one_div_mul_cancel hP0.ne', Real.rpow_one]
  rw [hY]
  obtain ⟨zu, hzu⟩ : ∃ zu : (∀ j, ZMod (m j)) → ℂ, zu = (Eb m b).indicator c := ⟨_, rfl⟩
  rw [← hzu]
  have hzu0 : zu 0 = c 0 := by
    rw [hzu]
    exact Set.indicator_of_mem (show (0 : ∀ j, ZMod (m j)) ∈ Eb m b from Or.inl (zero_add b)) c
  have pw : ∀ a : ℝ, 0 ≤ a → (a ^ 2) ^ (p.toReal / 2) = a ^ p.toReal := fun a ha => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    congr 1
    push_cast
    ring
  have hsucc : ∀ j (hj : j < r), del m zu (j + 1) =
      poly m ({y | y ⟨j, hj⟩ ∈ Iset (b ⟨j, hj⟩)}.indicator ((Dk m j).indicator c)) :=
    fun j hj => by
      rw [hzu]
      exact congrArg (poly m) (indicator_Dk_Eb m b c ⟨j, hj⟩)
  have hsucc' : ∀ j, del m c (j + 1) = poly m ((Dk m j).indicator c) := fun j => rfl
  have hros := rosenthal (X := ∀ j, ZMod (m j)) hq hκP (r + 1)
    (fun k x => ‖del m zu k x‖ ^ 2) (fun k x => ‖del m c k x‖ ^ 2)
    (fun k x => by positivity) (fun k x => by positivity) ?h1 ?h2
  case h1 =>
    intro k hk
    show ∑ x, ‖del m zu k x‖ ^ 2 *
        (∑ i ∈ Finset.range k, ‖del m zu i x‖ ^ 2) ^ (p.toReal / 2 - 1) ≤
      ∑ x, ‖del m c k x‖ ^ 2 * (∑ i ∈ Finset.range k, ‖del m zu i x‖ ^ 2) ^ (p.toReal / 2 - 1)
    cases k with
    | zero =>
      refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
      simp only [del, hzu0]
    | succ j =>
      have hj : j < r := by omega
      rw [hsucc j hj, hsucc' j]
      refine slice_parseval m ⟨j, hj⟩ _ _ _
        (fun x => Real.rpow_nonneg (Finset.sum_nonneg fun i _ => by positivity) _)
        (fun x t => ?_)
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [del_single m zu ⟨j, hj⟩ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  case h2 =>
    intro k hk
    show ∑ x, (‖del m zu k x‖ ^ 2) ^ (p.toReal / 2) ≤
      (1 + κ ^ p.toReal) * ∑ x, (‖del m c k x‖ ^ 2) ^ (p.toReal / 2)
    simp only [pw _ (norm_nonneg _)]
    cases k with
    | zero =>
      simp only [del, hzu0]
      exact le_mul_of_one_le_left (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _)
        (by linarith [Real.rpow_nonneg hκ p.toReal])
    | succ j =>
      have hj : j < r := by omega
      rw [hsucc j hj, hsucc' j]
      refine (slice_cyclic m ⟨j, hj⟩ (b ⟨j, hj⟩) (hcyc (m ⟨j, hj⟩) (b ⟨j, hj⟩)) _).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith)
        (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _)
  rw [← hKdef] at hros
  have s1 := (hsq r m zu).1
  have s3 := (hsq r m c).2
  calc ∑ x, ‖poly m zu x‖ ^ p.toReal
      ≤ B ^ p.toReal *
          ∑ x, (∑ k ∈ Finset.range (r + 1), ‖del m zu k x‖ ^ 2) ^ (p.toReal / 2) := s1
    _ ≤ B ^ p.toReal *
          (K * ∑ x, (∑ k ∈ Finset.range (r + 1), ‖del m c k x‖ ^ 2) ^ (p.toReal / 2)) :=
        mul_le_mul_of_nonneg_left hros hBP
    _ ≤ B ^ p.toReal * (K * (B ^ p.toReal * ∑ x, ‖poly m c x‖ ^ p.toReal)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s3 hK) hBP
    _ = B ^ p.toReal * K * B ^ p.toReal * ∑ x, ‖poly m c x‖ ^ p.toReal := by ring

/-! ## Duality and the case `p < 2` -/

section Duality

variable {r : ℕ} (m : Fin r → ℕ) [∀ j, NeZero (m j)]

/-- Every function on the finite group is a polynomial. -/
theorem fourier_inversion (g : (∀ j, ZMod (m j)) → ℂ) :
    ∃ c : (∀ j, ZMod (m j)) → ℂ, ∀ x, poly m c x = g x := by
  have hN0 : ((Fintype.card (∀ j, ZMod (m j)) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun y => ((Fintype.card (∀ j, ZMod (m j)) : ℕ) : ℂ)⁻¹ *
    ∑ x', g x' * conj (charF m y x'), fun x => ?_⟩
  calc poly m _ x = ((Fintype.card (∀ j, ZMod (m j)) : ℕ) : ℂ)⁻¹ *
        ∑ x', g x' * ∑ y, charF m x y * conj (charF m x' y) := by
        simp only [poly, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y _ => ?_
        rw [charF_comm y x', charF_comm y x]
        ring
    _ = g x := by
        simp only [charF_orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        field_simp

/-- Duality: a bound for the truncation to `E` with the exponent `P'` implies the same bound with
the conjugate exponent `P`. -/
theorem dual_step {P P' Y : ℝ} (hPP : P.HolderConjugate P') (hY : 0 ≤ Y)
    (E : Set (∀ j, ZMod (m j)))
    (hE : ∀ c : (∀ j, ZMod (m j)) → ℂ, ∑ x, ‖poly m (E.indicator c) x‖ ^ P' ≤
      Y ^ P' * ∑ x, ‖poly m c x‖ ^ P')
    (a : (∀ j, ZMod (m j)) → ℂ) :
    ∑ x, ‖poly m (E.indicator a) x‖ ^ P ≤ Y ^ P * ∑ x, ‖poly m a x‖ ^ P := by
  have hP1 : 1 < P := hPP.lt
  have hP'1 : 1 < P' := hPP.symm.lt
  have hP0 : 0 < P := by linarith
  have hP'0 : 0 < P' := by linarith
  obtain ⟨F, hF⟩ : ∃ F, F = poly m (E.indicator a) := ⟨_, rfl⟩
  rw [← hF]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ x, ‖F x‖ ^ P := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ x, ‖poly m a x‖ ^ P := ⟨_, rfl⟩
  rw [← hS, ← hA]
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact Finset.sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _
  rcases hS0.eq_or_lt with h0 | hSpos
  · rw [← h0]
    exact mul_nonneg (Real.rpow_nonneg hY _) hA0
  obtain ⟨c, hc⟩ := fourier_inversion m fun x => ((‖F x‖ ^ (P - 2) : ℝ) : ℂ) * F x
  have hgn : ∀ x, ‖poly m c x‖ ^ P' = ‖F x‖ ^ P := by
    intro x
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases (norm_nonneg (F x)).eq_or_lt with h | h
    · rw [← h, mul_zero, Real.zero_rpow hP'0.ne', Real.zero_rpow hP0.ne']
    · have e : ‖F x‖ ^ (P - 2) * ‖F x‖ = ‖F x‖ ^ (P - 1) := by
        rw [← Real.rpow_add_one h.ne']
        congr 1
        ring
      rw [e, ← Real.rpow_mul h.le, hPP.sub_one_mul_conj]
  have hr : ∀ x, ‖F x‖ ^ (P - 2) * ‖F x‖ ^ 2 = ‖F x‖ ^ P := by
    intro x
    rcases (norm_nonneg (F x)).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hP0.ne']
      simp
    · rw [← Real.rpow_natCast, ← Real.rpow_add h]
      congr 1
      push_cast
      ring
  have e4 : (S : ℂ) = ∑ x, F x * conj (poly m c x) := by
    rw [hS, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hc, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj', ← hr x,
      Complex.ofReal_mul, Complex.ofReal_pow]
  have p1 := pairing (fun y x => charF m y x) _ charF_orth (E.indicator a) c
  have p2 := pairing (fun y x => charF m y x) _ charF_orth a (E.indicator c)
  have e3 : ∑ y, E.indicator a y * conj (c y) = ∑ y, a y * conj (E.indicator c y) :=
    Finset.sum_congr rfl fun y _ => by
      by_cases hy : y ∈ E
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, map_zero, zero_mul, mul_zero]
  have hpair : (S : ℂ) = ∑ x, poly m a x * conj (poly m (E.indicator c) x) := by
    rw [e4, hF]
    exact (p1.trans (congrArg _ e3)).trans p2.symm
  have h1 : S ≤ ∑ x, ‖poly m a x‖ * ‖poly m (E.indicator c) x‖ := by
    have h' := norm_sum_le Finset.univ (fun x => poly m a x * conj (poly m (E.indicator c) x))
    rw [← hpair, Complex.norm_real, Real.norm_of_nonneg hS0] at h'
    simpa only [norm_mul, Complex.norm_conj] using h'
  have h2 := Real.inner_le_Lp_mul_Lq Finset.univ (fun x => ‖poly m a x‖)
    (fun x => ‖poly m (E.indicator c) x‖) hPP
  simp only [abs_norm] at h2
  have h3 : ∑ x, ‖poly m (E.indicator c) x‖ ^ P' ≤ Y ^ P' * S := by
    have h' := hE c
    rw [Finset.sum_congr rfl fun x _ => hgn x, ← hS] at h'
    exact h'
  have h4 : S ≤ A ^ (1 / P) * (Y * S ^ (1 / P')) :=
    calc S ≤ ∑ x, ‖poly m a x‖ * ‖poly m (E.indicator c) x‖ := h1
      _ ≤ A ^ (1 / P) * (∑ x, ‖poly m (E.indicator c) x‖ ^ P') ^ (1 / P') := by
          rw [hA]
          exact h2
      _ ≤ A ^ (1 / P) * (Y ^ P' * S) ^ (1 / P') :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (norm_nonneg _) _) h3
            (by positivity)) (Real.rpow_nonneg hA0 _)
      _ = A ^ (1 / P) * (Y * S ^ (1 / P')) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hY _) hS0, ← Real.rpow_mul hY,
            mul_one_div_cancel hP'0.ne', Real.rpow_one]
  have h5 : S = S ^ (1 / P) * S ^ (1 / P') := by
    rw [one_div, one_div, ← Real.rpow_add hSpos, hPP.inv_add_inv_eq_one, Real.rpow_one]
  have h6 : S ^ (1 / P) ≤ A ^ (1 / P) * Y := by
    have hpos : 0 < S ^ (1 / P') := Real.rpow_pos_of_pos hSpos _
    have h' : S ^ (1 / P) * S ^ (1 / P') ≤ (A ^ (1 / P) * Y) * S ^ (1 / P') := by
      rw [← h5, mul_assoc]
      exact h4
    exact le_of_mul_le_mul_right h' hpos
  have h7 := Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) h6 hP0.le
  rw [← Real.rpow_mul hS0, one_div_mul_cancel hP0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hA0 _) hY, ← Real.rpow_mul hA0,
    one_div_mul_cancel hP0.ne', Real.rpow_one] at h7
  linarith [mul_comm A (Y ^ P)]

/-- Translating the frequencies by `b` does not change the absolute value. -/
theorem mod_norm (a : (∀ j, ZMod (m j)) → ℂ) (b x : ∀ j, ZMod (m j)) :
    ‖∑ k, a k * charF m k x‖ = ‖poly m (fun y => a (y + b)) x‖ := by
  rw [← Equiv.sum_comp (Equiv.addRight b) fun k => a k * charF m k x]
  have e : ∑ y, a ((Equiv.addRight b) y) * charF m ((Equiv.addRight b) y) x =
      poly m (fun y => a (y + b)) x * charF m b x := by
    rw [poly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    change a (y + b) * charF m (y + b) x = a (y + b) * charF m y x * charF m b x
    rw [charF_add_left, mul_assoc]
  rw [e, norm_mul, norm_charF, mul_one]

/-- Return from the translated segment to `{φ | φ ≼ b}` and from sums to `MultBound`. -/
theorem multBound_of_core {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {Y : ℝ} (hY : 0 ≤ Y)
    (b : ∀ j, ZMod (m j))
    (hcore : ∀ c : (∀ j, ZMod (m j)) → ℂ, ∑ x, ‖poly m ((Eb m b).indicator c) x‖ ^ p.toReal ≤
      Y ^ p.toReal * ∑ x, ‖poly m c x‖ ^ p.toReal) :
    MultBound (unifPi m) (charF m) p {φ | LastLE φ b} (ENNReal.ofReal Y) := by
  intro S a
  rw [eLpNorm_le_iff_sum (unifPi m) (prod_inv_pos m) (unifPi_singleton m) hp0 hp hY]
  obtain ⟨a', ha⟩ : ∃ a' : (∀ j, ZMod (m j)) → ℂ, a' = fun k => if k ∈ S then a k else 0 :=
    ⟨_, rfl⟩
  have ha' : ∀ k, a' k = if k ∈ S then a k else 0 := fun k => by rw [ha]
  have e1 : ∀ x, ∑ k ∈ S, a k * charF m k x = ∑ k, a' k * charF m k x := by
    intro x
    simp only [ha', ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have hind : ∀ k, ({φ | LastLE φ b} : Set (∀ j, ZMod (m j))).indicator a' k =
      if k ∈ S then ({φ | LastLE φ b} : Set (∀ j, ZMod (m j))).indicator a k else 0 := by
    intro k
    classical
    rw [Set.indicator_apply, Set.indicator_apply, ha' k]
    split_ifs <;> rfl
  have e2 : ∀ x, ∑ k ∈ S, ({φ | LastLE φ b} : Set (∀ j, ZMod (m j))).indicator a k * charF m k x =
      ∑ k, ({φ | LastLE φ b} : Set (∀ j, ZMod (m j))).indicator a' k * charF m k x := by
    intro x
    simp only [hind, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have e3 : (fun y => ({φ | LastLE φ b} : Set (∀ j, ZMod (m j))).indicator a' (y + b)) =
      (Eb m b).indicator fun y => a' (y + b) := by
    funext y
    by_cases hy : y ∈ Eb m b
    · rw [Set.indicator_of_mem hy,
        Set.indicator_of_mem (show y + b ∈ {φ | LastLE φ b} from hy)]
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (show y + b ∉ {φ | LastLE φ b} from hy)]
  simp only [e1, e2, mod_norm m _ b, e3]
  exact hcore _

end Duality

/-- **Lemma 4.2** (`lem:torsion`), with Lemma 3.1 (`CyclicBound`) as a hypothesis: the initial
segments `{φ | φ ≼ b}` of the order `≼` on `⨁_j ℤ/m_j` have multiplier norms on `L^p` bounded by a
constant that depends only on `p`. -/
theorem finiteGroupBound (h : CyclicBound) : FiniteGroupBound := by
  intro p hp1 hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  rcases le_or_gt 2 p with hp2 | hp2
  · obtain ⟨Y, hY, hcore⟩ := core_ge_two h hp2 hp
    exact ⟨ENNReal.ofReal Y, ENNReal.ofReal_ne_top, fun r m _ b =>
      multBound_of_core m hp0 hp.ne hY b (hcore r m b)⟩
  · have hP1 : 1 < p.toReal := CharacterBasis.Burkholder.one_lt_toReal hp1 hp.ne
    have hP2 : p.toReal < 2 := by
      have h' := (ENNReal.toReal_lt_toReal hp.ne (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mpr hp2
      simpa using h'
    have hconj := Real.HolderConjugate.conjExponent hP1
    obtain ⟨P', hP'⟩ : ∃ P' : ℝ, P' = Real.conjExponent p.toReal := ⟨_, rfl⟩
    rw [← hP'] at hconj
    have hP'2 : 2 ≤ P' := by
      rw [hP', Real.conjExponent, le_div_iff₀ (by linarith)]
      linarith
    have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal P' := by
      simpa using ENNReal.ofReal_le_ofReal hP'2
    obtain ⟨Y, hY, hcore⟩ := core_ge_two h hq2 ENNReal.ofReal_lt_top
    have htr : (ENNReal.ofReal P').toReal = P' := ENNReal.toReal_ofReal (by linarith)
    refine ⟨ENNReal.ofReal Y, ENNReal.ofReal_ne_top, fun r m _ b =>
      multBound_of_core m hp0 hp.ne hY b fun c => ?_⟩
    refine dual_step m hconj hY (Eb m b) (fun c' => ?_) c
    have h' := hcore r m b c'
    rwa [htr] at h'

end CharacterBasisGroups
