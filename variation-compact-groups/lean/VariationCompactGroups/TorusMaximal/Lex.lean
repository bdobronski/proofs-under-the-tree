import Batteries.Tactic.OpenPrivate
import VariationCompactGroups.TorusMaximal.Definitions

/-!
# Transference from the circle to the lexicographic order on `ℤ^n`

Lemma 2.2 of `maximal-inequality` (`lem:lex`) and the part `n ≥ 1` of Lemma 2.1 of
`variation-bounds` (`lem:varlex`) have the same proof: a polynomial on `𝕋^n` is restricted to the
lines `s ↦ θ + s v`, `v = lexVec K n`, on which the lexicographic order of the spectrum becomes the
order of the integers. The proof uses only three properties of the functional "size of the sequence
of partial sums", collected in the structure `SeqFun`; the supremum of moduli (`supFun`, here) and
the `r`-variation (`TorusVariation.varFun`) have them.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusMaximal

open TorusBasis

open private line continuous_line charN_line norm_charN_apply
  integral_fourier_mul_conj from VariationCompactGroups.TorusBasis.CharacterBasis

/-- A functional on complex sequences indexed by a linearly ordered set. -/
structure SeqFun where
  /-- The value of the functional on the sequence `z`. -/
  Q : ∀ (I : Type) [LinearOrder I], (I → ℂ) → ℝ≥0∞
  /-- Resampling a sequence by a monotone map does not increase the value. -/
  comp_le : ∀ (I J : Type) [LinearOrder I] [LinearOrder J] (φ : I → J), Monotone φ →
    ∀ z : J → ℂ, Q I (fun i => z (φ i)) ≤ Q J z
  /-- Multiplication by a constant of modulus `1` does not change the value. -/
  unimod : ∀ (I : Type) [LinearOrder I] (z : I → ℂ) (c : ℂ), ‖c‖ = 1 →
    Q I (fun i => c * z i) = Q I z
  /-- Measurability for a countable index set. -/
  meas : ∀ (I Ω : Type) [LinearOrder I] [Countable I] [MeasurableSpace Ω] (z : Ω → I → ℂ),
    (∀ i, Measurable fun ω => z ω i) → Measurable fun ω => Q I (z ω)

/-- The supremum of moduli. -/
def supFun : SeqFun where
  Q I _ z := ⨆ i, ‖z i‖ₑ
  comp_le _ _ _ _ φ _ z := iSup_le fun i => le_iSup (fun j => ‖z j‖ₑ) (φ i)
  unimod _ _ z c hc := by
    refine iSup_congr fun i => ?_
    rw [eNorm_mul, ← ofReal_norm c, hc, ENNReal.ofReal_one, one_mul]
  meas _ _ _ _ _ _ hz := .iSup fun i => (hz i).eNorm

/-- The estimate on the circle for symmetric partial sums, to the power `P` (`K` is the `P`-th power
of the constant), for continuous functions. -/
def SeqFun.CircBound (F : SeqFun) (P : ℝ) (K : ℝ≥0∞) : Prop :=
  ∀ f : C(UnitAddCircle, ℂ),
    ∫⁻ x, F.Q ℕ (fun n => circleSum f n x) ^ P ∂AddCircle.haarAddCircle ≤
      K * ∫⁻ x, ‖f x‖ₑ ^ P ∂AddCircle.haarAddCircle

private lemma norm_fourier_apply (k : ℤ) (x : UnitAddCircle) : ‖AddCircle.fourier k x‖ = 1 := by
  rw [AddCircle.fourier_apply, Circle.norm_coe]

/-- Fourier coefficients of a polynomial with (possibly repeated) frequencies `m i`. -/
private lemma fourierCoeff_sum {ι : Type*} (S : Finset ι) (m : ι → ℤ) (c : ι → ℂ) (k : ℤ) :
    AddCircle.fourierCoeff (fun x : UnitAddCircle => ∑ i ∈ S, c i * AddCircle.fourier (m i) x) k =
      ∑ i ∈ S with m i = k, c i := by
  have e : ∀ x : UnitAddCircle, AddCircle.fourier (-k) x •
      (∑ i ∈ S, c i * AddCircle.fourier (m i) x) =
      ∑ i ∈ S, c i * (AddCircle.fourier (m i) x * conj (AddCircle.fourier k x)) := by
    intro x
    rw [smul_eq_mul, Finset.mul_sum, AddCircle.fourier_neg]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi : ∀ i, Integrable (fun x : UnitAddCircle =>
      c i * (AddCircle.fourier (m i) x * conj (AddCircle.fourier k x)))
      AddCircle.haarAddCircle := fun i =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [AddCircle.fourierCoeff]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul, integral_fourier_mul_conj, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter]

/-- A symmetric sum of a polynomial with positive frequencies is an initial sum. -/
private lemma circleSum_sum {ι : Type*} (S : Finset ι) (m : ι → ℤ) (c : ι → ℂ)
    (hm : ∀ i ∈ S, 0 < m i) (n : ℕ) (x : UnitAddCircle) :
    circleSum (fun x => ∑ i ∈ S, c i * AddCircle.fourier (m i) x) n x =
      ∑ i ∈ S with m i ≤ n, c i * AddCircle.fourier (m i) x := by
  simp only [circleSum, fourierCoeff_sum, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h0 := hm i hi
  rw [Finset.sum_ite_eq]
  by_cases h : m i ≤ n
  · rw [ite_eq_left h, ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, h⟩)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (Finset.mem_Icc.mp h').2]

/-- **Initial sums on the circle.** Modulation moves the spectrum to the positive integers, where
symmetric sums are initial sums; the empty initial sum corresponds to `n = 0`. -/
theorem SeqFun.CircBound.sum {F : SeqFun} {P : ℝ} {K : ℝ≥0∞} (hF : F.CircBound P K) (hP : 0 ≤ P)
    {ι : Type*} (S : Finset ι) (m : ι → ℤ) (c : ι → ℂ) :
    ∫⁻ x : UnitAddCircle, F.Q ℤ (fun j => ∑ i ∈ S with m i ≤ j, c i * AddCircle.fourier (m i) x) ^ P
        ∂AddCircle.haarAddCircle ≤
      K * ∫⁻ x : UnitAddCircle, ‖∑ i ∈ S, c i * AddCircle.fourier (m i) x‖ₑ ^ P
        ∂AddCircle.haarAddCircle := by
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ i ∈ S, 0 < m i + M := by
    refine ⟨(S.sup fun i => (m i).natAbs : ℕ) + 1, fun i hi => ?_⟩
    have h : (m i).natAbs ≤ S.sup fun i => (m i).natAbs :=
      Finset.le_sup (f := fun i => (m i).natAbs) hi
    omega
  let g : C(UnitAddCircle, ℂ) := ⟨fun x => ∑ i ∈ S, c i * AddCircle.fourier (m i + M) x, by fun_prop⟩
  have hadd : ∀ i (x : UnitAddCircle), AddCircle.fourier (m i + M) x =
      AddCircle.fourier M x * AddCircle.fourier (m i) x := fun i x => by
    rw [AddCircle.fourier_add, mul_comm]
  have h1 : ∀ x : UnitAddCircle, F.Q ℤ (fun j => ∑ i ∈ S with m i ≤ j,
      c i * AddCircle.fourier (m i) x) ≤ F.Q ℕ (fun n => circleSum g n x) := by
    intro x
    rw [← F.unimod ℤ _ (AddCircle.fourier M x) (norm_fourier_apply M x)]
    have hφ : Monotone fun j : ℤ => (j + M).toNat := fun a b h => by
      simp only
      omega
    refine le_trans (le_of_eq ?_) (F.comp_le ℤ ℕ (fun j => (j + M).toNat) hφ
      fun n => circleSum g n x)
    congr 1
    funext j
    have h2 := circleSum_sum S (fun i => m i + M) c hM (j + M).toNat x
    refine Eq.trans ?_ h2.symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr (Finset.filter_congr fun i hi => ?_) fun i _ => ?_
    · have := hM i hi
      omega
    · simp only [hadd]
      ring
  have h3 : ∀ x : UnitAddCircle, ‖g x‖ₑ = ‖∑ i ∈ S, c i * AddCircle.fourier (m i) x‖ₑ := by
    intro x
    have h4 : g x = AddCircle.fourier M x * ∑ i ∈ S, c i * AddCircle.fourier (m i) x := by
      change ∑ i ∈ S, c i * AddCircle.fourier (m i + M) x = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hadd]; ring
    rw [h4, eNorm_mul, ← ofReal_norm (AddCircle.fourier M x), norm_fourier_apply,
      ENNReal.ofReal_one, one_mul]
  refine (lintegral_mono fun x => ENNReal.rpow_le_rpow (h1 x) hP).trans ((hF g).trans ?_)
  simp only [h3, le_refl]

/-! ## The lexicographic order on `ℤ^n` -/

/-- The initial sum `T_{y ≤_lex w} g` of the polynomial `g = ∑_{y ∈ S} a_y χ_y`. -/
def lexSum {n : ℕ} (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (w : Lex (Fin n → ℤ))
    (θ : Fin n → UnitAddCircle) : ℂ := ∑ y ∈ S with toLex y ≤ w, a y * charN y θ

instance {n : ℕ} : Countable (Lex (Fin n → ℤ)) := inferInstanceAs (Countable (Fin n → ℤ))

theorem continuous_lexSum {n : ℕ} (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ)
    (w : Lex (Fin n → ℤ)) : Continuous (lexSum S a w) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (charN y).continuous

/-- Fubini and invariance of Haar measure for measurable functions with values in `[0, ∞]`. -/
theorem lintegral_eq_lintegral_line {n : ℕ} (v : Fin n → ℤ)
    {G : (Fin n → UnitAddCircle) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ θ, G θ ∂haarN n =
      ∫⁻ θ, ∫⁻ s, G (line v θ s) ∂AddCircle.haarAddCircle ∂haarN n := by
  have : (haarN n).IsAddRightInvariant := by unfold haarN; infer_instance
  rw [lintegral_lintegral_swap (f := fun θ s => G (line v θ s)) (hG.comp (continuous_line v).measurable).aemeasurable]
  simp only [line, lintegral_add_right_eq_self, lintegral_const, measure_univ, mul_one]

/-- **Lemma 2.2 of `maximal-inequality`** (transference to the lexicographic order): an estimate on the circle
transfers to polynomials on `𝕋^n` with the same constant. -/
theorem SeqFun.CircBound.lex {F : SeqFun} {P : ℝ} {K : ℝ≥0∞} (hF : F.CircBound P K) (hP : 0 ≤ P)
    {n : ℕ} (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    ∫⁻ θ, F.Q (Lex (Fin n → ℤ)) (fun w => lexSum S a w θ) ^ P ∂haarN n ≤
      K * ∫⁻ θ, ‖∑ y ∈ S, a y * charN y θ‖ₑ ^ P ∂haarN n := by
  -- `v` preserves the order on differences of points of the spectrum
  let B : ℕ := S.sup absMax
  let v : Fin n → ℤ := lexVec (2 * B) n
  have hB : ∀ y ∈ S, ∀ l, |y l| ≤ (B : ℤ) := fun y hy l => by
    have h1 : (y l).natAbs ≤ absMax y :=
      Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ l)
    have h2 : absMax y ≤ B := Finset.le_sup (f := absMax) hy
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2
  let d : (Fin n → ℤ) → ℤ := fun y => ∑ l, y l * v l
  have hord : ∀ y ∈ S, ∀ z ∈ S, (toLex y ≤ toLex z ↔ d y ≤ d z) := by
    intro y hy z hz
    have h := toLex_nonneg_iff_sum_mul_lexVec_nonneg (2 * B) (z - y) fun l => by
      have h1 := abs_le.mp (hB y hy l)
      have h2 := abs_le.mp (hB z hz l)
      rw [Pi.sub_apply, abs_le]
      push_cast
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h3 : ∑ l, (z - y) l * lexVec (2 * B) n l = d z - d y := by
      simp only [d, v, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [h3] at h
    have h' : toLex (z - y) ≥ toLex (0 : Fin n → ℤ) ↔ 0 ≤ d z - d y := h
    rw [sub_nonneg] at h'
    rw [← h', toLex_sub, toLex_zero, ge_iff_le, sub_nonneg]
  -- a monotone map `φ : Lex ℤ^n → ℤ` compatible with initial sums
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ y ∈ S, 0 < d y + D := by
    refine ⟨(S.sup fun y => (d y).natAbs) + 1, fun y hy => ?_⟩
    have h : (d y).natAbs ≤ S.sup fun y => (d y).natAbs :=
      Finset.le_sup (f := fun y => (d y).natAbs) hy
    push_cast
    omega
  let ψ : Lex (Fin n → ℤ) → ℕ := fun w => (S.filter fun y => toLex y ≤ w).sup fun y =>
    (d y + D).toNat
  let φ : Lex (Fin n → ℤ) → ℤ := fun w => (ψ w : ℤ) - D
  have hφ : Monotone φ := fun w w' h => by
    have h1 : ψ w ≤ ψ w' := Finset.sup_mono fun y hy => by
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.trans h⟩
    simp only [φ]
    omega
  have hiff : ∀ y ∈ S, ∀ w, toLex y ≤ w ↔ d y ≤ φ w := by
    intro y hy w
    have hy0 := hD y hy
    constructor
    · intro h
      have h1 : (d y + D).toNat ≤ ψ w :=
        Finset.le_sup (f := fun y => (d y + D).toNat) (Finset.mem_filter.mpr ⟨hy, h⟩)
      simp only [φ]
      omega
    · intro h
      have h1 : 0 < ψ w := by simp only [φ] at h; omega
      have hne : (S.filter fun y => toLex y ≤ w).Nonempty := by
        by_contra h2
        rw [Finset.not_nonempty_iff_eq_empty] at h2
        simp only [ψ, h2, Finset.sup_empty, bot_eq_zero', lt_self_iff_false] at h1
      obtain ⟨z, hz, hzs⟩ := Finset.exists_mem_eq_sup _ hne fun y => (d y + D).toNat
      rw [Finset.mem_filter] at hz
      have h3 : ψ w = (d z + D).toNat := hzs
      have h4 : d y ≤ d z := by simp only [φ, h3] at h; omega
      exact ((hord y hy z hz.1).mpr h4).trans hz.2
  -- on the line, the lexicographic sum is an initial sum on the circle
  have hline : ∀ (A : Finset (Fin n → ℤ)) (θ : Fin n → UnitAddCircle) (s : UnitAddCircle),
      ∑ y ∈ A, a y * charN y (line v θ s) =
        ∑ y ∈ A, (a y * charN y θ) * AddCircle.fourier (d y) s := fun A θ s =>
    Finset.sum_congr rfl fun y _ => by rw [charN_line, mul_assoc]
  have hpt : ∀ θ s, F.Q (Lex (Fin n → ℤ)) (fun w => lexSum S a w (line v θ s)) ≤
      F.Q ℤ (fun j => ∑ y ∈ S with d y ≤ j, (a y * charN y θ) * AddCircle.fourier (d y) s) := by
    intro θ s
    refine le_trans (le_of_eq ?_) (F.comp_le _ ℤ φ hφ _)
    congr 1
    funext w
    rw [lexSum, hline]
    exact Finset.sum_congr (Finset.filter_congr fun y hy => hiff y hy w) fun _ _ => rfl
  have hm1 : Measurable fun θ => F.Q (Lex (Fin n → ℤ)) (fun w => lexSum S a w θ) ^ P :=
    (F.meas _ _ _ fun w => (continuous_lexSum S a w).measurable).pow_const P
  have hm2 : Measurable fun θ : Fin n → UnitAddCircle => ‖∑ y ∈ S, a y * charN y θ‖ₑ ^ P :=
    (Continuous.measurable (continuous_finsetSum _ fun y _ =>
      continuous_const.mul (charN y).continuous)).eNorm.pow_const P
  rw [lintegral_eq_lintegral_line v hm1, lintegral_eq_lintegral_line v hm2]
  have hm3 : Measurable fun θ => ∫⁻ s, ‖∑ y ∈ S, a y * charN y (line v θ s)‖ₑ ^ P
      ∂AddCircle.haarAddCircle :=
    Measurable.lintegral_prod_right' (hm2.comp (continuous_line v).measurable)
  rw [← lintegral_const_mul _ hm3]
  refine lintegral_mono fun θ => ?_
  simp only [hline]
  exact (lintegral_mono fun s => ENNReal.rpow_le_rpow (hpt θ s) hP).trans
    (hF.sum hP S d fun y => a y * charN y θ)

end TorusMaximal
