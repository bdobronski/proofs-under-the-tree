import VariationBounds.Dirichlet
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The obstruction `r ≤ 2` in every order

`not_holds_of_le_two`, without hypotheses. The test functions are sums of the characters `χ_{e_j}` of
the coordinates, which are independent uniform variables on the circle. Instead of permuting laws, as in
the paper, the coordinates are taken in the order in which their characters occur in the given
enumeration.

`Q_n` is the square of the 2-variation of the walk `Y_0, …, Y_n`. It is superadditive, and
`α = sup E Q_n / n < ∞` if (1.1) held. The law of large numbers for independent blocks (in `L¹`) and the
central limit theorem for `Re Y_n` give a contradiction. Both limit theorems are in Mathlib. The moments
of `Y_n` are bounded by Khintchine's inequality.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace VariationBounds

open CharacterBasis MaximalInequality

/-! ## Monotonicity in `r` -/

/-- `ℓ^r ⊂ ℓ^s` for `0 < r ≤ s`. -/
theorem lr_antitone {ι : Type*} (S : Finset ι) (a : ι → ℝ≥0∞) {r s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) : (∑ i ∈ S, a i ^ s) ^ (1 / s) ≤ (∑ i ∈ S, a i ^ r) ^ (1 / r) := by
  have hs : 0 < s := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i ∈ S, a i ^ r := ⟨_, rfl⟩
  have ha : ∀ i ∈ S, a i ≤ Q ^ (1 / r) := by
    intro i hi
    have h : a i ^ r ≤ Q := by
      rw [hQ]
      exact Finset.single_le_sum (f := fun i => a i ^ r) (fun _ _ => zero_le) hi
    have h2 := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 1 / r by positivity)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one] at h2
  have h1 : ∑ i ∈ S, a i ^ s ≤ (Q ^ (1 / r)) ^ (s - r) * Q := by
    calc ∑ i ∈ S, a i ^ s = ∑ i ∈ S, a i ^ (s - r) * a i ^ r := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hr.le, sub_add_cancel]
      _ ≤ ∑ i ∈ S, (Q ^ (1 / r)) ^ (s - r) * a i ^ r :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul' (ENNReal.rpow_le_rpow (ha i hi) (by linarith)) le_rfl
      _ = _ := by rw [← Finset.mul_sum, ← hQ]
  rw [← hQ]
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans (le_of_eq ?_)
  have e : (Q ^ (1 / r)) ^ (s - r) * Q = Q ^ (s / r) := by
    nth_rewrite 2 [← ENNReal.rpow_one Q]
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _
      (mul_nonneg (by positivity) (by linarith)) zero_le_one]
    congr 1
    field_simp
    ring
  rw [e, ← ENNReal.rpow_mul]
  congr 1
  field_simp

theorem rVar_antitone {I E : Type*} [LinearOrder I] [SeminormedAddCommGroup E] {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (z : I → E) : rVar s z ≤ rVar r z :=
  rVar_le_of fun _ hu n => (lr_antitone _ _ hr hrs).trans (sum_le_rVar hr z hu n)

theorem Holds.mono_r {e : ℕ ≃ (ℕ →₀ ℤ)} {p : ℝ≥0∞} {r s : ℝ} (hp1 : 1 < p) (hp : p < ∞)
    (hr : 0 < r) (hrs : r ≤ s) (h : Holds e p r) : Holds e p s := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp.ne
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun f hf => le_trans ?_ (hC f hf)⟩
  have hm : ∀ t : ℝ, Measurable fun θ => rVar t fun N : ℕ => S e N f θ := fun t =>
    measurable_rVar t fun N => (continuous_S e N f).measurable
  rw [eLpNorm_eq_nrm hp0 hp.ne (hm s).aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne (hm r).aestronglyMeasurable]
  simp only [eNorm_eq_self]
  exact nrm_mono hP0.le (.of_forall fun θ => rVar_antitone hr hrs _)

/-! ## The walk -/

/-- The variables `Z_i(x) = e^{2πi x_i}`. -/
def zz (i : ℕ) (x : ℕ → UnitAddCircle) : ℂ := AddCircle.fourier 1 (x i)

/-- The walk `Y_i = Z_0 + … + Z_{i-1}`. -/
def walk (x : ℕ → UnitAddCircle) (i : ℕ) : ℂ := ∑ j ∈ Finset.range i, zz j x

theorem continuous_zz (i : ℕ) : Continuous (zz i) :=
  (AddCircle.fourier 1).continuous.comp (continuous_apply i)

theorem norm_zz (i : ℕ) (x : ℕ → UnitAddCircle) : ‖zz i x‖ = 1 := by
  rw [zz, AddCircle.fourier_apply, Circle.norm_coe]

theorem continuous_walk (i : ℕ) : Continuous fun x => walk x i :=
  continuous_finsetSum _ fun j _ => continuous_zz j

/-- `Q_n = V²(Y_i : 0 ≤ i ≤ n)²`. -/
def QQ (n : ℕ) (x : ℕ → UnitAddCircle) : ℝ≥0∞ :=
  (rVar 2 fun i : Fin (n + 1) => walk x i) ^ (2 : ℝ)

theorem measurable_QQ (n : ℕ) : Measurable (QQ n) := by
  have h : Measurable fun x => rVar 2 fun i : Fin (n + 1) => walk x i :=
    measurable_rVar 2 fun i => (continuous_walk i).measurable
  exact h.pow_const _

/-- The square of the 2-variation as a supremum of sums. -/
theorem rVar_rpow {I E : Type*} [LinearOrder I] [SeminormedAddCommGroup E] (z : I → E) :
    rVar 2 z ^ (2 : ℝ) = ⨆ q : {u : ℕ → I // Monotone u} × ℕ,
      ∑ i ∈ Finset.range q.2, ‖z (q.1.1 (i + 1)) - z (q.1.1 i)‖ₑ ^ (2 : ℝ) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  refine le_antisymm ?_ (iSup_le fun q => ?_)
  · have h : rVar 2 z ≤ (⨆ q : {u : ℕ → I // Monotone u} × ℕ, ∑ i ∈ Finset.range q.2,
        ‖z (q.1.1 (i + 1)) - z (q.1.1 i)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
      rVar_le_of fun u hu n => ENNReal.rpow_le_rpow
        (le_iSup (fun q : {u : ℕ → I // Monotone u} × ℕ => ∑ i ∈ Finset.range q.2,
          ‖z (q.1.1 (i + 1)) - z (q.1.1 i)‖ₑ ^ (2 : ℝ)) (⟨u, hu⟩, n)) (by norm_num)
    have h3 := ENNReal.rpow_le_rpow h h2.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel h2.ne', ENNReal.rpow_one] at h3
  · have h := ENNReal.rpow_le_rpow (sum_le_rVar h2 z q.1.2 q.2) h2.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel h2.ne', ENNReal.rpow_one] at h

/-- Superadditivity of the square of the 2-variation on consecutive segments. -/
theorem rVar_concat (z : ℕ → ℂ) (n m : ℕ) :
    (rVar 2 fun i : Fin (n + 1) => z i) ^ (2 : ℝ) +
      (rVar 2 fun i : Fin (m + 1) => z (n + i)) ^ (2 : ℝ) ≤
        (rVar 2 fun i : Fin (n + m + 1) => z i) ^ (2 : ℝ) := by
  rw [rVar_rpow, rVar_rpow]
  have : Nonempty ({u : ℕ → Fin (n + 1) // Monotone u} × ℕ) :=
    ⟨⟨⟨fun _ => 0, monotone_const⟩, 0⟩⟩
  have : Nonempty ({u : ℕ → Fin (m + 1) // Monotone u} × ℕ) :=
    ⟨⟨⟨fun _ => 0, monotone_const⟩, 0⟩⟩
  refine ENNReal.iSup_add_iSup_le fun q₁ q₂ => ?_
  obtain ⟨⟨u₁, h₁⟩, N₁⟩ := q₁
  obtain ⟨⟨u₂, h₂⟩, N₂⟩ := q₂
  simp only
  let w : ℕ → Fin (n + m + 1) := fun k =>
    if h : k ≤ N₁ then ⟨u₁ k, by omega⟩ else ⟨n + u₂ (k - (N₁ + 1)), by omega⟩
  have hw : Monotone w := by
    intro a b hab
    simp only [w]
    split_ifs with ha hb hb
    · exact h₁ hab
    · rw [Fin.mk_le_mk]
      omega
    · omega
    · rw [Fin.mk_le_mk]
      have := Fin.le_def.mp (h₂ (show a - (N₁ + 1) ≤ b - (N₁ + 1) by omega))
      omega
  have h := ENNReal.rpow_le_rpow (sum_le_rVar (by norm_num : (0 : ℝ) < 2)
    (fun i : Fin (n + m + 1) => z i) hw (N₁ + 1 + N₂)) (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h
  refine le_trans ?_ h
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  refine add_le_add (le_trans (le_of_eq ?_) le_self_add) (le_of_eq ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [w, dite_eq_left (show i ≤ N₁ by omega), dite_eq_left (show i + 1 ≤ N₁ by omega)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, dite_eq_right (show ¬ N₁ + 1 + i ≤ N₁ by omega),
      dite_eq_right (show ¬ N₁ + 1 + i + 1 ≤ N₁ by omega),
      show N₁ + 1 + i - (N₁ + 1) = i by omega, show N₁ + 1 + i + 1 - (N₁ + 1) = i + 1 by omega]

/-- Shift of the coordinates. -/
def shiftBy (k : ℕ) (x : ℕ → UnitAddCircle) : ℕ → UnitAddCircle := fun i => x (k + i)

theorem walk_shift (k i : ℕ) (x : ℕ → UnitAddCircle) :
    walk x (k + i) = walk x k + walk (shiftBy k x) i := by
  rw [walk, Finset.sum_range_add]
  rfl

theorem rVar_const_add {I : Type*} [Preorder I] (r : ℝ) (c : ℂ) (z : I → ℂ) :
    rVar r (fun i => c + z i) = rVar r z := by
  simp only [rVar, add_sub_add_left_eq_sub]

/-- `Q_{ml} ≥ ∑_{i<m} Q_l ∘ (shift by il)`. -/
theorem sum_QQ_le (l : ℕ) (x : ℕ → UnitAddCircle) : ∀ m : ℕ,
    ∑ i ∈ Finset.range m, QQ l (shiftBy (i * l) x) ≤ QQ (m * l) x
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ]
    refine (add_le_add (sum_QQ_le l x m) le_rfl).trans ?_
    have h := rVar_concat (walk x) (m * l) l
    simp only [walk_shift, rVar_const_add] at h
    rw [add_mul, one_mul]
    exact h

/-- `Q_n ≥ |Y_n|²`. -/
theorem sq_walk_le (n : ℕ) (x : ℕ → UnitAddCircle) : ‖walk x n‖ₑ ^ (2 : ℝ) ≤ QQ n x := by
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have h := enorm_sub_le_rVar (by norm_num : (0 : ℝ) < 2) (fun i : Fin (n + 1) => walk x i)
    (Fin.zero_le (Fin.last n))
  simpa [walk] using h

theorem QQ_le (n : ℕ) (x : ℕ → UnitAddCircle) : QQ n x ≤ ENNReal.ofReal ((2 * n * (n + 1)) ^ 2) := by
  have h1 : rVar 1 (fun i : Fin (n + 1) => walk x i) ≤ ENNReal.ofReal (2 * n * (n + 1)) := by
    refine (rVar_le_two_mul le_rfl _).trans ?_
    simp only [ENNReal.rpow_one, div_one]
    have h2 : ∀ i : Fin (n + 1), ‖walk x i‖ₑ ≤ ENNReal.ofReal n := by
      intro i
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans ?_)
      simp only [norm_zz, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => h2 i)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have h3 := (rVar_antitone one_pos one_le_two (fun i : Fin (n + 1) => walk x i)).trans h1
  refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two]

/-! ## Distributions -/

theorem measurePreserving_inj {f : ℕ → ℕ} (hf : Function.Injective f) :
    MeasurePreserving (fun (x : ℕ → UnitAddCircle) i => x (f i)) haarInf haarInf :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => (AddCircle.haarAddCircle : Measure UnitAddCircle)) hf⟩

theorem measurePreserving_shiftBy (k : ℕ) : MeasurePreserving (shiftBy k) haarInf haarInf :=
  measurePreserving_inj (f := fun i => k + i) fun _ _ h => Nat.add_left_cancel h

theorem iIndepFun_coord : iIndepFun (fun (i : ℕ) (x : ℕ → UnitAddCircle) => x i) haarInf :=
  iIndepFun_infinitePi (P := fun _ : ℕ => (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (X := fun _ x => x) fun _ => measurable_id

/-! ## Linear growth is impossible -/

/-- `Q_n` as a real variable. -/
def qr (n : ℕ) (x : ℕ → UnitAddCircle) : ℝ := (QQ n x).toReal

theorem QQ_ne_top (n : ℕ) (x : ℕ → UnitAddCircle) : QQ n x ≠ ∞ :=
  ((QQ_le n x).trans_lt ENNReal.ofReal_lt_top).ne

theorem measurable_qr (n : ℕ) : Measurable (qr n) := (measurable_QQ n).ennreal_toReal

theorem qr_nonneg (n : ℕ) (x : ℕ → UnitAddCircle) : 0 ≤ qr n x := ENNReal.toReal_nonneg

theorem memLp_qr (n : ℕ) (p : ℝ≥0∞) : MemLp (qr n) p haarInf := by
  refine MemLp.of_bound (measurable_qr n).aestronglyMeasurable ((2 * n * (n + 1) : ℝ) ^ 2)
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (qr_nonneg n x)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (QQ_le n x)

theorem sum_qr_le (l m : ℕ) (x : ℕ → UnitAddCircle) :
    ∑ i ∈ Finset.range m, qr l (shiftBy (i * l) x) ≤ qr (m * l) x := by
  simp only [qr]
  rw [← ENNReal.toReal_sum fun i _ => QQ_ne_top l _]
  exact ENNReal.toReal_mono (QQ_ne_top _ x) (sum_QQ_le l x m)

theorem sq_re_le_qr (n : ℕ) (x : ℕ → UnitAddCircle) : (walk x n).re ^ 2 ≤ qr n x := by
  have h := ENNReal.toReal_mono (QQ_ne_top n x) (sq_walk_le n x)
  rw [← ENNReal.toReal_rpow, toReal_eNorm, Real.rpow_two] at h
  refine le_trans ?_ h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- The blocks `Q_l` on disjoint segments are pairwise independent. -/
theorem indep_blocks {l : ℕ} : Pairwise (Function.onFun (fun f g => IndepFun f g haarInf)
    fun (i : ℕ) x => qr l (shiftBy (i * l) x)) := by
  classical
  intro i j hij
  -- `Q_l(shift_{il} x)` depends only on the coordinates `il, …, il + l - 1`
  let I : ℕ → Finset ℕ := fun i => (Finset.range l).image fun k => i * l + k
  have hdisj : Disjoint (I i) (I j) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k', hk', h⟩ := Finset.mem_image.mp hb
    rw [Finset.mem_range] at hk hk'
    apply hij
    have h1 : (i * l + k) / l = i := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]
    have h2 : (j * l + k') / l = j := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk', add_zero]
    rw [← h1, ← h2, h]
  have h := iIndepFun_coord.indepFun_finset (I i) (I j) hdisj fun k => measurable_pi_apply k
  let ext : (i : ℕ) → (I i → UnitAddCircle) → ℕ → UnitAddCircle := fun i y k =>
    if hk : k < l then y ⟨i * l + k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩ else 0
  have hext : ∀ i, Measurable (ext i) := fun i => Measurable.of_eval fun k => by
    simp only [ext]
    split_ifs
    exacts [measurable_pi_apply _, measurable_const]
  have hQ : ∀ i x, qr l (shiftBy (i * l) x) = qr l (ext i fun k : I i => x k) := by
    intro i x
    simp only [qr, QQ]
    congr 3
    funext a
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < l := by
      have := Finset.mem_range.mp hk
      omega
    simp only [zz, shiftBy, ext, hk', dite_true]
  have h2 := h.comp ((measurable_qr l).comp (hext i)) ((measurable_qr l).comp (hext j))
  change IndepFun (fun x => qr l (shiftBy (i * l) x)) (fun x => qr l (shiftBy (j * l) x)) haarInf
  simp only [hQ]
  exact h2

/-- The real parts `Re Z_i`: independent, identically distributed, centered, variance `1/2`. -/
theorem integral_re_zz : ∫ x, (zz 0 x).re ∂haarInf = 0 := by
  have h1 : ∫ x, zz 0 x ∂haarInf = 0 := by
    have h := integral_charInf_mul_conj (Finsupp.single 0 1) 0
    have hne : ¬ (Finsupp.single 0 1 : ℕ →₀ ℤ) = 0 := by simp
    rw [ite_eq_right hne] at h
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) h
    simp only [charInf_single]
    simp [zz, charInf]
  have hi : Integrable (zz 0) haarInf :=
    (continuous_zz 0).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 := Complex.reCLM.integral_comp_comm hi
  rw [h1, map_zero] at h2
  exact h2

theorem integral_sq_re_zz : ∫ x, (zz 0 x).re ^ 2 ∂haarInf = 1 / 2 := by
  -- `(Re z)² = (1 + Re z²)/2` for `|z| = 1`, and `∫ z² = 0`
  have h1 : ∫ x, zz 0 x ^ 2 ∂haarInf = 0 := by
    have h := integral_charInf_mul_conj (Finsupp.single 0 2) 0
    have hne : ¬ (Finsupp.single 0 2 : ℕ →₀ ℤ) = 0 := by simp
    rw [ite_eq_right hne] at h
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) h
    simp only [charInf_single, zz]
    have e : AddCircle.fourier (2 : ℤ) (x 0) = AddCircle.fourier (1 : ℤ) (x 0) ^ 2 := by
      rw [show (2 : ℤ) = 1 + 1 by norm_num, AddCircle.fourier_add, sq]
    rw [e]
    simp [charInf]
  have hi : Integrable (fun x => zz 0 x ^ 2) haarInf :=
    ((continuous_zz 0).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 := Complex.reCLM.integral_comp_comm hi
  rw [h1, map_zero] at h2
  have e : ∀ x, (zz 0 x).re ^ 2 = 1 / 2 + 1 / 2 * Complex.reCLM (zz 0 x ^ 2) := by
    intro x
    have h3 : (zz 0 x).re ^ 2 + (zz 0 x).im ^ 2 = 1 := by
      have h4 := Complex.sq_norm (zz 0 x)
      rw [norm_zz, Complex.normSq_apply] at h4
      nlinarith
    have h5 : Complex.reCLM (zz 0 x ^ 2) = (zz 0 x).re ^ 2 - (zz 0 x).im ^ 2 := by
      rw [Complex.reCLM_apply, sq, Complex.mul_re]
      ring
    rw [h5]
    linarith
  simp only [e]
  rw [integral_add (integrable_const _) ((Complex.reCLM.integrable_comp hi).const_mul _),
    integral_const_mul, h2]
  simp

theorem memLp_re_zz (p : ℝ≥0∞) (i : ℕ) : MemLp (fun x => (zz i x).re) p haarInf :=
  MemLp.of_bound (Complex.continuous_re.comp (continuous_zz i)).aestronglyMeasurable 1
    (.of_forall fun x => (Complex.abs_re_le_norm _).trans (norm_zz i x).le)

/-- **CLT**: `liminf_n P(|Re Y_n|/√n > a) ≥ P(|G| > a) > 0`, `G ~ N(0, 1/2)`. -/
theorem exists_clt_lower (a : ℝ) : ∃ δ : ℝ≥0∞, 0 < δ ∧
    δ ≤ liminf (fun n : ℕ => haarInf {x | a < |(√(n : ℝ))⁻¹ * (walk x n).re|}) atTop := by
  let X : ℕ → (ℕ → UnitAddCircle) → ℝ := fun i x => (zz i x).re
  have hXm : ∀ i, Measurable (X i) := fun i =>
    (Complex.continuous_re.comp (continuous_zz i)).measurable
  have hind : iIndepFun X haarInf := iIndepFun_coord.comp
    (fun _ y => (AddCircle.fourier 1 y).re) fun _ =>
      (Complex.continuous_re.comp (AddCircle.fourier 1).continuous).measurable
  have hid : ∀ i, IdentDistrib (X i) (X 0) haarInf haarInf := by
    intro i
    have h := measurePreserving_shiftBy i
    refine ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, ?_⟩
    have e : X i = X 0 ∘ shiftBy i := rfl
    rw [e, ← Measure.map_map (hXm 0) h.measurable, h.map_eq]
  have hmean : ∫ x, X 0 x ∂haarInf = 0 := integral_re_zz
  have hvar : Var[X 0; haarInf] = 1 / 2 := by
    rw [variance_of_integral_eq_zero (hXm 0).aemeasurable hmean]
    exact integral_sq_re_zz
  let v : ℝ≥0 := Var[X 0; haarInf].toNNReal
  have hv : v ≠ 0 := by
    simp only [v, hvar]
    norm_num
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY (memLp_re_zz 2 0) hind hid
  let G : Set ℝ := {y | a < |y|}
  have hG : IsOpen G := isOpen_lt continuous_const continuous_abs
  refine ⟨gaussianReal 0 v G, ?_, ?_⟩
  · -- positive Gaussian measure of a set containing a half-line
    rw [pos_iff_ne_zero]
    intro h0
    have h1 : volume G = 0 := by
      have hac : (volume : Measure ℝ) ≪ gaussianReal 0 v := by
        rw [gaussianReal_of_var_ne_zero 0 hv]
        exact withDensity_absolutelyContinuous' (measurable_gaussianPDF 0 v).aemeasurable
          (.of_forall fun y => (gaussianPDF_pos 0 hv y).ne')
      exact hac h0
    have h2 : Set.Ioi |a| ⊆ G := fun y hy =>
      (le_abs_self a).trans_lt (lt_of_lt_of_le hy (le_abs_self y))
    have h3 := measure_mono_null h2 h1
    rw [Real.volume_Ioi] at h3
    exact ENNReal.top_ne_zero h3
  · have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt.tendsto hG
    have e1 : ((Measure.map (id : ℝ → ℝ) (gaussianReal 0 v)).toProbabilityMeasure : Measure ℝ) G =
        gaussianReal 0 v G := by simp
    rw [e1] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    funext n
    have hm : Measurable fun x => (√(n : ℝ))⁻¹ *
        (∑ k ∈ Finset.range n, X k x - n * ∫ x, X 0 x ∂haarInf) :=
      ((Finset.measurable_fun_sum _ fun k _ => hXm k).sub measurable_const).const_mul _
    change (Measure.map (fun x => (√(n : ℝ))⁻¹ *
      (∑ k ∈ Finset.range n, X k x - n * ∫ x, X 0 x ∂haarInf)) haarInf) G = _
    rw [Measure.map_apply hm hG.measurableSet]
    congr 1
    ext x
    have e2 : ∑ k ∈ Finset.range n, X k x = (walk x n).re := by
      rw [walk, Complex.re_sum]
    simp only [Set.mem_preimage, G, Set.mem_ofPred_eq, hmean, mul_zero, sub_zero, e2]

/-- **No linear growth**: `E Q_n ≤ C n` for all `n` is impossible. -/
theorem no_linear_bound {C : ℝ} (hC : ∀ n : ℕ, ∫ x, qr n x ∂haarInf ≤ C * n) : False := by
  -- `α = sup_{n ≥ 1} E Q_n / n`
  let B : Set ℝ := {b | ∃ n : ℕ, 1 ≤ n ∧ b = (∫ x, qr n x ∂haarInf) / n}
  have hBne : B.Nonempty := ⟨_, 1, le_rfl, rfl⟩
  have hBb : BddAbove B := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn0]
    exact hC n
  obtain ⟨α, hα⟩ : ∃ α, α = sSup B := ⟨_, rfl⟩
  have hle : ∀ n : ℕ, 1 ≤ n → (∫ x, qr n x ∂haarInf) / n ≤ α := fun n hn =>
    hα ▸ le_csSup hBb ⟨n, hn, rfl⟩
  have hα0 : 0 ≤ α := le_trans
    (div_nonneg (integral_nonneg fun x => qr_nonneg 1 x) (Nat.cast_nonneg _)) (hle 1 le_rfl)
  obtain ⟨δ, hδ0, hδ⟩ := exists_clt_lower √(α + 1)
  have hδ1 : δ ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (hδ.trans ?_)
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans prob_le_one
  obtain ⟨η, hη⟩ : ∃ η, η = δ.toReal := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ ENNReal.toReal_pos hδ0.ne' hδ1
  -- a block length `l` close to the supremum
  obtain ⟨_, ⟨l, hl, rfl⟩, hlα⟩ := exists_lt_of_lt_csSup hBne
    (show sSup B - η / 4 < sSup B by linarith)
  rw [← hα] at hlα
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨β, hβ⟩ : ∃ β, β = (∫ x, qr l x ∂haarInf) / l := ⟨_, rfl⟩
  rw [← hβ] at hlα
  have hβα : β ≤ α := hβ ▸ hle l hl
  -- averages over blocks
  let A : ℕ → (ℕ → UnitAddCircle) → ℝ := fun m x =>
    (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, qr l (shiftBy (i * l) x)
  have hblock : ∀ i : ℕ, MeasurePreserving (shiftBy (i * l)) haarInf haarInf := fun i =>
    measurePreserving_shiftBy _
  have hid : ∀ i : ℕ, IdentDistrib (fun x => qr l (shiftBy (i * l) x))
      (fun x => qr l (shiftBy (0 * l) x)) haarInf haarInf := by
    have key : ∀ i : ℕ, Measure.map (fun x => qr l (shiftBy (i * l) x)) haarInf =
        Measure.map (qr l) haarInf := fun i => by
      have e : (fun x => qr l (shiftBy (i * l) x)) = qr l ∘ shiftBy (i * l) := rfl
      rw [e, ← Measure.map_map (measurable_qr l) (hblock i).measurable, (hblock i).map_eq]
    exact fun i => ⟨((measurable_qr l).comp (hblock i).measurable).aemeasurable,
      ((measurable_qr l).comp (hblock 0).measurable).aemeasurable, by rw [key, key]⟩
  have hmean : ∫ x, qr l (shiftBy (0 * l) x) ∂haarInf = β * l := by
    rw [hβ, div_mul_cancel₀ _ hl0.ne']
    have h := integral_map (μ := haarInf) (hblock 0).measurable.aemeasurable
      (f := qr l) (measurable_qr l).aestronglyMeasurable
    rw [(hblock 0).map_eq] at h
    exact h.symm
  have hlln := strong_law_Lp (μ := haarInf) (le_refl (1 : ℝ≥0∞)) ENNReal.one_ne_top
    (fun (i : ℕ) x => qr l (shiftBy (i * l) x))
    ((memLp_qr l 1).comp_measurePreserving (hblock 0)) indep_blocks hid
  simp only [smul_eq_mul, hmean] at hlln
  -- `ε_m = E |A_m - β l| → 0`
  have hAL : ∀ m, MemLp (A m) 1 haarInf := fun m =>
    (memLp_finsetSum _ fun i _ => (memLp_qr l 1).comp_measurePreserving (hblock i)).const_mul _
  have hAi : ∀ m, Integrable (fun x => A m x - β * l) haarInf := fun m =>
    ((hAL m).integrable le_rfl).sub (integrable_const _)
  have hε : Tendsto (fun m => ∫ x, |A m x - β * l| ∂haarInf) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlln
    rw [ENNReal.toReal_zero] at h
    refine h.congr fun m => ?_
    have h1 := integral_norm_eq_lintegral_eNorm (hAi m).aestronglyMeasurable
    simp only [Function.comp]
    rw [eLpNorm_one_eq_lintegral_eNorm (hAi m).aestronglyMeasurable, ← h1]
    rfl
  -- the event from the CLT along `n = m l`
  let T : ℕ → Set (ℕ → UnitAddCircle) := fun m =>
    {x | √(α + 1) < |(√((m * l : ℕ) : ℝ))⁻¹ * (walk x (m * l)).re|}
  have hTm : ∀ m, MeasurableSet (T m) := fun m =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((Complex.continuous_re.comp (continuous_walk _)).measurable).const_mul _))
  have hsub : Tendsto (fun m : ℕ => m * l) atTop atTop :=
    tendsto_id.atTop_mul_const' (by omega)
  have hTev : ∀ᶠ m in atTop, η / 2 < (haarInf (T m)).toReal := by
    have h1 : ENNReal.ofReal (η / 2) < δ := by
      rw [← ENNReal.ofReal_toReal hδ1, ← hη]
      exact (ENNReal.ofReal_lt_ofReal_iff hη0).mpr (by linarith)
    have h2 := eventually_lt_of_lt_liminf (h1.trans_le hδ) (by isBoundedDefault)
    filter_upwards [hsub.eventually h2] with m hm
    rw [← ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)]
    exact hm
  -- main inequality
  have hmain : ∀ m : ℕ, 1 ≤ m → β + (haarInf (T m)).toReal ≤
      α + 2 * ((∫ x, |A m x - β * l| ∂haarInf) / l) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hml : (0 : ℝ) < (m * l : ℕ) := by push_cast; positivity
    -- pointwise: `Q_{ml}/(ml) ≥ β + 1_T - 2|A - βl|/l`
    have hpt : ∀ x, β + (T m).indicator (fun _ => (1 : ℝ)) x - 2 * (|A m x - β * l| / l) ≤
        qr (m * l) x / (m * l : ℕ) := by
      intro x
      have h1 : A m x / l ≤ qr (m * l) x / (m * l : ℕ) := by
        rw [div_le_div_iff₀ hl0 hml]
        have h2 := sum_qr_le l m x
        have e : A m x * (m * l : ℕ) = (∑ i ∈ Finset.range m, qr l (shiftBy (i * l) x)) * l := by
          simp only [A]
          push_cast
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right h2 hl0.le
      have h3 : β - |A m x - β * l| / l ≤ A m x / l := by
        have h4 := neg_abs_le (A m x - β * l)
        have e : β - |A m x - β * l| / l = (β * l - |A m x - β * l|) / l := by field_simp
        rw [e]
        exact div_le_div_of_nonneg_right (by linarith) hl0.le
      have h5 : 0 ≤ |A m x - β * l| / l := by positivity
      by_cases hx : x ∈ T m
      · rw [Set.indicator_of_mem hx]
        have h6 : α + 1 ≤ qr (m * l) x / (m * l : ℕ) := by
          have h7 : √(α + 1) < |(√((m * l : ℕ) : ℝ))⁻¹ * (walk x (m * l)).re| := hx
          have h8 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h7.le 2
          rw [Real.sq_sqrt (by linarith), sq_abs, mul_pow, inv_pow,
            Real.sq_sqrt hml.le] at h8
          rw [div_eq_inv_mul]
          exact h8.trans (mul_le_mul_of_nonneg_left (sq_re_le_qr _ x) (by positivity))
        linarith
      · rw [Set.indicator_of_notMem hx]
        linarith
    have hi1 : Integrable ((T m).indicator fun _ => (1 : ℝ)) haarInf :=
      (integrable_const _).indicator (hTm m)
    have hi2 : Integrable (fun x => 2 * (|A m x - β * l| / l)) haarInf :=
      ((hAi m).abs.div_const _).const_mul _
    have hi3 : Integrable (fun x => qr (m * l) x / (m * l : ℕ)) haarInf :=
      ((memLp_qr _ 1).integrable le_rfl).div_const _
    have hi12 : Integrable (fun x => β + (T m).indicator (fun _ => (1 : ℝ)) x) haarInf :=
      (integrable_const β).add hi1
    have h := integral_mono (hi12.sub hi2) hi3 hpt
    have e1 : ∫ x, (β + (T m).indicator (fun _ => (1 : ℝ)) x - 2 * (|A m x - β * l| / l))
        ∂haarInf = β + (haarInf (T m)).toReal - 2 * ((∫ x, |A m x - β * l| ∂haarInf) / l) := by
      rw [integral_sub hi12 hi2,
        integral_add (integrable_const β) hi1, integral_const_mul, integral_div,
        integral_indicator_const _ (hTm m)]
      simp [Measure.real]
    simp only [Pi.sub_apply] at h
    rw [e1, integral_div] at h
    have h9 := hle (m * l) (Nat.mul_pos (by omega) (by omega))
    linarith
  -- `m → ∞`
  have hεev : ∀ᶠ m in atTop, (∫ x, |A m x - β * l| ∂haarInf) / l < η / 16 := by
    have h := hε.div_const (l : ℝ)
    rw [zero_div] at h
    exact h.eventually_lt_const (by linarith)
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := ((hTev.and hεev).and (eventually_ge_atTop 1)).exists
  have h4 := hmain m h3
  linarith

/-! ## Moments of the sum of the characters of the coordinates -/

/-- `∫ |Y_n|^P ≤ A n^{P/2}`, from Khintchine: a sign change of `Z_i` is a shift of `x_i` by `1/2`. -/
theorem moment_walk {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
    ∫⁻ x, ‖walk x n‖ₑ ^ p.toReal ∂haarInf ≤ ENNReal.ofReal (A * (n : ℝ) ^ (p.toReal / 2)) := by
  classical
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp.ne
  obtain ⟨A, -, hK⟩ := khin hP0
  refine ⟨max A 0, le_max_right _ _, fun n => ?_⟩
  -- the sum with signs
  let w : Finset ℕ → (ℕ → UnitAddCircle) → ℂ := fun t x =>
    ∑ j ∈ Finset.range n, if j ∈ t then zz j x else -zz j x
  have hwc : ∀ t, Continuous (w t) := fun t => continuous_finsetSum _ fun j _ => by
    split_ifs
    exacts [continuous_zz j, (continuous_zz j).neg]
  have hhalf : ∀ y : UnitAddCircle,
      AddCircle.fourier 1 (((1 / 2 : ℝ) : UnitAddCircle) + y) = -AddCircle.fourier 1 y := by
    intro y
    have h1 : AddCircle.fourier 1 ((1 / 2 : ℝ) : UnitAddCircle) = (-1 : ℂ) := by
      rw [AddCircle.fourier_coe_apply]
      have e : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
          Real.pi * Complex.I := by
        push_cast
        ring
      rw [e, Complex.exp_pi_mul_I]
    have h2 : AddCircle.fourier 1 (((1 / 2 : ℝ) : UnitAddCircle) + y) =
        AddCircle.fourier 1 ((1 / 2 : ℝ) : UnitAddCircle) * AddCircle.fourier 1 y := by
      simp only [AddCircle.fourier_apply, one_smul, AddCircle.toCircle_add, Circle.coe_mul]
    rw [h2, h1, neg_one_mul]
  have hflip : ∀ t, ∫⁻ x, ‖w t x‖ₑ ^ p.toReal ∂haarInf =
      ∫⁻ x, ‖walk x n‖ₑ ^ p.toReal ∂haarInf := by
    intro t
    let s : ℕ → UnitAddCircle := fun j => if j ∈ t then 0 else ((1 / 2 : ℝ) : UnitAddCircle)
    have e : ∀ x, w t x = walk (fun j => s j + x j) n := by
      intro x
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [zz, s]
      split_ifs
      · rw [zero_add]
      · rw [hhalf]
    have hmp : MeasurePreserving (fun x : ℕ → UnitAddCircle => s + x) haarInf haarInf :=
      ⟨measurable_const_add s, haarInf_map_add s⟩
    simp only [e]
    exact hmp.lintegral_comp (f := fun x => ‖walk x n‖ₑ ^ p.toReal)
      ((continuous_walk n).measurable.eNorm.pow_const _)
  -- Khintchine pointwise
  have hpt : ∀ x, ∑ t ∈ (Finset.range n).powerset, ‖w t x‖ₑ ^ p.toReal ≤
      2 ^ n * ENNReal.ofReal (max A 0 * (n : ℝ) ^ (p.toReal / 2)) := by
    intro x
    have h := (hK n fun j => zz j x).2
    simp only [norm_zz, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    rw [div_le_iff₀ (by positivity)] at h
    have h2 : ∑ t ∈ (Finset.range n).powerset, ‖w t x‖ ^ p.toReal ≤
        2 ^ n * (max A 0 * (n : ℝ) ^ (p.toReal / 2)) := by
      refine h.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    have h3 := ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat] at h3
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) h3
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP0.le, ofReal_norm]
  have hint := lintegral_mono (μ := haarInf) hpt
  rw [lintegral_finsetSum _ fun t _ => (hwc t).measurable.eNorm.pow_const _, lintegral_const,
    measure_univ, mul_one] at hint
  simp only [hflip] at hint
  rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, nsmul_eq_mul] at hint
  push_cast at hint
  exact (ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)).mp hint

/-! ## `r ≤ 2` in every order -/

/-- The coordinates in the order in which their characters `χ_{e_j}` occur in the enumeration `e`. -/
theorem exists_order (e : ℕ ≃ (ℕ →₀ ℤ)) : ∃ q J : ℕ → ℕ, StrictMono q ∧ Function.Injective J ∧
    ∀ i, e (q i) = Finsupp.single (J i) 1 := by
  have hinf : {l | ∃ j, e l = Finsupp.single j 1}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => e.symm (Finsupp.single j 1))
      (fun a b h => ?_) fun j => ⟨j, e.apply_symm_apply _⟩
    exact Finsupp.single_left_injective one_ne_zero (e.symm.injective h)
  obtain ⟨q, hq, hP⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.mpr hinf)
  choose J hJ using hP
  refine ⟨q, J, hq, fun a b h => ?_, hJ⟩
  exact hq.injective (e.injective (by rw [hJ, hJ, h]))

/-- For `p ≥ 2` the estimate (1.1) with `r = 2` would give `E Q_n ≤ C n`. -/
theorem linear_bound_of_holds {e : ℕ ≃ (ℕ →₀ ℤ)} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp : p < ∞)
    (h : Holds e p 2) : ∃ C : ℝ, ∀ n : ℕ, ∫ x, qr n x ∂haarInf ≤ C * n := by
  classical
  have hp1 : 1 < p := ENNReal.one_lt_two.trans_le hp2
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP2 : 2 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp.ne hp2
    simpa using this
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨C, hC⟩ := h
  obtain ⟨A, hA0, hA⟩ := moment_walk hp1 hp
  obtain ⟨q, J, hq, hJ, hqJ⟩ := exists_order e
  let π : (ℕ → UnitAddCircle) → ℕ → UnitAddCircle := fun x i => x (J i)
  have hπ : MeasurePreserving π haarInf haarInf := measurePreserving_inj hJ
  -- `(A^{1/p} max(C,0))² `
  let c : ℝ := max C 0 * A ^ (1 / p.toReal)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c ^ 2, fun n => ?_⟩
  let F : Finset (ℕ →₀ ℤ) := (Finset.range n).image fun i => Finsupp.single (J i) 1
  have hFq : ∀ i, e (q i) ∈ F ↔ i < n := by
    intro i
    rw [hqJ, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, h⟩
      have h1 := hJ (Finsupp.single_left_injective one_ne_zero h)
      rw [← h1]
      exact Finset.mem_range.mp hk
    · exact fun hi => ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have hFe : ∀ l, e l ∈ F → ∃ i < n, q i = l := by
    intro l hl
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp hl
    refine ⟨i, Finset.mem_range.mp hi, e.injective ?_⟩
    rw [hqJ]
    exact h
  -- `trig F = Y_n ∘ π`
  have htrig : ∀ x, trig F x = walk (π x) n := by
    intro x
    rw [trig, Finset.sum_image fun a _ b _ h => hJ (Finsupp.single_left_injective one_ne_zero h)]
    exact Finset.sum_congr rfl fun i _ => charInf_single _ _ x
  -- partial sums at the times `q i`
  have hS : ∀ i ≤ n, ∀ x, S e (q i) (trig F) x = walk (π x) i := by
    intro i hi x
    rw [S_trig, walk]
    symm
    refine Finset.sum_nbij q (fun k hk => ?_) hq.injective.injOn (fun l hl => ?_) fun k _ => ?_
    · rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hq hk, (hFq k).mpr (by omega)⟩
    · have hl' := Finset.mem_filter.mp (Finset.mem_coe.mp hl)
      obtain ⟨k, -, rfl⟩ := hFe l hl'.2
      refine ⟨k, ?_, rfl⟩
      rw [Finset.coe_range, Set.mem_Iio]
      exact hq.lt_iff_lt.mp (Finset.mem_range.mp hl'.1)
    · rw [hqJ, charInf_single]
      rfl
  have hvar : ∀ x, (rVar 2 fun i : Fin (n + 1) => walk (π x) i) ≤
      rVar 2 fun N : ℕ => S e N (trig F) x := by
    intro x
    have h1 := rVar_comp_le (by norm_num : (0 : ℝ) < 2)
      (φ := fun i : Fin (n + 1) => q i) (fun a b hab => hq.monotone hab)
      fun N : ℕ => S e N (trig F) x
    refine le_trans (le_of_eq ?_) h1
    congr 1
    funext i
    exact (hS i (Nat.lt_succ_iff.mp i.isLt) x).symm
  -- the `L^p` norm
  have hm : Measurable fun x => rVar 2 fun N : ℕ => S e N (trig F) x :=
    measurable_rVar 2 fun N => (continuous_S e N _).measurable
  have hmV : Measurable fun x => rVar 2 fun i : Fin (n + 1) => walk x i :=
    measurable_rVar 2 fun i => (continuous_walk i).measurable
  have h1 := hC _ (memLp_trig F p)
  rw [eLpNorm_eq_nrm hp0 hp.ne hm.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne (memLp_trig F p).aestronglyMeasurable] at h1
  simp only [eNorm_eq_self, htrig] at h1
  have h2 : nrm p.toReal haarInf (fun x => ‖walk (π x) n‖ₑ) ≤
      ENNReal.ofReal (A ^ (1 / p.toReal) * √(n : ℝ)) := by
    have e1 : ∫⁻ x, ‖walk (π x) n‖ₑ ^ p.toReal ∂haarInf =
        ∫⁻ x, ‖walk x n‖ₑ ^ p.toReal ∂haarInf :=
      hπ.lintegral_comp (f := fun x => ‖walk x n‖ₑ ^ p.toReal)
        ((continuous_walk n).measurable.eNorm.pow_const _)
    rw [nrm, e1]
    refine (ENNReal.rpow_le_rpow (hA n) (by positivity)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow hA0 (by positivity), ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    congr 3
    field_simp
  have h3 : nrm p.toReal haarInf (fun x => rVar 2 fun i : Fin (n + 1) => walk x i) ≤
      ENNReal.ofReal (c * √(n : ℝ)) := by
    have e2 : nrm p.toReal haarInf (fun x => rVar 2 fun i : Fin (n + 1) => walk x i) =
        nrm p.toReal haarInf fun x => rVar 2 fun i : Fin (n + 1) => walk (π x) i := by
      rw [nrm, nrm]
      congr 1
      exact (hπ.lintegral_comp (hmV.pow_const _)).symm
    rw [e2]
    refine ((nrm_mono hP0.le (.of_forall hvar)).trans h1).trans
      ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C 0)) h2).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (le_max_right _ _)]
    congr 1
    ring
  -- from `L^p` to `L²`
  have h4 : ∫⁻ x, QQ n x ∂haarInf ≤ ENNReal.ofReal (c ^ 2 * n) := by
    have h5 := eLpNorm'_le_eLpNorm'_of_exponent_le
      (f := fun x => rVar 2 fun i : Fin (n + 1) => walk x i) (by norm_num : (0 : ℝ) < 2) hP2
      haarInf hmV.aestronglyMeasurable
    simp only [eLpNorm'_eq_lintegral_eNorm, eNorm_eq_self] at h5
    have h6 := ENNReal.rpow_le_rpow (h5.trans h3) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)] at h6
    exact h6
  have h7 : ∫ x, qr n x ∂haarInf = (∫⁻ x, QQ n x ∂haarInf).toReal :=
    integral_toReal (measurable_QQ n).aemeasurable (.of_forall fun x => (QQ_ne_top n x).lt_top)
  rw [h7]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h4

/-- **`r ≤ 2` in every order**: the estimate (1.1) fails. -/
theorem not_holds_of_le_two (e : ℕ ≃ (ℕ →₀ ℤ)) {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) : ¬ Holds e p r := by
  rcases lt_or_ge p 2 with hp2 | hp2
  · -- `p < 2`, so `r ≤ 2 < p'`
    refine not_holds_of_lt_conjExp e hp1 hp hr1 (hr2.trans_lt ?_)
    have h1 := Burkholder.one_lt_toReal hp1 hp.ne
    have h2 : p.toReal < 2 := by
      have := (ENNReal.toReal_lt_toReal hp.ne ENNReal.ofNat_ne_top).mpr hp2
      simpa using this
    rw [conjExp, lt_div_iff₀ (by linarith)]
    linarith
  · intro h
    obtain ⟨C, hC⟩ := linear_bound_of_holds hp2 hp (h.mono_r hp1 hp (by linarith) hr2)
    exact no_linear_bound hC

end VariationBounds
