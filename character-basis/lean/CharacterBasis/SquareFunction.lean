import CharacterBasis.Basic

/-!
# Square functions of martingales

Lemma 2.2 of the paper. The theorem of Burkholder and the Kahane–Khintchine inequality enter as the
explicit hypotheses `BurkholderBound p c` and `KhintchineBound p A`. The second one is proved in
this file (`exists_khintchineBound`), the first one in `CharacterBasis.Burkholder`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-! ## Lemma 2.2 (`lem:BG`): square functions

Lemma 2.2 has two explicit hypotheses:
* `BurkholderBound p c`: Burkholder's inequality for real martingales and constant signs;
* `KhintchineBound p A`: the Kahane–Khintchine inequality for finite-dimensional `ℓ²`.

The second hypothesis is proved below: `kahane_khintchine` is the Kahane–Khintchine inequality for
Hilbert spaces, and it implies the existence of the constant `A` (`exists_khintchineBound`).
Lemma 2.2 does not use this; the proof is inserted in Theorems 1.1 and 1.2.

A finite martingale `X_0, …, X_J` is the initial part of a martingale in the sense of Mathlib
indexed by `ℕ`; every finite martingale extends in this way by the constant `X_j = X_J` for
`j > J`, see `square_function_finite`. -/

section SquareFunction

/-- Martingale differences together with the initial term: `d_0 = X_0`,
`d_{j+1} = X_{j+1} - X_j`. -/
def mdiff {Ω E : Type*} [AddCommGroup E] (X : ℕ → Ω → E) : ℕ → Ω → E
  | 0 => X 0
  | j + 1 => fun ω => X (j + 1) ω - X j ω

/-- **Burkholder's inequality for constant signs, with constant `c`.**
`BurkholderBound p c`: for every probability space, every REAL martingale `X`
with terms in `L^p`, every `J` and CONSTANT signs `ε_j = ±1`
`‖∑_{j=0}^J ε_j d_j‖_p ≤ c ‖∑_{j=0}^J d_j‖_p`, including the initial term `d_0 = X_0`.
For every `1 < p < ∞` such a `c` exists (Burkholder; the paper cites it after Bañuelos,
Theorem 1.1.1, where the multipliers are predictable and bounded by `1`; here only constant
signs). The probability spaces range over the universe `u`. -/
def BurkholderBound.{u} (p : ℝ≥0∞) (c : ℝ) : Prop :=
  ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ), Martingale X ℱ μ → (∀ j, MemLp (X j) p μ) →
    ∀ (J : ℕ) (ε : ℕ → ℝ), (∀ j, ε j = 1 ∨ ε j = -1) →
      eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω) p μ ≤
        ENNReal.ofReal c * eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ

/-- **The Kahane–Khintchine inequality for finite-dimensional `ℓ²`, with constant `A`.**
`KhintchineBound p A`: for every finite type `ι`, every `k` and vectors
`v_0, …, v_{k-1}` in complex `ℓ²(ι)`
`A⁻¹ (∑_j ‖v_j‖²)^{p/2} ≤ 𝔼 ‖∑_j ε_j v_j‖^p ≤ A (∑_j ‖v_j‖²)^{p/2}`,
with a single constant `A` for all dimensions and numbers of vectors. The expectation is the
average over all `2^k` sign patterns; a sign pattern is a subset `t ⊆ {0, …, k-1}`: `ε_j = 1` for
`j ∈ t` and `ε_j = -1` for `j ∉ t`. For every `0 < p < ∞` such an `A` exists; the paper (where
`1 < p < ∞`) cites van Neerven, Proposition 2.7, and the orthogonality of signs in `ℓ²`. The types
`ι` range over the universe `v`. -/
def KhintchineBound.{v} (p : ℝ≥0∞) (A : ℝ) : Prop :=
  ∀ (ι : Type v) [Fintype ι] (k : ℕ) (v : ℕ → EuclideanSpace ℂ ι),
    A⁻¹ * (∑ j ∈ Finset.range k, ‖v j‖ ^ 2) ^ (p.toReal / 2) ≤
      (∑ t ∈ (Finset.range k).powerset,
        ‖∑ j ∈ Finset.range k, (if j ∈ t then v j else -v j)‖ ^ p.toReal) / 2 ^ k ∧
    (∑ t ∈ (Finset.range k).powerset,
        ‖∑ j ∈ Finset.range k, (if j ∈ t then v j else -v j)‖ ^ p.toReal) / 2 ^ k ≤
      A * (∑ j ∈ Finset.range k, ‖v j‖ ^ 2) ^ (p.toReal / 2)

/-- The constant `b_p` of Lemma 2.2, explicitly: `b = max(1, A^{1/p} c)`, where `c` is the
constant from `BurkholderBound p c` and `A` the constant from `KhintchineBound p A`. (`max c 0`
only so that the definition makes sense for every `c ∈ ℝ`.) -/
def bBG (p : ℝ≥0∞) (c A : ℝ) : ℝ := max 1 (A ^ (1 / p.toReal) * max c 0)

/-- Sanity check: `∑_{j=0}^J d_j = X_J`. -/
theorem sum_mdiff {Ω E : Type*} [AddCommGroup E] (X : ℕ → Ω → E) (J : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range (J + 1), mdiff X j ω = X J ω := by
  induction J with
  | zero => simp only [zero_add, Finset.sum_range_one, mdiff]
  | succ J ih => rw [Finset.sum_range_succ, ih, mdiff, add_sub_cancel]

/-- Sanity check: the norm of the sum of differences and the norm of the square function are
finite. -/
theorem memLp_square_function {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0∞} {X : ℕ → Ω → E} {J : ℕ} (hX : ∀ j ≤ J, MemLp (X j) p μ) :
    MemLp (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ ∧
      MemLp (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ := by
  have hd : ∀ j ∈ Finset.range (J + 1), MemLp (mdiff X j) p μ := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => exact hX 0 hjJ
    | succ j => exact (hX (j + 1) hjJ).sub (hX j (Nat.le_of_succ_le hjJ))
  refine ⟨memLp_finsetSum _ hd, ?_⟩
  have h1 : AEStronglyMeasurable
      (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun j hj => (hd j hj).aestronglyMeasurable.norm.pow 2)
  refine (memLp_finsetSum _ fun j hj => (hd j hj).norm).mono' h1 (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

/-- Adding the vector `v a` to a signed sum: half of the sign patterns give `x - v a`, and half
`x + v a`. -/
private lemma sum_powerset_insert_sign {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    (v : ι → H) {a : ι} {s : Finset ι} (ha : a ∉ s) (Φ : H → ℝ) (x : H) :
    ∑ t ∈ (insert a s).powerset, Φ (x + ∑ j ∈ insert a s, (if j ∈ t then v j else -v j)) =
      ∑ t ∈ s.powerset, Φ ((x - v a) + ∑ j ∈ s, (if j ∈ t then v j else -v j)) +
        ∑ t ∈ s.powerset, Φ ((x + v a) + ∑ j ∈ s, (if j ∈ t then v j else -v j)) := by
  rw [Finset.sum_powerset_insert ha]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
    rw [Finset.sum_insert ha, ite_eq_right hat]
    congr 1
    abel
  · refine Finset.sum_congr rfl fun t _ => ?_
    have h : ∑ j ∈ s, (if j ∈ insert a t then v j else -v j) =
        ∑ j ∈ s, (if j ∈ t then v j else -v j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      simp only [Finset.mem_insert, hja, false_or]
    rw [Finset.sum_insert ha, ite_eq_left (Finset.mem_insert_self a t), h]
    congr 1
    abel

/-- A two-point inequality. -/
private lemma two_point {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x v : H)
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    (‖x - v‖ ^ 2 + c) ^ r + (‖x + v‖ ^ 2 + c) ^ r ≤
      2 * (‖x‖ ^ 2 + c + 4 * Real.exp (r / 2) * ‖v‖ ^ 2) ^ r := by
  obtain ⟨A, hAdef⟩ : ∃ A, A = ‖x‖ ^ 2 + ‖v‖ ^ 2 + c := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = 2 * inner ℝ x v := ⟨_, rfl⟩
  have e1 : ‖x + v‖ ^ 2 + c = A + B := by rw [norm_add_sq_real, hAdef, hBdef]; ring
  have e2 : ‖x - v‖ ^ 2 + c = A - B := by rw [norm_sub_sq_real, hAdef, hBdef]; ring
  have hx := sq_nonneg ‖x‖
  have hv := sq_nonneg ‖v‖
  have hB : B ^ 2 ≤ 4 * ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x v) 2
    rw [sq_abs] at h
    rw [hBdef]
    nlinarith
  have hp : 0 ≤ A + B := by rw [← e1]; positivity
  have hm : 0 ≤ A - B := by rw [← e2]; positivity
  have he : 1 ≤ Real.exp (r / 2) := Real.one_le_exp (by positivity)
  rw [e1, e2]
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  rcases hA0.eq_or_lt with hA | hA
  · have hB0 : B = 0 := by linarith
    rw [← hA, hB0, sub_zero, add_zero, Real.zero_rpow hr.ne', add_zero]
    positivity
  obtain ⟨y, hy⟩ : ∃ y, y = B / A := ⟨_, rfl⟩
  have hBy : B = A * y := by rw [hy]; field_simp
  have hy2 : A * y ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
    have h1 : A * (A * y ^ 2) ≤ A * (4 * ‖v‖ ^ 2) := by
      have h2 : A * (A * y ^ 2) = B ^ 2 := by rw [hBy]; ring
      rw [h2]
      have h3 : ‖x‖ ^ 2 ≤ A := by rw [hAdef]; linarith
      nlinarith
    exact le_of_mul_le_mul_left h1 hA
  have hy1 : y ^ 2 ≤ 1 := by
    have h1 : A ^ 2 * y ^ 2 ≤ A ^ 2 * 1 := by
      have h2 : A ^ 2 * y ^ 2 = B ^ 2 := by rw [hBy]; ring
      rw [h2, hAdef]
      nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖v‖ ^ 2)]
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hp' : 0 ≤ 1 + y := by
    have : 0 ≤ A * (1 + y) := by rw [mul_add, mul_one, ← hBy]; exact hp
    exact nonneg_of_mul_nonneg_right this hA
  have hm' : 0 ≤ 1 - y := by
    have : 0 ≤ A * (1 - y) := by rw [mul_sub, mul_one, ← hBy]; exact hm
    exact nonneg_of_mul_nonneg_right this hA
  have h1 : (1 + y) ^ r ≤ Real.exp (y * r) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow hp' (by linarith [Real.add_one_le_exp y]) hr.le
  have h2 : (1 - y) ^ r ≤ Real.exp (-(y * r)) := by
    rw [← neg_mul, Real.exp_mul]
    exact Real.rpow_le_rpow hm' (by linarith [Real.add_one_le_exp (-y)]) hr.le
  have h3 : Real.exp (y * r) + Real.exp (-(y * r)) ≤ 2 * Real.exp ((y * r) ^ 2 / 2) := by
    have := Real.cosh_le_exp_half_sq (y * r)
    rw [Real.cosh_eq] at this
    linarith
  have h4 : Real.exp ((y * r) ^ 2 / 2) = Real.exp (y ^ 2 * (r / 2)) ^ r := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have h5 : Real.exp (y ^ 2 * (r / 2)) ≤ 1 + y ^ 2 * (Real.exp (r / 2) - 1) := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (r / 2))
      (show 0 ≤ 1 - y ^ 2 by linarith) (sq_nonneg y) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    linarith
  have h6 : A * (1 + y ^ 2 * (Real.exp (r / 2) - 1)) ≤
      ‖x‖ ^ 2 + c + 4 * Real.exp (r / 2) * ‖v‖ ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_right hy2 (sub_nonneg.mpr he)
    rw [hAdef] at h7 ⊢
    nlinarith
  have h8 : 0 ≤ 1 + y ^ 2 * (Real.exp (r / 2) - 1) := by
    have := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr he)
    linarith
  calc (A - B) ^ r + (A + B) ^ r = A ^ r * ((1 + y) ^ r + (1 - y) ^ r) := by
        rw [hBy, show A - A * y = A * (1 - y) by ring, show A + A * y = A * (1 + y) by ring,
          Real.mul_rpow hA0 hm', Real.mul_rpow hA0 hp']
        ring
    _ ≤ A ^ r * (2 * (1 + y ^ 2 * (Real.exp (r / 2) - 1)) ^ r) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hA0 _)
        refine (add_le_add h1 h2).trans (h3.trans ?_)
        rw [h4]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.exp_nonneg _) h5 hr.le)
          zero_le_two
    _ = 2 * (A * (1 + y ^ 2 * (Real.exp (r / 2) - 1))) ^ r := by
        rw [Real.mul_rpow hA0 h8]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hA0 h8) h6 hr.le)
        zero_le_two

/-- Upper bound for the moments of a signed sum. -/
private lemma sum_sign_rpow_le {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : ι → H) {r : ℝ} (hr : 0 < r) (s : Finset ι) : ∀ x : H,
    ∑ t ∈ s.powerset, (‖x + ∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ 2) ^ r ≤
      2 ^ s.card * (‖x‖ ^ 2 + 4 * Real.exp (r / 2) * ∑ j ∈ s, ‖v j‖ ^ 2) ^ r := by
  induction s using Finset.induction_on with
  | empty => intro x; simp
  | insert a s ha ih =>
    intro x
    rw [sum_powerset_insert_sign v ha (fun z => (‖z‖ ^ 2) ^ r) x, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha]
    have hc : 0 ≤ 4 * Real.exp (r / 2) * ∑ j ∈ s, ‖v j‖ ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left (two_point x (v a) hc hr)
      (show (0 : ℝ) ≤ 2 ^ s.card by positivity)
    have e : ‖x‖ ^ 2 + 4 * Real.exp (r / 2) * (‖v a‖ ^ 2 + ∑ j ∈ s, ‖v j‖ ^ 2) =
        ‖x‖ ^ 2 + 4 * Real.exp (r / 2) * ∑ j ∈ s, ‖v j‖ ^ 2 +
          4 * Real.exp (r / 2) * ‖v a‖ ^ 2 := by ring
    rw [e, pow_succ]
    linarith [ih (x - v a), ih (x + v a)]

/-- The second moment of a signed sum (equality). -/
lemma sum_sign_sq {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : ι → H) (s : Finset ι) : ∀ x : H,
    ∑ t ∈ s.powerset, ‖x + ∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ 2 =
      2 ^ s.card * (‖x‖ ^ 2 + ∑ j ∈ s, ‖v j‖ ^ 2) := by
  induction s using Finset.induction_on with
  | empty => intro x; simp
  | insert a s ha ih =>
    intro x
    rw [sum_powerset_insert_sign v ha (fun z => ‖z‖ ^ 2) x, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha, ih, ih, norm_sub_sq_real, norm_add_sq_real, pow_succ]
    ring

/-- The moments of order 2 and 4 imply a lower bound for the moment of order `2q`. -/
private lemma lower_moment {τ : Type*} (P : Finset τ) (w : τ → ℝ) (hw : ∀ t, 0 ≤ w t)
    {V σ K q : ℝ} (hPV : (P.card : ℝ) = V) (hσ : 0 < σ) (hK : 1 ≤ K) (hq : 0 < q)
    (h2 : ∑ t ∈ P, w t = V * σ) (h4 : ∑ t ∈ P, w t ^ 2 ≤ V * (K * σ) ^ 2) :
    V * σ ^ q ≤ (2 ^ q + 4 * K ^ 2) * ∑ t ∈ P, w t ^ q := by
  have hV : 0 ≤ V := by rw [← hPV]; positivity
  have hT : 0 ≤ ∑ t ∈ P, w t ^ q := Finset.sum_nonneg fun t _ => Real.rpow_nonneg (hw t) _
  have h2q : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos two_pos _
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have key : ∀ {E W : ℝ}, 0 < E → W * E ≤ E ^ (1 - q) * ∑ t ∈ P, w t ^ q →
      W * E ^ q ≤ ∑ t ∈ P, w t ^ q := by
    intro E W hE h
    have e : E ^ (1 - q) * E ^ q = E := by
      rw [← Real.rpow_add hE, sub_add_cancel, Real.rpow_one]
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hE (1 - q))
    calc E ^ (1 - q) * (W * E ^ q) = W * (E ^ (1 - q) * E ^ q) := by ring
      _ = W * E := by rw [e]
      _ ≤ _ := h
  have hsplit : ∀ {u : ℝ}, 0 < u → u ^ (1 - q) * u ^ q = u := by
    intro u hu
    rw [← Real.rpow_add hu, sub_add_cancel, Real.rpow_one]
  rcases le_total 1 q with hq1 | hq1
  · -- `q ≥ 1`, threshold `σ/2`
    have hE : 0 < σ / 2 := by positivity
    have hpt : ∀ t ∈ P, w t ≤ σ / 2 + (σ / 2) ^ (1 - q) * w t ^ q := by
      intro t _
      rcases le_or_gt (w t) (σ / 2) with h | h
      · have := mul_nonneg (Real.rpow_nonneg hE.le (1 - q)) (Real.rpow_nonneg (hw t) q)
        linarith
      · have h0 : 0 < w t := hE.trans h
        have h5 : w t ^ (1 - q) ≤ (σ / 2) ^ (1 - q) :=
          Real.rpow_le_rpow_of_nonpos hE h.le (by linarith)
        have h6 := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (hw t) q)
        rw [hsplit h0] at h6
        linarith
    have h7 := Finset.sum_le_sum hpt
    rw [h2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hPV, ← Finset.mul_sum] at h7
    have h8 := key (W := V) hE (by linarith)
    rw [Real.div_rpow hσ.le zero_le_two] at h8
    have h9 : V * σ ^ q ≤ 2 ^ q * ∑ t ∈ P, w t ^ q := by
      calc V * σ ^ q = 2 ^ q * (V * (σ ^ q / 2 ^ q)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h8 h2q.le
    nlinarith
  · -- `q ≤ 1`, threshold `2 K² σ`
    obtain ⟨E, hEdef⟩ : ∃ E, E = 2 * K ^ 2 * σ := ⟨_, rfl⟩
    have hE : 0 < E := by rw [hEdef]; positivity
    have hpt : ∀ t ∈ P, w t ≤ E ^ (1 - q) * w t ^ q + E⁻¹ * w t ^ 2 := by
      intro t _
      have h0 := mul_nonneg (Real.rpow_nonneg hE.le (1 - q)) (Real.rpow_nonneg (hw t) q)
      have h1 : 0 ≤ E⁻¹ * w t ^ 2 := by positivity
      rcases le_or_gt (w t) E with h | h
      · rcases (hw t).eq_or_lt with h3 | h3
        · linarith
        · have h5 : w t ^ (1 - q) ≤ E ^ (1 - q) :=
            Real.rpow_le_rpow h3.le h (by linarith)
          have h6 := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (hw t) q)
          rw [hsplit h3] at h6
          linarith
      · have h5 : w t ≤ E⁻¹ * w t ^ 2 := by
          rw [inv_mul_eq_div, le_div_iff₀ hE]
          nlinarith [hw t]
        linarith
    have h7 := Finset.sum_le_sum hpt
    rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h7
    have h10 : E⁻¹ * ∑ t ∈ P, w t ^ 2 ≤ V * σ / 2 := by
      rw [inv_mul_eq_div, div_le_iff₀ hE]
      refine h4.trans (le_of_eq ?_)
      rw [hEdef]
      ring
    have h11 : V / (4 * K ^ 2) * E = V * σ / 2 := by
      rw [hEdef]
      field_simp
      ring
    have h8 := key (W := V / (4 * K ^ 2)) hE (by rw [h11]; linarith)
    have h12 : σ ^ q ≤ E ^ q := by
      refine Real.rpow_le_rpow hσ.le ?_ hq.le
      rw [hEdef]
      nlinarith
    have h9 : V * σ ^ q ≤ 4 * K ^ 2 * ∑ t ∈ P, w t ^ q := by
      calc V * σ ^ q ≤ V * E ^ q := mul_le_mul_of_nonneg_left h12 hV
        _ = 4 * K ^ 2 * (V / (4 * K ^ 2) * E ^ q) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
    nlinarith

private lemma rpow_eq_sq_rpow {y : ℝ} (hy : 0 ≤ y) (p : ℝ) : y ^ p = (y ^ 2) ^ (p / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  congr 1
  push_cast
  ring

/-- **The Kahane–Khintchine inequality for Hilbert spaces** . For `0 < p < ∞`
there is `A ≥ 1`, depending only on `p`, such that for every real inner product space `H` and
finite family of vectors `(v_j)_{j ∈ s}`
`A⁻¹ (∑_j ‖v_j‖²)^{p/2} ≤ 𝔼 ‖∑_j ε_j v_j‖^p ≤ A (∑_j ‖v_j‖²)^{p/2}`.
The expectation is the average over all `2^{|s|}` sign patterns; a sign pattern is a subset
`t ⊆ s`: `ε_j = 1` for `j ∈ t` and `ε_j = -1` for `j ∉ t`. -/
theorem kahane_khintchine.{u, v} {p : ℝ} (hp : 0 < p) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (ι : Type u) [DecidableEq ι] (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (s : Finset ι) (v : ι → H),
      A⁻¹ * (∑ j ∈ s, ‖v j‖ ^ 2) ^ (p / 2) ≤
        (∑ t ∈ s.powerset, ‖∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ p) / 2 ^ s.card ∧
      (∑ t ∈ s.powerset, ‖∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ p) / 2 ^ s.card ≤
        A * (∑ j ∈ s, ‖v j‖ ^ 2) ^ (p / 2) := by
  have hq : 0 < p / 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * Real.exp (p / 2 / 2) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = 4 * Real.exp ((2 : ℝ) / 2) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have := Real.one_le_exp (show 0 ≤ p / 2 / 2 by positivity)
    linarith
  have hK21 : 1 ≤ K₂ := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 2 / 2 by norm_num)
    linarith
  have hKq : 0 < K ^ (p / 2) := Real.rpow_pos_of_pos (by linarith) _
  have h2q : 1 ≤ (2 : ℝ) ^ (p / 2) := Real.one_le_rpow one_le_two hq.le
  refine ⟨2 ^ (p / 2) + 4 * K₂ ^ 2 + K ^ (p / 2), by nlinarith [sq_nonneg K₂], ?_⟩
  intro ι _ H _ _ s v
  have hσ0 : 0 ≤ ∑ j ∈ s, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : (0 : ℝ) < 2 ^ s.card := by positivity
  have hrw : ∀ t : Finset ι, ‖∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ p =
      (‖∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ 2) ^ (p / 2) :=
    fun t => rpow_eq_sq_rpow (norm_nonneg _) p
  simp only [hrw]
  have hT0 : 0 ≤ ∑ t ∈ s.powerset,
      (‖∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ 2) ^ (p / 2) :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (sq_nonneg _) _
  have hup := sum_sign_rpow_le v hq s 0
  have h4 := sum_sign_rpow_le v two_pos s 0
  have h2 := sum_sign_sq v s 0
  simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ← hK, ← hK₂, Real.rpow_two] at hup h4 h2
  have hS0 := Real.rpow_nonneg hσ0 (p / 2)
  constructor
  · rw [le_div_iff₀ hN, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rcases hσ0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hq.ne', zero_mul]
      positivity
    · have h := lower_moment s.powerset
        (fun t => ‖∑ j ∈ s, (if j ∈ t then v j else -v j)‖ ^ 2) (fun _ => sq_nonneg _)
        (V := 2 ^ s.card) (by rw [Finset.card_powerset]; push_cast; rfl) h0 hK21 hq h2 h4
      nlinarith
  · rw [div_le_iff₀ hN]
    rw [Real.mul_rpow (by linarith) hσ0] at hup
    have h5 : 0 ≤ (2 : ℝ) ^ (p / 2) + 4 * K₂ ^ 2 := by positivity
    have h6 : 0 ≤ (2 ^ (p / 2) + 4 * K₂ ^ 2) * (∑ j ∈ s, ‖v j‖ ^ 2) ^ (p / 2) * 2 ^ s.card := by
      positivity
    linarith

/-- A corollary of `kahane_khintchine`: the constant in `KhintchineBound` exists for every
`0 < p < ∞`. -/
theorem exists_khintchineBound.{v} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    ∃ A, KhintchineBound.{v} p A := by
  obtain ⟨A, -, hA⟩ := kahane_khintchine.{0, v} (ENNReal.toReal_pos hp0 hp)
  refine ⟨A, ?_⟩
  intro ι _ k v
  have h := hA ℕ (EuclideanSpace ℂ ι) (Finset.range k) v
  rwa [Finset.card_range] at h

/-- The constant in `KhintchineBound` is `≥ 1` (one unit vector). -/
private lemma KhintchineBound.one_le.{v} {p : ℝ≥0∞} {A : ℝ} (hK : KhintchineBound.{v} p A) :
    1 ≤ A := by
  have h := (hK PUnit.{v + 1} 1 fun _ => EuclideanSpace.single PUnit.unit 1).2
  have hn : ‖(EuclideanSpace.single PUnit.unit 1 : EuclideanSpace ℂ PUnit.{v + 1})‖ = 1 := by
    simp
  have ht : ∀ t : Finset ℕ, ‖∑ j ∈ Finset.range 1, (if j ∈ t then
      (EuclideanSpace.single PUnit.unit 1 : EuclideanSpace ℂ PUnit.{v + 1}) else
      -EuclideanSpace.single PUnit.unit 1)‖ ^ p.toReal = 1 := by
    intro t
    rw [Finset.sum_range_one]
    split_ifs
    · rw [hn, Real.one_rpow]
    · rw [norm_neg, hn, Real.one_rpow]
  simp only [ht] at h
  rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, Finset.sum_range_one, hn,
    one_pow, Real.one_rpow, mul_one] at h
  norm_num at h
  exact h

section Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `⟪g, y⟫` for a standard Gaussian `g` in `H` has the distribution of `‖y‖ ζ`,
`ζ ~ N(0,1)`. -/
private lemma map_inner_gaussian [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (y : H) :
    (ProbabilityTheory.stdGaussian H).map (fun g => (inner ℝ g y : ℝ)) =
      (ProbabilityTheory.stdGaussian ℝ).map (fun ζ => ‖y‖ • ζ) := by
  have hcont : Continuous fun g : H => (inner ℝ g y : ℝ) := by fun_prop
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hin : ∀ g : H, inner ℝ (inner ℝ g y : ℝ) t = (inner ℝ g (t • y) : ℝ) := by
    intro g
    rw [real_inner_smul_right, Real.inner_apply, mul_comm]
  rw [charFun_map_smul, ProbabilityTheory.charFun_stdGaussian, charFun_apply,
    integral_map hcont.measurable.aemeasurable (by fun_prop)]
  simp_rw [hin]
  rw [← charFun_apply, ProbabilityTheory.charFun_stdGaussian, norm_smul, norm_smul, norm_norm,
    mul_comm ‖t‖]

/-- `𝔼|ζ|^P` for `ζ ~ N(0,1)`. -/
private def kappaR (P : ℝ) : ℝ≥0∞ := ∫⁻ ζ, ‖ζ‖ₑ ^ P ∂ProbabilityTheory.stdGaussian ℝ

private lemma kappaR_ne_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) : kappaR p.toReal ≠ ∞ :=
  (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp
    (ProbabilityTheory.IsGaussian.memLp_id
      (ProbabilityTheory.stdGaussian ℝ) p hp).eLpNorm_lt_top).ne

private lemma kappaR_ne_zero {P : ℝ} (hP : 0 < P) : kappaR P ≠ 0 := by
  intro h
  rw [kappaR, lintegral_eq_zero_iff (by fun_prop)] at h
  have h1 : charFun (ProbabilityTheory.stdGaussian ℝ) 1 = 1 := by
    rw [charFun_apply]
    have h2 : ∀ᵐ ζ ∂ProbabilityTheory.stdGaussian ℝ,
        Complex.exp ((inner ℝ ζ (1 : ℝ) : ℝ) * Complex.I) = 1 := by
      filter_upwards [h] with ζ hζ
      have h3 : ζ = 0 := by
        have h4 : ‖ζ‖ₑ ^ P = 0 := hζ
        rw [ENNReal.rpow_eq_zero_iff_of_pos hP] at h4
        simpa using h4
      rw [h3, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [integral_congr_ae h2, integral_const, probReal_univ, one_smul]
  rw [ProbabilityTheory.charFun_stdGaussian] at h1
  have h5 := congrArg norm h1
  rw [Complex.norm_exp, norm_one, norm_one, Real.exp_eq_one_iff] at h5
  norm_num at h5

/-- Tonelli: `𝔼_g ∫ |⟪g, Y⟫|^P dμ = κ ∫ ‖Y‖^P dμ`. -/
private lemma lintegral_inner_gaussian [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {Y : Ω → H}
    (hY : AEStronglyMeasurable Y μ) {P : ℝ} (hP : 0 ≤ P) :
    ∫⁻ g, ∫⁻ ω, ‖(inner ℝ g (Y ω) : ℝ)‖ₑ ^ P ∂μ ∂ProbabilityTheory.stdGaussian H =
      kappaR P * ∫⁻ ω, ‖Y ω‖ₑ ^ P ∂μ := by
  have : ProperSpace H := FiniteDimensional.proper ℝ H
  have h1 : AEStronglyMeasurable (fun z : H × Ω => (inner ℝ z.1 (Y z.2) : ℝ))
      ((ProbabilityTheory.stdGaussian H).prod μ) :=
    AEStronglyMeasurable.inner measurable_fst.aestronglyMeasurable hY.comp_snd
  have h2 : AEMeasurable (Function.uncurry fun (g : H) (ω : Ω) => ‖(inner ℝ g (Y ω) : ℝ)‖ₑ ^ P)
      ((ProbabilityTheory.stdGaussian H).prod μ) := h1.eNorm.pow_const P
  rw [lintegral_lintegral_swap h2]
  have h3 : ∀ y : H, ∫⁻ g, ‖(inner ℝ g y : ℝ)‖ₑ ^ P ∂ProbabilityTheory.stdGaussian H =
      kappaR P * ‖y‖ₑ ^ P := by
    intro y
    have hcont : Continuous fun g : H => (inner ℝ g y : ℝ) := by fun_prop
    have h : ∫⁻ ζ, ‖ζ‖ₑ ^ P ∂((ProbabilityTheory.stdGaussian H).map
        fun g => (inner ℝ g y : ℝ)) =
        ∫⁻ ζ, ‖ζ‖ₑ ^ P ∂((ProbabilityTheory.stdGaussian ℝ).map fun ζ => ‖y‖ • ζ) := by
      rw [map_inner_gaussian]
    rw [lintegral_map (by fun_prop) hcont.measurable, lintegral_map (by fun_prop) (by fun_prop)]
      at h
    rw [h]
    simp_rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hP, eNorm_norm]
    rw [lintegral_const_mul _ (by fun_prop), mul_comm, kappaR]
  simp_rw [h3]
  rw [lintegral_const_mul'' _ (hY.eNorm.pow_const P)]

private lemma eLpNorm_rpow_eq {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {Y : Ω → F}
    (hY : AEStronglyMeasurable Y μ) : eLpNorm Y p μ ^ p.toReal = ∫⁻ ω, ‖Y ω‖ₑ ^ p.toReal ∂μ := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hY, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hP.ne', ENNReal.rpow_one]

private lemma mdiff_inner {Ω : Type*} (X : ℕ → Ω → H) (g : H) (j : ℕ) (ω : Ω) :
    mdiff (fun j ω => (inner ℝ g (X j ω) : ℝ)) j ω = inner ℝ g (mdiff X j ω) := by
  cases j with
  | zero => rfl
  | succ j => simp only [mdiff, inner_sub_right]

variable [FiniteDimensional ℝ H]

private lemma martingale_inner {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → H} (hX : Martingale X ℱ μ) (hint : ∀ j, Integrable (X j) μ)
    (g : H) : Martingale (fun j ω => (inner ℝ g (X j ω) : ℝ)) ℱ μ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  refine ⟨fun j => (innerSL ℝ g).continuous.comp_stronglyMeasurable (hX.stronglyAdapted j),
    fun {i j} hij => ?_⟩
  exact ((innerSL ℝ g).comp_condExp_comm (hint j)).symm.trans
    ((hX.condExp_ae_eq hij).fun_comp (innerSL ℝ g))

/-- The transform of an `H`-valued martingale by constant signs has norm `≤ c`, with the same
constant as for real martingales. -/
private lemma lintegral_signed_le.{u} {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {c : ℝ}
    (hB : BurkholderBound.{u} p c) {Ω : Type u} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → H} (hX : Martingale X ℱ μ)
    (hL : ∀ j, MemLp (X j) p μ) (J : ℕ) {ε : ℕ → ℝ} (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    ∫⁻ ω, ‖∑ j ∈ Finset.range (J + 1), ε j • mdiff X j ω‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal c ^ p.toReal * ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ := by
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hd : ∀ j, MemLp (mdiff X j) p μ := by
    intro j
    cases j with
    | zero => exact hL 0
    | succ j => exact (hL (j + 1)).sub (hL j)
  have hS : MemLp (fun ω => ∑ j ∈ Finset.range (J + 1), ε j • mdiff X j ω) p μ :=
    memLp_finsetSum _ fun j _ => (hd j).const_smul (ε j)
  have hint : ∀ j, Integrable (X j) μ := fun j => (hL j).integrable hp1.le
  have hg : ∀ g : H,
      ∫⁻ ω, ‖(inner ℝ g (∑ j ∈ Finset.range (J + 1), ε j • mdiff X j ω) : ℝ)‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal c ^ p.toReal * ∫⁻ ω, ‖(inner ℝ g (X J ω) : ℝ)‖ₑ ^ p.toReal ∂μ := by
    intro g
    have h := hB Ω μ ℱ (fun j ω => (inner ℝ g (X j ω) : ℝ)) (martingale_inner hX hint g)
      (fun j => (innerSL ℝ g).comp_memLp' (hL j)) J ε hε
    have e1 : (fun ω => ∑ j ∈ Finset.range (J + 1),
        ε j * mdiff (fun j ω => (inner ℝ g (X j ω) : ℝ)) j ω) =
        fun ω => (inner ℝ g (∑ j ∈ Finset.range (J + 1), ε j • mdiff X j ω) : ℝ) := by
      funext ω
      simp only [inner_sum, real_inner_smul_right, mdiff_inner]
    simp only [sum_mdiff] at h
    rw [e1] at h
    have m1 : AEStronglyMeasurable
        (fun ω => (inner ℝ g (∑ j ∈ Finset.range (J + 1), ε j • mdiff X j ω) : ℝ)) μ :=
      ((innerSL ℝ g).comp_memLp' hS).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (fun ω => (inner ℝ g (X J ω) : ℝ)) μ :=
      ((innerSL ℝ g).comp_memLp' (hL J)).aestronglyMeasurable
    have h' := ENNReal.rpow_le_rpow h hP.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hP.le,
      eLpNorm_rpow_eq hp0 hp m1, eLpNorm_rpow_eq hp0 hp m2] at h'
  have h1 := lintegral_inner_gaussian hS.aestronglyMeasurable hP.le
  have h2 := lintegral_inner_gaussian (hL J).aestronglyMeasurable hP.le
  have h3 := lintegral_mono (μ := ProbabilityTheory.stdGaussian H) hg
  rw [h1, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hP.le ENNReal.ofReal_ne_top), h2,
    mul_left_comm] at h3
  have h4 := mul_le_mul' (le_refl (kappaR p.toReal)⁻¹) h3
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (kappaR_ne_zero hP)
    (kappaR_ne_top hp0 hp), one_mul, one_mul] at h4

/-- The transform `∑_{i ≤ j} ε_i d_i` is a martingale with respect to the same filtration. -/
lemma martingale_transform {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → H} (hX : Martingale X ℱ μ)
    (hint : ∀ j, Integrable (X j) μ) (ε : ℕ → ℝ) :
    Martingale (fun j ω => ∑ i ∈ Finset.range (j + 1), ε i • mdiff X i ω) ℱ μ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  have hdm : ∀ i j, i ≤ j → StronglyMeasurable[ℱ j] (mdiff X i) := by
    intro i j hij
    cases i with
    | zero => exact (hX.stronglyAdapted 0).mono (ℱ.mono hij)
    | succ i =>
      exact ((hX.stronglyAdapted (i + 1)).mono (ℱ.mono hij)).sub
        ((hX.stronglyAdapted i).mono (ℱ.mono ((Nat.le_succ i).trans hij)))
  have hdi : ∀ i, Integrable (mdiff X i) μ := by
    intro i
    cases i with
    | zero => exact hint 0
    | succ i => exact (hint (i + 1)).sub (hint i)
  refine martingale_of_condExp_sub_eq_zero_nat (fun j => ?_) (fun j => ?_) fun i => ?_
  · exact Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      (hdm i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_smul (ε i)
  · exact integrable_finsetSum _ fun i _ => (hdi i).smul (ε i)
  · have e : ((fun ω => ∑ k ∈ Finset.range (i + 1 + 1), ε k • mdiff X k ω) -
        fun ω => ∑ k ∈ Finset.range (i + 1), ε k • mdiff X k ω) =
        ε (i + 1) • (X (i + 1) - X i) := by
      funext ω
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_range_succ _ (i + 1),
        add_sub_cancel_left, mdiff]
    rw [e]
    filter_upwards [condExp_smul (ε (i + 1)) (X (i + 1) - X i) (ℱ i) (μ := μ),
      condExp_sub (hint (i + 1)) (hint i) (ℱ i), hX.condExp_ae_eq (Nat.le_succ i),
      hX.condExp_ae_eq (le_refl i)] with ω h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, sub_self, smul_zero, Pi.zero_apply]

private lemma eNorm_rpow_eq_ofReal {F : Type*} [NormedAddCommGroup F] (y : F) {P : ℝ}
    (hP : 0 ≤ P) : ‖y‖ₑ ^ P = ENNReal.ofReal (‖y‖ ^ P) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP]

private lemma eLpNorm_le_of_lintegral {Ω F G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] [NormedAddCommGroup G] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {Y : Ω → F} {Z : Ω → G} (hY : AEStronglyMeasurable Y μ) (hZ : AEStronglyMeasurable Z μ)
    {A c : ℝ} (hA : 0 ≤ A)
    (h : ∫⁻ ω, ‖Y ω‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal A * (ENNReal.ofReal c ^ p.toReal * ∫⁻ ω, ‖Z ω‖ₑ ^ p.toReal ∂μ)) :
    eLpNorm Y p μ ≤
      ENNReal.ofReal (bBG p c A) * eLpNorm Z p μ := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hPi : 0 ≤ 1 / p.toReal := by positivity
  rw [← eLpNorm_rpow_eq hp0 hp hY, ← eLpNorm_rpow_eq hp0 hp hZ] at h
  have h' := ENNReal.rpow_le_rpow h hPi
  rw [ENNReal.mul_rpow_of_nonneg _ _ hPi, ENNReal.mul_rpow_of_nonneg _ _ hPi,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hP.ne',
    ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_one, ← mul_assoc] at h'
  refine h'.trans (mul_le_mul' ?_ le_rfl)
  have hc : ENNReal.ofReal c = ENNReal.ofReal (max c 0) := by
    rcases le_total c 0 with h0 | h0
    · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
    · rw [max_eq_left h0]
  rw [hc, ENNReal.ofReal_rpow_of_nonneg hA hPi, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- Lemma 2.2 for martingales with values in a finite-dimensional real Hilbert space, with an
explicit constant. -/
private lemma square_function_core.{u} {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {c A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ (k : ℕ) (v : ℕ → H),
      A⁻¹ * (∑ j ∈ Finset.range k, ‖v j‖ ^ 2) ^ (p.toReal / 2) ≤
        (∑ t ∈ (Finset.range k).powerset,
          ‖∑ j ∈ Finset.range k, (if j ∈ t then v j else -v j)‖ ^ p.toReal) / 2 ^ k ∧
      (∑ t ∈ (Finset.range k).powerset,
          ‖∑ j ∈ Finset.range k, (if j ∈ t then v j else -v j)‖ ^ p.toReal) / 2 ^ k ≤
        A * (∑ j ∈ Finset.range k, ‖v j‖ ^ 2) ^ (p.toReal / 2))
    (hB : BurkholderBound.{u} p c) {Ω : Type u} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → H} (hX : Martingale X ℱ μ)
    (hL : ∀ j, MemLp (X j) p μ) (J : ℕ) :
    eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ ≤
        ENNReal.ofReal (bBG p c A) *
          eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ∧
      eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ≤
        ENNReal.ofReal (bBG p c A) *
          eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  have hint : ∀ j, Integrable (X j) μ := fun j => (hL j).integrable hp1.le
  obtain ⟨hmX, hmG⟩ := memLp_square_function (J := J) fun j _ => hL j
  simp only [sum_mdiff] at hmX ⊢
  have hd : ∀ j, MemLp (mdiff X j) p μ := by
    intro j
    cases j with
    | zero => exact hL 0
    | succ j => exact (hL (j + 1)).sub (hL j)
  -- the signed sum corresponding to the subset `t`
  let ε : Finset ℕ → ℕ → ℝ := fun t j => if j ∈ t then 1 else -1
  have hε : ∀ t j, ε t j = 1 ∨ ε t j = -1 := by
    intro t j
    by_cases h : j ∈ t
    · exact .inl (ite_eq_left h)
    · exact .inr (ite_eq_right h)
  let S : Finset ℕ → Ω → H := fun t ω => ∑ j ∈ Finset.range (J + 1), ε t j • mdiff X j ω
  have hSeq : ∀ t ω, S t ω =
      ∑ j ∈ Finset.range (J + 1), (if j ∈ t then mdiff X j ω else -mdiff X j ω) := by
    intro t ω
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ t
    · simp only [ε, h, ite_true, one_smul]
    · simp only [ε, h, ite_false, neg_smul, one_smul]
  have hSm : ∀ t j, MemLp (fun ω => ∑ i ∈ Finset.range (j + 1), ε t i • mdiff X i ω) p μ :=
    fun t j => memLp_finsetSum _ fun i _ => (hd i).const_smul (ε t i)
  obtain ⟨C, hC⟩ : ∃ C, C = ENNReal.ofReal c ^ p.toReal := ⟨_, rfl⟩
  have hup : ∀ t, ∫⁻ ω, ‖S t ω‖ₑ ^ p.toReal ∂μ ≤ C * ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ := fun t =>
    hC ▸ lintegral_signed_le hp1 hp hB hX hL J (hε t)
  -- the second inequality: `W_ε² = I`
  have hlow : ∀ t, ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ ≤ C * ∫⁻ ω, ‖S t ω‖ₑ ^ p.toReal ∂μ := by
    intro t
    have h := lintegral_signed_le hp1 hp hB (martingale_transform hX hint (ε t)) (hSm t) J (hε t)
    have e : ∀ ω, ∑ j ∈ Finset.range (J + 1), ε t j •
        mdiff (fun j ω => ∑ i ∈ Finset.range (j + 1), ε t i • mdiff X i ω) j ω = X J ω := by
      intro ω
      rw [← sum_mdiff X J ω]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : mdiff (fun j ω => ∑ i ∈ Finset.range (j + 1), ε t i • mdiff X i ω) j ω =
          ε t j • mdiff X j ω := by
        cases j with
        | zero => simp only [mdiff, zero_add, Finset.sum_range_one]
        | succ j =>
          change ∑ i ∈ Finset.range (j + 1 + 1), ε t i • mdiff X i ω -
            ∑ i ∈ Finset.range (j + 1), ε t i • mdiff X i ω = _
          rw [Finset.sum_range_succ _ (j + 1), add_sub_cancel_left]
      rw [e1, smul_smul]
      rcases hε t j with h | h <;> rw [h] <;> norm_num
    simp only [e] at h
    exact hC ▸ h
  -- Kahane–Khintchine pointwise
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0∞, V = 2 ^ (J + 1) := ⟨_, rfl⟩
  have hV0 : V ≠ 0 := by rw [hV]; exact pow_ne_zero _ two_ne_zero
  have hVt : V ≠ ∞ := by rw [hV]; exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hVr : V = ENNReal.ofReal (2 ^ (J + 1)) := by
    rw [hV, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hGr : ∀ ω, ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal =
      ENNReal.ofReal ((∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2) ^ (p.toReal / 2)) := by
    intro ω
    have h0 : 0 ≤ ∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [eNorm_rpow_eq_ofReal _ hP.le, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      rpow_eq_sq_rpow (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  have hSr : ∀ ω, ∑ t ∈ (Finset.range (J + 1)).powerset, ‖S t ω‖ₑ ^ p.toReal =
      ENNReal.ofReal (∑ t ∈ (Finset.range (J + 1)).powerset, ‖∑ j ∈ Finset.range (J + 1),
        (if j ∈ t then mdiff X j ω else -mdiff X j ω)‖ ^ p.toReal) := by
    intro ω
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _]
    exact Finset.sum_congr rfl fun t _ => by rw [eNorm_rpow_eq_ofReal _ hP.le, hSeq]
  have hK1 : ∀ ω, V * ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal ≤
      ENNReal.ofReal A * ∑ t ∈ (Finset.range (J + 1)).powerset, ‖S t ω‖ₑ ^ p.toReal := by
    intro ω
    have h := (hA (J + 1) fun j => mdiff X j ω).1
    rw [le_div_iff₀ (by positivity), inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hA0] at h
    rw [hGr, hSr, hVr, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA0.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hK2 : ∀ ω, ∑ t ∈ (Finset.range (J + 1)).powerset, ‖S t ω‖ₑ ^ p.toReal ≤
      V * (ENNReal.ofReal A *
        ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal) := by
    intro ω
    have h := (hA (J + 1) fun j => mdiff X j ω).2
    rw [div_le_iff₀ (by positivity)] at h
    rw [hGr, hSr, hVr, ← ENNReal.ofReal_mul hA0.le, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hSae : ∀ t, AEMeasurable (fun ω => ‖S t ω‖ₑ ^ p.toReal) μ := fun t =>
    (hSm t J).aestronglyMeasurable.eNorm.pow_const _
  have hcard : ∀ I : ℝ≥0∞, ∑ _t ∈ (Finset.range (J + 1)).powerset, I = V * I := by
    intro I
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, nsmul_eq_mul, hV]
    push_cast
    rfl
  have hcancel : ∀ {a b : ℝ≥0∞}, V * a ≤ V * b → a ≤ b := by
    intro a b h
    have h' := mul_le_mul' (le_refl V⁻¹) h
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul, one_mul] at h'
  constructor
  · refine eLpNorm_le_of_lintegral hp0 hp hmX.aestronglyMeasurable hmG.aestronglyMeasurable
      hA0.le (hcancel ?_)
    rw [← hC]
    calc V * ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ
        = ∑ _t ∈ (Finset.range (J + 1)).powerset, ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ := (hcard _).symm
      _ ≤ ∑ t ∈ (Finset.range (J + 1)).powerset, C * ∫⁻ ω, ‖S t ω‖ₑ ^ p.toReal ∂μ :=
          Finset.sum_le_sum fun t _ => hlow t
      _ = C * ∫⁻ ω, ∑ t ∈ (Finset.range (J + 1)).powerset, ‖S t ω‖ₑ ^ p.toReal ∂μ := by
          rw [← Finset.mul_sum, lintegral_finsetSum' _ fun t _ => hSae t]
      _ ≤ C * ∫⁻ ω, V * (ENNReal.ofReal A *
            ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal) ∂μ :=
          mul_le_mul' le_rfl (lintegral_mono hK2)
      _ = V * (ENNReal.ofReal A * (C *
            ∫⁻ ω, ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal ∂μ)) := by
          rw [lintegral_const_mul' _ _ hVt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          ring
  · refine eLpNorm_le_of_lintegral hp0 hp hmG.aestronglyMeasurable hmX.aestronglyMeasurable
      hA0.le (hcancel ?_)
    rw [← hC]
    calc V * ∫⁻ ω, ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal ∂μ
        = ∫⁻ ω, V * ‖√(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)‖ₑ ^ p.toReal ∂μ :=
          (lintegral_const_mul' _ _ hVt).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal A *
            ∑ t ∈ (Finset.range (J + 1)).powerset, ‖S t ω‖ₑ ^ p.toReal ∂μ := lintegral_mono hK1
      _ = ENNReal.ofReal A *
            ∑ t ∈ (Finset.range (J + 1)).powerset, ∫⁻ ω, ‖S t ω‖ₑ ^ p.toReal ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum' _ fun t _ => hSae t]
      _ ≤ ENNReal.ofReal A * ∑ _t ∈ (Finset.range (J + 1)).powerset,
            C * ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun t _ => hup t)
      _ = V * (ENNReal.ofReal A * (C * ∫⁻ ω, ‖X J ω‖ₑ ^ p.toReal ∂μ)) := by
          rw [hcard]
          ring

end Core

/-- **Lemma 2.2** (`lem:BG`), from `BurkholderBound p c` and `KhintchineBound p A`.
Let `b = bBG p c A ≥ 1`; the constant depends only on `p, c, A`. For every dimension (finite type
`ι`), every probability space, filtration, length `J` and martingale `X` with values in complex
`ℓ²(ι)` and terms in `L^p`
`b⁻¹ ‖∑_j d_j‖_{L^p(ℓ²)} ≤ ‖(∑_j ‖d_j‖²)^{1/2}‖_p ≤ b ‖∑_j d_j‖_{L^p(ℓ²)}`, `j = 0, …, J`. -/
theorem square_function.{u, v} {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {c A : ℝ}
    (hB : BurkholderBound.{u} p c) (hK : KhintchineBound.{v} p A) : 1 ≤ bBG p c A ∧
    ∀ (ι : Type v) [Fintype ι] (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → EuclideanSpace ℂ ι),
      Martingale X ℱ μ → (∀ j, MemLp (X j) p μ) → ∀ J : ℕ,
      (ENNReal.ofReal (bBG p c A))⁻¹ *
          eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ ≤
        eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ∧
      eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ≤
        ENNReal.ofReal (bBG p c A) *
          eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ := by
  have hb : 1 ≤ bBG p c A := le_max_left _ _
  refine ⟨hb, ?_⟩
  intro ι _ Ω mΩ μ _ ℱ X hX hL J
  obtain ⟨h1, h2⟩ := square_function_core hp1 hp hK.one_le (fun k v => hK ι k v) hB hX hL J
  refine ⟨?_, h2⟩
  have hb0 : ENNReal.ofReal (bBG p c A) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    exact zero_lt_one.trans_le hb
  have h3 := mul_le_mul' (le_refl (ENNReal.ofReal (bBG p c A))⁻¹) h1
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hb0 ENNReal.ofReal_ne_top, one_mul] at h3

/-- Lemma 2.2 for a finite martingale `X_0, …, X_J`: conditions only for indices `≤ J`. The same
two hypotheses and the same constant `bBG p c A` as in `square_function`. -/
theorem square_function_finite.{u, v} {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) {c A : ℝ}
    (hB : BurkholderBound.{u} p c) (hK : KhintchineBound.{v} p A) :
    ∀ (ι : Type v) [Fintype ι] (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (J : ℕ) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → EuclideanSpace ℂ ι),
      (∀ j ≤ J, StronglyMeasurable[ℱ j] (X j)) →
      (∀ i j, i ≤ j → j ≤ J → μ[X j | ℱ i] =ᵐ[μ] X i) → (∀ j ≤ J, MemLp (X j) p μ) →
      (ENNReal.ofReal (bBG p c A))⁻¹ *
          eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ ≤
        eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ∧
      eLpNorm (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2)) p μ ≤
        ENNReal.ofReal (bBG p c A) *
          eLpNorm (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) p μ := by
  intro ι _ Ω mΩ μ _ J ℱ X hs hc hL
  -- extension by the constant `X_J`
  let Y : ℕ → Ω → EuclideanSpace ℂ ι := fun j => X (min j J)
  have hY : Martingale Y ℱ μ := by
    refine ⟨fun j => (hs _ (min_le_right j J)).mono (ℱ.mono (min_le_left j J)),
      fun {i j} hij => ?_⟩
    rcases le_or_gt i J with hi | hi
    · have h1 := hc i (min j J) (le_min hij hi) (min_le_right j J)
      simpa only [Y, min_eq_left hi] using h1
    · have hj : J ≤ j := hi.le.trans hij
      simp only [Y, min_eq_right hi.le, min_eq_right hj]
      rw [condExp_of_stronglyMeasurable (ℱ.le i) ((hs J le_rfl).mono (ℱ.mono hi.le))
        ((hL J le_rfl).integrable hp1.le)]
  have hd : ∀ j ∈ Finset.range (J + 1), mdiff Y j = mdiff X j := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => simp only [mdiff, Y, Nat.zero_min]
    | succ j => simp only [mdiff, Y, min_eq_left hjJ, min_eq_left (Nat.le_of_succ_le hjJ)]
  have h1 := (square_function hp1 hp hB hK).2 ι Ω μ ℱ Y hY (fun j => hL _ (min_le_right j J)) J
  have e1 : (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff Y j ω) =
      fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω :=
    funext fun ω => Finset.sum_congr rfl fun j hj => by rw [hd j hj]
  have e2 : (fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff Y j ω‖ ^ 2)) =
      fun ω => √(∑ j ∈ Finset.range (J + 1), ‖mdiff X j ω‖ ^ 2) :=
    funext fun ω => congrArg _ (Finset.sum_congr rfl fun j hj => by rw [hd j hj])
  rwa [e1, e2] at h1

end SquareFunction

end CharacterBasis
