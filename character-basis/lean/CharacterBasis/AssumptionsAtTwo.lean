import CharacterBasis.RieszLex
import CharacterBasis.SquareFunction

/-!
# The classical inequalities for `p = 2`

The three classical inequalities hold for `p = 2` with constant `1`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-! ## The case `p = 2`

`RieszBound`, `BurkholderBound` and `KhintchineBound` are hypotheses of Lemmas 2.2 and 2.3. For
`p = 2` each of them is proved here directly, with constant `1`. This is a check of the definitions
at one point, and `rieszBound_two` is also used in the proof of `rieszTheorem`. -/

section AssumptionsAtTwo

private lemma norm_sq_sum_fourier (S : Finset ℤ) (a : ℤ → ℂ) :
    ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
      (∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ)))‖ ^ 2 = ∑ k ∈ S, ‖a k‖ ^ 2 := by
  have h := (AddCircle.orthonormal_fourier (T := 1)).inner_sum a a S
  have e : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
      (∑ k ∈ S, a k • (AddCircle.fourier k : C(UnitAddCircle, ℂ))) =
      ∑ k ∈ S, a k • AddCircle.fourierLp (T := 1) 2 k := by
    simp only [map_sum, map_smul]
  have h2 : ∀ k, conj (a k) * a k = ((‖a k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2, ← Complex.ofReal_sum] at h
  rw [e, @norm_sq_eq_re_inner ℂ]
  exact (congrArg RCLike.re h).trans (Complex.ofReal_re _)

/-- Sanity check: `RieszBound` holds for `p = 2` with constant `1` (orthonormality of
characters). -/
theorem rieszBound_two : RieszBound 2 1 := by
  intro S a
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_sum_fourier, norm_sq_sum_fourier]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => sq_nonneg _

/-- Sanity check: `KhintchineBound` holds for `p = 2` with constant `1`: the second
moment is an equality (parallelogram identity). -/
theorem khintchineBound_two.{v} : KhintchineBound.{v} 2 1 := by
  intro ι _ k v
  have h := sum_sign_sq v (Finset.range k) 0
  simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.card_range] at h
  have e : (∑ t ∈ (Finset.range k).powerset,
      ‖∑ j ∈ Finset.range k, (if j ∈ t then v j else -v j)‖ ^ (2 : ℝ≥0∞).toReal) / 2 ^ k =
      ∑ j ∈ Finset.range k, ‖v j‖ ^ 2 := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [h, mul_div_cancel_left₀ _ (by positivity)]
  rw [e, ENNReal.toReal_ofNat, div_self two_ne_zero, Real.rpow_one, inv_one, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- Orthogonality of martingale differences: `∫ (∑_j ε_j d_j)² = ∑_j ∫ d_j²` for `ε_j = ±1`. -/
private lemma integral_sq_signed {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hL : ∀ j, MemLp (X j) 2 μ) {ε : ℕ → ℝ} (hε : ∀ j, ε j = 1 ∨ ε j = -1) (J : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω) ^ 2 ∂μ =
      ∑ j ∈ Finset.range (J + 1), ∫ ω, mdiff X j ω ^ 2 ∂μ := by
  have hint : ∀ j, Integrable (X j) μ := fun j => (hL j).integrable one_le_two
  have hd : ∀ j, MemLp (mdiff X j) 2 μ := by
    intro j
    cases j with
    | zero => exact hL 0
    | succ j => exact (hL (j + 1)).sub (hL j)
  have hsq : ∀ j, ε j ^ 2 = 1 := fun j => by rcases hε j with h | h <;> rw [h] <;> norm_num
  induction J with
  | zero =>
    simp only [zero_add, Finset.sum_range_one]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [mul_pow, hsq, one_mul]
  | succ J ih =>
    obtain ⟨Y, hYdef⟩ : ∃ Y : Ω → ℝ,
        Y = fun ω => ∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω := ⟨_, rfl⟩
    have hYm : StronglyMeasurable[ℱ J] Y := by
      have h := (martingale_transform hX hint ε).stronglyAdapted J
      rw [hYdef]
      exact h
    have hYL : MemLp Y 2 μ := by
      rw [hYdef]
      exact memLp_finsetSum _ fun j _ => (hd j).const_mul (ε j)
    have hYD : Integrable (Y * mdiff X (J + 1)) μ := hYL.integrable_mul (hd (J + 1))
    have hDi : Integrable (mdiff X (J + 1)) μ := (hd (J + 1)).integrable one_le_two
    have hD0 : μ[mdiff X (J + 1) | ℱ J] =ᵐ[μ] 0 := by
      have e : mdiff X (J + 1) = X (J + 1) - X J := rfl
      rw [e]
      filter_upwards [condExp_sub (hint (J + 1)) (hint J) (ℱ J),
        hX.condExp_ae_eq (Nat.le_succ J), hX.condExp_ae_eq (le_refl J)] with ω h2 h3 h4
      rw [h2, Pi.sub_apply, h3, h4, sub_self, Pi.zero_apply]
    have hcross : ∫ ω, Y ω * mdiff X (J + 1) ω ∂μ = 0 := by
      have h1 := integral_condExp (ℱ.le J) (μ := μ) (f := Y * mdiff X (J + 1))
      have h2 : μ[Y * mdiff X (J + 1) | ℱ J] =ᵐ[μ] 0 := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left hYm hYD hDi, hD0] with ω h3 h4
        rw [h3, Pi.mul_apply, h4, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae h2] at h1
      simpa using h1.symm
    have hY2 : Integrable (fun ω => Y ω ^ 2) μ := hYL.integrable_sq
    have hD2 : Integrable (fun ω => mdiff X (J + 1) ω ^ 2) μ := (hd (J + 1)).integrable_sq
    have hYD' : Integrable (fun ω => 2 * ε (J + 1) * (Y ω * mdiff X (J + 1) ω)) μ :=
      hYD.const_mul _
    have e : ∀ ω, (∑ j ∈ Finset.range (J + 1 + 1), ε j * mdiff X j ω) ^ 2 =
        Y ω ^ 2 + 2 * ε (J + 1) * (Y ω * mdiff X (J + 1) ω) + mdiff X (J + 1) ω ^ 2 := by
      intro ω
      rw [Finset.sum_range_succ, hYdef]
      linear_combination mdiff X (J + 1) ω ^ 2 * hsq (J + 1)
    simp only [e]
    have s1 : ∫ ω, (Y ω ^ 2 + 2 * ε (J + 1) * (Y ω * mdiff X (J + 1) ω) +
        mdiff X (J + 1) ω ^ 2) ∂μ =
        ∫ ω, (Y ω ^ 2 + 2 * ε (J + 1) * (Y ω * mdiff X (J + 1) ω)) ∂μ +
          ∫ ω, mdiff X (J + 1) ω ^ 2 ∂μ := integral_add (hY2.add hYD') hD2
    rw [s1, integral_add hY2 hYD', integral_const_mul, hcross, mul_zero, add_zero,
      Finset.sum_range_succ _ (J + 1), ← ih, hYdef]

/-- Sanity check: `BurkholderBound` holds for `p = 2` with constant `1`, in the full
generality of the definition (orthogonality of martingale differences in `L²`). -/
theorem burkholderBound_two.{u} : BurkholderBound.{u} 2 1 := by
  intro Ω mΩ μ _ ℱ X hX hL J ε hε
  have hd : ∀ j, MemLp (mdiff X j) 2 μ := by
    intro j
    cases j with
    | zero => exact hL 0
    | succ j => exact (hL (j + 1)).sub (hL j)
  have h1 := integral_sq_signed hX hL hε J
  have h2 := integral_sq_signed hX hL (ε := fun _ => 1) (fun _ => .inl rfl) J
  simp only [one_mul] at h2
  have m1 : MemLp (fun ω => ∑ j ∈ Finset.range (J + 1), ε j * mdiff X j ω) 2 μ :=
    memLp_finsetSum _ fun j _ => (hd j).const_mul (ε j)
  have m2 : MemLp (fun ω => ∑ j ∈ Finset.range (J + 1), mdiff X j ω) 2 μ :=
    memLp_finsetSum _ fun j _ => hd j
  rw [ENNReal.ofReal_one, one_mul,
    m1.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    m2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [h1, h2]

end AssumptionsAtTwo

end CharacterBasis
