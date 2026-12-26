import VariationCompactGroups.TorusMaximal.Martingales

/-!
# The scales `U_m`, `D_m` and their dilation to a martingale

The counterpart of Lemma 5.1 (`lem:scales`) and Lemma 5.2 (`lem:anchor`) of `maximal-inequality`,
for ABSTRACT symbols `φ_1, …, φ_L` on `ℤ^n` (`Scales φ L`): each is the Fourier transform of a
probability measure, is even, takes values in `[0, 1]`, and they have a common finite support. Thus
the scales may come from trees of different dimensions. The proof of the dilation is in
`TorusBasis.CharacterBasis` (section `Walk`); here it is only packaged into the structure
`Dilation`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusMaximal

open TorusBasis

open private nproc shift preFiltration condExp_nproc_last
  stronglyMeasurable_nproc integral_nproc_shift lintegral_shift
  integrable_pi_of_continuous continuous_nproc continuous_shift walkZ
  nproc_last walkZ_shift continuous_walkZ mult_sum mult_eq_sum
  mult_congr_ae integral_mult_mul_conj span_charN_topologicalClosure
  integrable_of_continuous from VariationCompactGroups.TorusBasis.CharacterBasis

section Symbols

variable {n : ℕ} (φ : ℕ → (Fin n → ℤ) → ℝ) (L : ℕ)

/-- The symbol `U_m = ∏_{l=m}^L Φ_l²` for `m ≥ 1`, `U_0 = 0`. (For `m > L` the product is empty, so
`U_m = 1`; only `m ≤ L` is used, and in proofs also `U_{L+1} = 1`.) -/
def symU (m : ℕ) (x : Fin n → ℤ) : ℝ := if m = 0 then 0 else ∏ l ∈ Finset.Icc m L, φ l x ^ 2

/-- The symbol `D_m = U_m - U_{m-1}` for `1 ≤ m ≤ L`, `D_0 = D_{L+1} = 0`. -/
def symD (m : ℕ) (x : Fin n → ℤ) : ℝ :=
  if 1 ≤ m ∧ m ≤ L then symU φ L m x - symU φ L (m - 1) x else 0

/-- The properties of the symbols `Φ_l` used in the dilation. -/
structure Scales : Prop where
  /-- `φ_l` is the Fourier transform of a probability measure. -/
  meas : ∃ μ : ℕ → Measure (Fin n → UnitAddCircle), (∀ l, IsProbabilityMeasure (μ l)) ∧
    ∀ l, 1 ≤ l → l ≤ L → ∀ y, ∫ θ, charN y θ ∂μ l = (φ l y : ℂ)
  even : ∀ l y, φ l (-y) = φ l y
  fin : ∃ B : Finset (Fin n → ℤ), ∀ l, 1 ≤ l → l ≤ L → ∀ y ∉ B, φ l y = 0
  nonneg : ∀ l y, 0 ≤ φ l y
  le_one : ∀ l y, φ l y ≤ 1

variable {φ L}

theorem symU_zero (x : Fin n → ℤ) : symU φ L 0 x = 0 := by simp only [symU, ite_true]

theorem symD_of_mem {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ L) (x : Fin n → ℤ) :
    symD φ L m x = symU φ L m x - symU φ L (m - 1) x := by
  rw [symD, ite_eq_left ⟨h1, hL⟩]

theorem symU_last (x : Fin n → ℤ) : symU φ L (L + 1) x = 1 := by
  rw [symU, ite_eq_right (Nat.succ_ne_zero L), Finset.Icc_eq_empty (by omega), Finset.prod_empty]

theorem Scales.symU_nonneg (_ : Scales φ L) (m : ℕ) (x : Fin n → ℤ) : 0 ≤ symU φ L m x := by
  unfold symU
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem Scales.symU_le_one (h : Scales φ L) (m : ℕ) (x : Fin n → ℤ) : symU φ L m x ≤ 1 := by
  unfold symU
  split_ifs
  · exact zero_le_one
  · exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _)
      fun l _ => pow_le_one₀ (h.nonneg l x) (h.le_one l x)

/-- `U_m = Φ_m² U_{m+1}` for `1 ≤ m ≤ L`. -/
theorem symU_eq_mul {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ L) (x : Fin n → ℤ) :
    symU φ L m x = φ m x ^ 2 * symU φ L (m + 1) x := by
  have hI : Finset.Icc m L = insert m (Finset.Icc (m + 1) L) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  simp only [symU, show m ≠ 0 by omega, show m + 1 ≠ 0 by omega, ite_false]
  rw [hI, Finset.prod_insert (by simp)]

theorem Scales.symU_mono (h : Scales φ L) (x : Fin n → ℤ) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ L + 1) : symU φ L j x ≤ symU φ L k x := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine (ih (by omega)).trans ?_
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [symU_zero]
      exact h.symU_nonneg _ x
    · rw [symU_eq_mul h0 (by omega)]
      exact mul_le_of_le_one_left (h.symU_nonneg _ x)
        (pow_le_one₀ (h.nonneg k x) (h.le_one k x))

theorem Scales.symD_mem_Icc (h : Scales φ L) (m : ℕ) (x : Fin n → ℤ) :
    0 ≤ symD φ L m x ∧ symD φ L m x ≤ 1 := by
  unfold symD
  split_ifs with hm
  · have h1 := h.symU_mono x (Nat.sub_le m 1) (by omega)
    exact ⟨by linarith, by linarith [h.symU_le_one m x, h.symU_nonneg (m - 1) x]⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The symbols `U_m`, `D_m`, `m ≤ L`, have a common finite support. -/
theorem Scales.exists_support (h : Scales φ L) : ∃ B : Finset (Fin n → ℤ),
    (∀ m ≤ L, ∀ y ∉ B, symU φ L m y = 0) ∧ ∀ m, ∀ y ∉ B, symD φ L m y = 0 := by
  obtain ⟨B, hB⟩ := h.fin
  have hU : ∀ m ≤ L, ∀ y ∉ B, symU φ L m y = 0 := by
    intro m hm y hy
    unfold symU
    split_ifs with h0
    · rfl
    · refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) ?_
      rw [hB m (by omega) hm y hy]
      norm_num
  refine ⟨B, hU, fun m y hy => ?_⟩
  unfold symD
  split_ifs with hm
  · rw [hU m hm.2 y hy, hU (m - 1) (by omega) y hy, sub_zero]
  · rfl

end Symbols

/-! ## Dilation -/

/-- A dilation of the sequence `U_0, U_1, …` for continuous functions on `𝕋^n`: a martingale `X` on
a probability space `Ω`, whose last term `X_L` has the same distribution of modulus as `f`, and an
averaging `J^*` (`(J^* V)(z) = ∫ V(σ z ω) dμ(ω)`) with `J^* X_j = U_j`. -/
structure Dilation {n : ℕ} (L : ℕ) (f : C(Fin n → UnitAddCircle, ℂ))
    (U : ℕ → C(Fin n → UnitAddCircle, ℂ)) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  ℱ : Filtration ℕ mΩ
  X : ℕ → Ω → ℂ
  σ : (Fin n → UnitAddCircle) → Ω → Ω
  mart : Martingale X ℱ μ
  memLp : ∀ (p : ℝ≥0∞) (j : ℕ), MemLp (X j) p μ
  last : ∀ P : ℝ, ∫⁻ ω, ‖X L ω‖ₑ ^ P ∂μ = ∫⁻ z, ‖f z‖ₑ ^ P ∂haarN n
  meas_σ : ∀ z, Measurable (σ z)
  lintegral_σ : ∀ G : Ω → ℝ≥0∞, Measurable G → ∫⁻ z, ∫⁻ ω, G (σ z ω) ∂μ ∂haarN n = ∫⁻ ω, G ω ∂μ
  int_σ : ∀ j z, Integrable (fun ω => X j (σ z ω)) μ
  avg : ∀ j z, ∫ ω, X j (σ z ω) ∂μ = U j z

theorem prod_eq_symU {n L : ℕ} (φ : ℕ → (Fin n → ℤ) → ℝ) {j : ℕ} (y : Fin n → ℤ) :
    ∏ i : Fin L, (if (i : ℕ) + 1 ≤ j then 1 else φ (i + 1) y ^ 2) = symU φ L (j + 1) y := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i + 1 ≤ j then 1 else φ (i + 1) y ^ 2) L,
    Finset.range_eq_Ico, Finset.prod_Ico_add' (fun l => if l ≤ j then 1 else φ l y ^ 2) 0 L 1,
    symU, ite_eq_right (Nat.succ_ne_zero j)]
  have h : ∀ l, (if l ≤ j then (1 : ℝ) else φ l y ^ 2) =
      if ¬ l ≤ j then φ l y ^ 2 else 1 := fun l => by split_ifs <;> rfl
  simp only [h]
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- **Existence of the dilation** (proof of Lemma 5.1) for a polynomial `f`. -/
theorem Scales.dilation {n L : ℕ} {φ : ℕ → (Fin n → ℤ) → ℝ} (h : Scales φ L)
    {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) :
    Nonempty (Dilation L f fun j => mult (symU φ L (j + 1)) f) := by
  obtain ⟨S, b, rfl⟩ := hf
  obtain ⟨m, hm, hmφ⟩ := h.meas
  let μ : Fin (L + 1) → Measure (Fin n → UnitAddCircle) := Fin.cons (haarN n) fun i => m (i + 1)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact inferInstanceAs (IsProbabilityMeasure (haarN n))
    · exact hm _
  have h0 : μ 0 = haarN n := rfl
  have ha : ∀ i : Fin L, ∀ y, ∫ θ, charN y θ ∂μ i.succ = (φ (i + 1) y : ℂ) := fun i y =>
    hmφ (i + 1) (by omega) (by omega) y
  have hNc : ∀ j, Continuous (nproc (L := L) φ S b j) := continuous_nproc φ S b
  have hsc : ∀ z, Continuous fun ω : Fin (L + 1) → Fin n → UnitAddCircle => shift z ω := fun z =>
    continuous_shift.comp (continuous_const.prodMk continuous_id)
  have hbor : BorelSpace (Fin (L + 1) → Fin n → UnitAddCircle) := Pi.borelSpace
  have hNL : ∀ (p : ℝ≥0∞) (j : ℕ), MemLp (nproc (L := L) φ S b j) p (Measure.pi μ) := fun p j =>
    MemLp.of_bound (hNc j).aestronglyMeasurable
      ‖(⟨_, hNc j⟩ : C(Fin (L + 1) → Fin n → UnitAddCircle, ℂ))‖
      (.of_forall fun ω => ContinuousMap.norm_coe_le_norm ⟨_, hNc j⟩ ω)
  have hfc := (∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)).continuous
  exact ⟨{
    Ω := Fin (L + 1) → Fin n → UnitAddCircle
    mΩ := MeasurableSpace.pi
    μ := Measure.pi μ
    prob := inferInstance
    ℱ := preFiltration n L
    X := nproc φ S b
    σ := shift
    mart := ⟨fun j => stronglyMeasurable_nproc S b j, fun {i j} hij =>
      (condExp_congr_ae (condExp_nproc_last μ ha h.even S b j).symm).trans
        ((condExp_condExp_of_le ((preFiltration n L).mono hij) ((preFiltration n L).le j)).trans
          (condExp_nproc_last μ ha h.even S b i))⟩
    memLp := hNL
    last := fun P => by
      simp only [nproc_last]
      rw [← lintegral_shift μ h0 (Φ := fun ω =>
        ‖(∑ y ∈ S, b y • charN y : C(Fin n → UnitAddCircle, ℂ)) (walkZ ω)‖ₑ ^ P)
        ((hfc.comp continuous_walkZ).measurable.eNorm.pow_const _)]
      simp only [walkZ_shift, lintegral_const, measure_univ, mul_one]
    meas_σ := fun z => (hsc z).measurable
    lintegral_σ := fun G hG => lintegral_shift μ h0 hG
    int_σ := fun j z => integrable_pi_of_continuous μ ((hNc j).comp (hsc z))
    avg := fun j z => by
      rw [integral_nproc_shift μ ha S b j z]
      simp only [prod_eq_symU] }⟩

namespace Dilation

variable {n L : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} {U : ℕ → C(Fin n → UnitAddCircle, ℂ)}
  (𝒟 : Dilation L f U)

attribute [instance] Dilation.mΩ Dilation.prob

theorem measurable_X (j : ℕ) : Measurable (𝒟.X j) :=
  ((𝒟.mart.stronglyAdapted j).mono (𝒟.ℱ.le j)).measurable

theorem nrm_last (P : ℝ) :
    nrm P 𝒟.μ (fun ω => ‖𝒟.X L ω‖ₑ) = nrm P (haarN n) fun z => ‖f z‖ₑ := by
  rw [nrm, nrm, 𝒟.last]

/-- **`J^*` is a contraction** (Jensen): if `W(z) ≤ ∫ G(σ z ω) dμ(ω)`, then `‖W‖_P ≤ ‖G‖_P`. -/
theorem nrm_le {P : ℝ} (hP : 1 ≤ P) {G : 𝒟.Ω → ℝ≥0∞} (hG : Measurable G)
    {W : (Fin n → UnitAddCircle) → ℝ≥0∞} (hW : ∀ z, W z ≤ ∫⁻ ω, G (𝒟.σ z ω) ∂𝒟.μ) :
    nrm P (haarN n) W ≤ nrm P 𝒟.μ G := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  refine nrm_le_of_lintegral_le hP0 ?_
  rw [← 𝒟.lintegral_σ (fun ω => G ω ^ P) (hG.pow_const P)]
  refine lintegral_mono fun z => ?_
  have hGz : Measurable fun ω => G (𝒟.σ z ω) := hG.comp (𝒟.meas_σ z)
  have h1 : ∫⁻ ω, G (𝒟.σ z ω) ∂𝒟.μ ≤ (∫⁻ ω, G (𝒟.σ z ω) ^ P ∂𝒟.μ) ^ (1 / P) := by
    have h2 := eLpNorm'_le_eLpNorm'_of_exponent_le (f := fun ω => G (𝒟.σ z ω)) one_pos hP 𝒟.μ
      hGz.aestronglyMeasurable
    simpa only [eLpNorm'_eq_lintegral_eNorm, ENNReal.rpow_one, one_div, inv_one, eNorm_eq_self]
      using h2
  calc W z ^ P ≤ ((∫⁻ ω, G (𝒟.σ z ω) ^ P ∂𝒟.μ) ^ (1 / P)) ^ P :=
        ENNReal.rpow_le_rpow ((hW z).trans h1) hP0.le
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hP0.ne', ENNReal.rpow_one]

theorem int_mdiff (j : ℕ) (z : Fin n → UnitAddCircle) :
    Integrable (fun ω => mdiff 𝒟.X j (𝒟.σ z ω)) 𝒟.μ := by
  cases j with
  | zero => exact 𝒟.int_σ 0 z
  | succ j => exact (𝒟.int_σ (j + 1) z).sub (𝒟.int_σ j z)

theorem avg_mdiff (j : ℕ) (z : Fin n → UnitAddCircle) :
    ∫ ω, mdiff 𝒟.X j (𝒟.σ z ω) ∂𝒟.μ = mdiff (fun j z => U j z) j z := by
  cases j with
  | zero => exact 𝒟.avg 0 z
  | succ j =>
    simp only [mdiff]
    rw [integral_sub (𝒟.int_σ (j + 1) z) (𝒟.int_σ j z), 𝒟.avg, 𝒟.avg]

theorem measurable_mdiff (j : ℕ) : Measurable (mdiff 𝒟.X j) := by
  cases j with
  | zero => exact 𝒟.measurable_X 0
  | succ j => exact (𝒟.measurable_X (j + 1)).sub (𝒟.measurable_X j)

end Dilation

end TorusMaximal
