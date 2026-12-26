import Batteries.Tactic.OpenPrivate
import VariationCompactGroups.TorusMaximal.Martingales
import VariationCompactGroups.GroupBasis.Transference

/-!
# Positive part: dilation of scales on a general measurable group

A generalization of `TorusMaximal.Scales` (Lemma E.6 of `variation-compact-groups.tex`) from the
torus `𝕋^n` to an arbitrary measurable group `X` with an invariant probability measure and a
system of characters. No topology.

* `Uklad μ χ`: a system of characters, additive also in the argument;
* `symU, symD, symDt`: the symbols `U_m`, `D_m`, `D̃_m`;
* `Skale μ χ φ L`: the symbols `φ_1, …, φ_L` are transforms of probability measures, even,
  with values in `[0, 1]`;
* `mulp χ σ T a`: the multiplier with symbol `σ` on the polynomial `∑_{y ∈ T} a_y χ_y`;
* `Dyl`: dilation of a sequence of functions to a martingale; `Skale.dilation`: existence.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CompactVariation

open TorusBasis TorusMaximal

/-! ## Statements -/

section Definicje

variable {X I : Type} [MeasurableSpace X]

/-- A system of characters on the group `X`: `GroupBasis.CharSystem` and additivity in the
argument. -/
structure Uklad [AddCommGroup X] [AddCommGroup I] (μ : Measure X) (χ : I → X → ℂ) : Prop
    extends GroupBasis.CharSystem μ χ where
  map_add_arg : ∀ i x x', χ i (x + x') = χ i x * χ i x'

/-- The symbol `U_m = ∏_{l=m}^L φ_l²` for `m ≥ 1`, `U_0 = 0`; `U_{L+1} = 1`. -/
def symU (φ : ℕ → I → ℝ) (L m : ℕ) (y : I) : ℝ :=
  if m = 0 then 0 else ∏ l ∈ Finset.Icc m L, φ l y ^ 2

/-- The symbol `D_m = U_m - U_{m-1}` for `1 ≤ m ≤ L`, and `0` otherwise. -/
def symD (φ : ℕ → I → ℝ) (L m : ℕ) (y : I) : ℝ :=
  if 1 ≤ m ∧ m ≤ L then symU φ L m y - symU φ L (m - 1) y else 0

/-- The symbol `D̃_m = D_{m-1} + D_m + D_{m+1}`. -/
def symDt (φ : ℕ → I → ℝ) (L m : ℕ) (y : I) : ℝ :=
  symD φ L (m - 1) y + symD φ L m y + symD φ L (m + 1) y

/-- The properties of the symbols `φ_1, …, φ_L` used in the dilation. (Finite support is not
needed.) The argument `μ` does not occur in the fields; it is part of the signature
`Skale μ χ φ L`. -/
structure Skale [AddCommGroup I] (μ : Measure X) (χ : I → X → ℂ) (φ : ℕ → I → ℝ) (L : ℕ) :
    Prop where
  /-- `φ_l` is the Fourier transform of a probability measure. -/
  meas : ∀ l, 1 ≤ l → l ≤ L → ∃ ν : Measure X, IsProbabilityMeasure ν ∧
    ∀ y, ∫ x, χ y x ∂ν = (φ l y : ℂ)
  even : ∀ l y, φ l (-y) = φ l y
  nonneg : ∀ l y, 0 ≤ φ l y
  le_one : ∀ l y, φ l y ≤ 1

/-- The multiplier with symbol `σ` on a polynomial: `∑_{y ∈ T} σ(y) a_y χ_y`. For `σ = 1` this is
the polynomial itself. -/
def mulp (χ : I → X → ℂ) (σ : I → ℝ) (T : Finset I) (a : I → ℂ) (x : X) : ℂ :=
  ∑ y ∈ T, (σ y : ℂ) * a y * χ y x

/-- A dilation of the sequence `U_0, U_1, …` of functions on `X`: a martingale `N` on a probability
space `Ω`, whose last term `N_L` has modulus with the same distribution as that of `f`, and an
averaging `(J^* V)(z) = ∫ V(σ z ω) dν(ω)` with `J^* N_j = U_j`. The counterpart of
`TorusMaximal.Dilation`. -/
structure Dyl (μ : Measure X) (L : ℕ) (f : X → ℂ) (U : ℕ → X → ℂ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  ν : Measure Ω
  prob : IsProbabilityMeasure ν
  ℱ : Filtration ℕ mΩ
  N : ℕ → Ω → ℂ
  σ : X → Ω → Ω
  mart : Martingale N ℱ ν
  memLp : ∀ (p : ℝ≥0∞) (j : ℕ), MemLp (N j) p ν
  last : ∀ P : ℝ, ∫⁻ ω, ‖N L ω‖ₑ ^ P ∂ν = ∫⁻ z, ‖f z‖ₑ ^ P ∂μ
  meas_σ : ∀ z, Measurable (σ z)
  lintegral_σ : ∀ G : Ω → ℝ≥0∞, Measurable G → ∫⁻ z, ∫⁻ ω, G (σ z ω) ∂ν ∂μ = ∫⁻ ω, G ω ∂ν
  int_σ : ∀ j z, Integrable (fun ω => N j (σ z ω)) ν
  avg : ∀ j z, ∫ ω, N j (σ z ω) ∂ν = U j z

end Definicje

/-! ## Calculus of symbols -/

section Symbole

variable {I : Type} {φ : ℕ → I → ℝ} {L : ℕ}

theorem symU_zero (y : I) : symU φ L 0 y = 0 := by simp only [symU, ite_true]

theorem symD_of_mem {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ L) (y : I) :
    symD φ L m y = symU φ L m y - symU φ L (m - 1) y := by
  rw [symD, ite_eq_left ⟨h1, hL⟩]

theorem symU_last (y : I) : symU φ L (L + 1) y = 1 := by
  rw [symU, ite_eq_right (Nat.succ_ne_zero L), Finset.Icc_eq_empty (by omega), Finset.prod_empty]

theorem symD_zero : symD φ L 0 = fun _ => 0 := by
  funext y
  rw [symD, ite_eq_right (by omega)]

theorem symD_succ_L : symD φ L (L + 1) = fun _ => 0 := by
  funext y
  rw [symD, ite_eq_right (by omega)]

theorem symU_nonneg (m : ℕ) (y : I) : 0 ≤ symU φ L m y := by
  unfold symU
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun _ _ => sq_nonneg _

/-- `U_m = φ_m² U_{m+1}` for `1 ≤ m ≤ L`. -/
theorem symU_eq_mul {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ L) (y : I) :
    symU φ L m y = φ m y ^ 2 * symU φ L (m + 1) y := by
  have hI : Finset.Icc m L = insert m (Finset.Icc (m + 1) L) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  simp only [symU, show m ≠ 0 by omega, show m + 1 ≠ 0 by omega, ite_false]
  rw [hI, Finset.prod_insert (by simp)]

theorem prod_eq_symU {j : ℕ} (y : I) :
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

variable {X : Type} [MeasurableSpace X] [AddCommGroup I] {μ : Measure X} {χ : I → X → ℂ}

theorem Skale.symU_le_one (h : Skale μ χ φ L) (m : ℕ) (y : I) : symU φ L m y ≤ 1 := by
  unfold symU
  split_ifs
  · exact zero_le_one
  · exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _)
      fun l _ => pow_le_one₀ (h.nonneg l y) (h.le_one l y)

theorem Skale.symU_mono (h : Skale μ χ φ L) (y : I) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ L + 1) :
    symU φ L j y ≤ symU φ L k y := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine (ih (by omega)).trans ?_
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [symU_zero]
      exact symU_nonneg _ y
    · rw [symU_eq_mul h0 (by omega)]
      exact mul_le_of_le_one_left (symU_nonneg _ y)
        (pow_le_one₀ (h.nonneg k y) (h.le_one k y))

theorem Skale.symD_mem_Icc (h : Skale μ χ φ L) (m : ℕ) (y : I) :
    0 ≤ symD φ L m y ∧ symD φ L m y ≤ 1 := by
  unfold symD
  split_ifs with hm
  · have h1 := h.symU_mono y (Nat.sub_le m 1) (by omega)
    exact ⟨by linarith, by linarith [h.symU_le_one m y, symU_nonneg (φ := φ) (L := L) (m - 1) y]⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem Skale.symU_even (h : Skale μ χ φ L) (m : ℕ) (y : I) : symU φ L m (-y) = symU φ L m y := by
  simp only [symU, h.even]

theorem Skale.symD_even (h : Skale μ χ φ L) (m : ℕ) (y : I) : symD φ L m (-y) = symD φ L m y := by
  simp only [symD, h.symU_even]

end Symbole

/-! ## Multipliers on polynomials -/

section Mnozniki

variable {X I : Type} {χ : I → X → ℂ} (T : Finset I) (a : I → ℂ)

theorem mulp_one (x : X) : mulp χ 1 T a x = ∑ y ∈ T, a y * χ y x := by
  simp [mulp]

theorem mulp_zero_symbol (x : X) : mulp χ (fun _ => 0) T a x = 0 := by
  simp [mulp]

theorem mulp_sub_symbol (σ τ : I → ℝ) (x : X) :
    mulp χ (fun y => σ y - τ y) T a x = mulp χ σ T a x - mulp χ τ T a x := by
  simp only [mulp, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by push_cast; ring

theorem mulp_add_symbol (σ τ : I → ℝ) (x : X) :
    mulp χ (fun y => σ y + τ y) T a x = mulp χ σ T a x + mulp χ τ T a x := by
  simp only [mulp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by push_cast; ring

theorem measurable_mulp [MeasurableSpace X] (hm : ∀ i, Measurable (χ i)) (σ : I → ℝ) :
    Measurable (mulp χ σ T a) :=
  Finset.measurable_fun_sum _ fun y _ => (hm y).const_mul _

theorem norm_mulp_le (h1 : ∀ i x, ‖χ i x‖ = 1) (σ : I → ℝ) (x : X) :
    ‖mulp χ σ T a x‖ ≤ ∑ y ∈ T, ‖(σ y : ℂ) * a y‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul, h1, mul_one]

theorem memLp_mulp [MeasurableSpace X] (hm : ∀ i, Measurable (χ i)) (h1 : ∀ i x, ‖χ i x‖ = 1)
    (σ : I → ℝ) (p : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasure μ] : MemLp (mulp χ σ T a) p μ :=
  MemLp.of_bound (measurable_mulp T a hm σ).aestronglyMeasurable _
    (.of_forall (norm_mulp_le T a h1 σ))

end Mnozniki

/-! ## A martingale in independent variables

`Ω = X^{L+1}` with the product measure `μ_0 ⊗ … ⊗ μ_L`; the coordinate `ω_0` is `W`, and `ω_l`
is `ξ_l`, `1 ≤ l ≤ L`. The proofs are as in section `Walk` of `TorusBasis.CharacterBasis`; in place
of continuity there is measurability and boundedness. -/

section Walk

variable {X : Type} [MeasurableSpace X] {L : ℕ}

private def idxLE (L j : ℕ) : Finset (Fin (L + 1)) := Finset.univ.filter fun i => (i : ℕ) ≤ j

private def preMap (X : Type) (L j : ℕ) (ω : Fin (L + 1) → X) : idxLE L j → X := fun i => ω i

private lemma measurable_preMap (L j : ℕ) : Measurable (preMap X L j) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : Fin (L + 1))

/-- The filtration of "first coordinates": `ℱ_j = σ(W, ξ_1, …, ξ_j)`. -/
private def preFiltration (X : Type) [MeasurableSpace X] (L : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin (L + 1) → X)) where
  seq j := MeasurableSpace.comap (preMap X L j) inferInstance
  mono' := by
    rintro i j hij _ ⟨B, hB, rfl⟩
    have hsub : ∀ k ∈ idxLE L i, k ∈ idxLE L j := fun k hk => by
      simp only [idxLE, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
    have hr : Measurable fun (u : idxLE L j → X) (k : idxLE L i) => u ⟨k, hsub k k.property⟩ :=
      Measurable.of_eval fun k => measurable_pi_apply _
    exact ⟨_, hr hB, rfl⟩
  le' j := (measurable_preMap L j).comap_le

variable (μs : Fin (L + 1) → Measure X) [∀ i, IsProbabilityMeasure (μs i)]

/-- Conditional expectation of a product of functions of separate variables: the later variables
are integrated out. -/
private lemma condExp_prod (F : Fin (L + 1) → X → ℂ) (hFm : ∀ i, Measurable (F i))
    (hF1 : ∀ i x, ‖F i x‖ ≤ 1) (j : ℕ) :
    (Measure.pi μs)[fun ω => ∏ i, F i (ω i) | preFiltration X L j] =ᵐ[Measure.pi μs]
      fun ω => ∏ i : Fin (L + 1), if (i : ℕ) ≤ j then F i (ω i) else ∫ θ, F i θ ∂μs i := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = idxLE L j := ⟨_, rfl⟩
  have hmem : ∀ i : Fin (L + 1), i ∈ S ↔ (i : ℕ) ≤ j := fun i => by
    rw [hS]
    simp only [idxLE, Finset.mem_filter, Finset.mem_univ, true_and]
  let a : (Fin (L + 1) → X) → ℂ := fun ω => ∏ i ∈ S, F i (ω i)
  let b : (Fin (L + 1) → X) → ℂ := fun ω => ∏ i ∈ Sᶜ, F i (ω i)
  have hab : (fun ω => ∏ i, F i (ω i)) = fun ω => ContinuousLinearMap.mul ℝ ℂ (a ω) (b ω) := by
    funext ω
    exact (Finset.prod_mul_prod_compl S fun i => F i (ω i)).symm
  have ham' : Measurable a := Finset.measurable_fun_prod _ fun i _ =>
    (hFm i).comp (measurable_pi_apply i)
  have hbm' : Measurable b := Finset.measurable_fun_prod _ fun i _ =>
    (hFm i).comp (measurable_pi_apply i)
  have hprod1 : ∀ (s : Finset (Fin (L + 1))) (ω : Fin (L + 1) → X), ‖∏ i ∈ s, F i (ω i)‖ ≤ 1 := by
    intro s ω
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hF1 _ _
  have hbint' : Integrable b (Measure.pi μs) :=
    Integrable.of_bound hbm'.aestronglyMeasurable 1 (.of_forall fun ω => hprod1 _ ω)
  have habint : Integrable (fun ω => ContinuousLinearMap.mul ℝ ℂ (a ω) (b ω)) (Measure.pi μs) := by
    refine Integrable.of_bound (ham'.mul hbm').aestronglyMeasurable 1 (.of_forall fun ω => ?_)
    rw [ContinuousLinearMap.mul_apply', norm_mul]
    exact (mul_le_mul (hprod1 _ ω) (hprod1 _ ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have ham : StronglyMeasurable[preFiltration X L j] a := by
    have hc : Measurable fun u : idxLE L j → X => ∏ i : idxLE L j, F i (u i) :=
      Finset.measurable_fun_prod _ fun i _ => (hFm i).comp (measurable_pi_apply i)
    have e : a = (fun u : idxLE L j → X => ∏ i : idxLE L j, F i (u i)) ∘ preMap X L j := by
      funext ω
      simp only [a, hS, Function.comp, preMap]
      exact (Finset.prod_coe_sort (idxLE L j) fun i => F i (ω i)).symm
    rw [e]
    exact hc.stronglyMeasurable.comp_measurable (comap_measurable _)
  let r : (Fin (L + 1) → X) → (Sᶜ : Finset (Fin (L + 1))) → X := fun ω i => ω i
  have hbm : StronglyMeasurable[MeasurableSpace.comap r inferInstance] b := by
    have hc : Measurable fun u : (Sᶜ : Finset (Fin (L + 1))) → X =>
        ∏ i : (Sᶜ : Finset (Fin (L + 1))), F i (u i) :=
      Finset.measurable_fun_prod _ fun i _ => (hFm i).comp (measurable_pi_apply i)
    have e : b = (fun u : (Sᶜ : Finset (Fin (L + 1))) → X =>
        ∏ i : (Sᶜ : Finset (Fin (L + 1))), F i (u i)) ∘ r := by
      funext ω
      simp only [b, Function.comp, r]
      exact (Finset.prod_coe_sort Sᶜ fun i => F i (ω i)).symm
    rw [e]
    exact hc.stronglyMeasurable.comp_measurable (comap_measurable _)
  have hind : ProbabilityTheory.Indep (MeasurableSpace.comap r inferInstance)
      (preFiltration X L j) (Measure.pi μs) := by
    have h1 : ProbabilityTheory.iIndepFun
        (fun (i : Fin (L + 1)) (ω : Fin (L + 1) → X) => ω i) (Measure.pi μs) :=
      ProbabilityTheory.iIndepFun_pi (X := fun _ θ => θ) fun i => aemeasurable_id
    have h2 := h1.indepFun_finset Sᶜ (idxLE L j) (by rw [← hS]; exact disjoint_compl_left)
      fun i => measurable_pi_apply i
    exact (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mp h2
  have hrm : Measurable r := Measurable.of_eval fun i => measurable_pi_apply (i : Fin (L + 1))
  have hb1 := condExp_indep_eq (μ := Measure.pi μs) hrm.comap_le ((preFiltration X L).le j)
    hbm hind
  have hbint : ∫ ω, b ω ∂Measure.pi μs =
      ∏ i : Fin (L + 1), if (i : ℕ) ≤ j then (1 : ℂ) else ∫ θ, F i θ ∂μs i := by
    have e : ∀ ω, b ω = ∏ i : Fin (L + 1),
        (if (i : ℕ) ≤ j then (1 : X → ℂ) else F i) (ω i) := by
      intro ω
      rw [← Finset.prod_mul_prod_compl S]
      rw [Finset.prod_eq_one fun i hi => ?_, one_mul]
      · exact Finset.prod_congr rfl fun i hi => by
          rw [ite_eq_right fun h => Finset.mem_compl.mp hi ((hmem i).mpr h)]
      · rw [ite_eq_left ((hmem i).mp hi)]
        rfl
    simp only [e]
    rw [integral_fintype_prod_eq_prod fun (i : Fin (L + 1)) (θ : X) =>
      (if (i : ℕ) ≤ j then (1 : X → ℂ) else F i) θ]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · simp
    · rfl
  rw [hab]
  have h3 := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) ham
    habint hbint'
  filter_upwards [h3, hb1] with ω h4 h5
  rw [h4, h5, hbint]
  simp only [ContinuousLinearMap.mul_apply', a]
  rw [← Finset.prod_mul_prod_compl S
      fun i : Fin (L + 1) => if (i : ℕ) ≤ j then F i (ω i) else ∫ θ, F i θ ∂μs i,
    ← Finset.prod_mul_prod_compl S
      fun i : Fin (L + 1) => if (i : ℕ) ≤ j then (1 : ℂ) else ∫ θ, F i θ ∂μs i,
    Finset.prod_eq_one (s := S) fun i hi => ite_eq_left ((hmem i).mp hi), one_mul]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => (ite_eq_left ((hmem i).mp hi)).symm
  · refine Finset.prod_congr rfl fun i hi => ?_
    have h : ¬ (i : ℕ) ≤ j := fun h => Finset.mem_compl.mp hi ((hmem i).mpr h)
    rw [ite_eq_right h, ite_eq_right h]

variable [AddCommGroup X]

/-- `Z_0 = W - ξ_1 - … - ξ_L`. -/
private def walkZ (ω : Fin (L + 1) → X) : X := ω 0 - ∑ i : Fin L, ω i.succ

/-- The shift: `W := z + ξ_1 + … + ξ_L`, that is, `Z_0 = z`. -/
private def shift (z : X) (ω : Fin (L + 1) → X) : Fin (L + 1) → X :=
  Fin.cons (z + ∑ i : Fin L, ω i.succ) fun i => ω i.succ

private lemma walkZ_shift (z : X) (ω : Fin (L + 1) → X) : walkZ (shift z ω) = z := by
  simp only [walkZ, shift, Fin.cons_zero, Fin.cons_succ, add_sub_cancel_right]

variable [MeasurableAdd₂ X]

private lemma measurable_walkZ [MeasurableNeg X] : Measurable (walkZ (X := X) (L := L)) :=
  (measurable_pi_apply 0).sub
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i.succ)

private lemma measurable_shift :
    Measurable fun q : X × (Fin (L + 1) → X) => shift q.1 q.2 := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [shift, Fin.cons_zero]
    exact measurable_fst.add (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i.succ).comp measurable_snd)
  · simp only [shift, Fin.cons_succ]
    exact (measurable_pi_apply i.succ).comp measurable_snd

private lemma measurable_shift_right (z : X) :
    Measurable fun ω : Fin (L + 1) → X => shift z ω :=
  measurable_shift.comp (measurable_const.prodMk measurable_id)

/-- `Z_0` has distribution `μ`, and `J^*` preserves the integral. -/
private lemma lintegral_shift {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (h0 : μs 0 = μ) {Φ : (Fin (L + 1) → X) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ z, ∫⁻ ω, Φ (shift z ω) ∂Measure.pi μs ∂μ = ∫⁻ ω, Φ ω ∂Measure.pi μs := by
  obtain ⟨ν, hν⟩ : ∃ ν, ν = Measure.pi fun i : Fin L => μs ((0 : Fin (L + 1)).succAbove i) :=
    ⟨_, rfl⟩
  have hνp : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have mp := measurePreserving_piFinSuccAbove μs 0
  rw [h0, ← hν] at mp
  let Ψ : X × (Fin L → X) → ℝ≥0∞ := fun q => Φ (Fin.cons q.1 q.2)
  have hcons : Measurable fun q : X × (Fin L → X) => (Fin.cons q.1 q.2 : Fin (L + 1) → X) := by
    refine Measurable.of_eval fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact measurable_fst
    · simp only [Fin.cons_succ]
      exact (measurable_pi_apply i).comp measurable_snd
  have hΨ : Measurable Ψ := hΦ.comp hcons
  have hsum : Measurable fun q : X × (Fin L → X) => (q.1 + ∑ i, q.2 i, q.2) :=
    (measurable_fst.add (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp measurable_snd)).prodMk measurable_snd
  have hR : ∫⁻ ω, Φ ω ∂Measure.pi μs = ∫⁻ ξ, ∫⁻ z, Ψ (z, ξ) ∂μ ∂ν := by
    rw [← lintegral_prod_symm _ hΨ.aemeasurable, ← mp.lintegral_comp hΨ]
    refine lintegral_congr fun ω => ?_
    refine congrArg Φ ?_
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rfl
  have hLz : ∀ z, ∫⁻ ω, Φ (shift z ω) ∂Measure.pi μs = ∫⁻ ξ, Ψ (z + ∑ i, ξ i, ξ) ∂ν := by
    intro z
    have hm : Measurable fun q : X × (Fin L → X) => Ψ (z + ∑ i, q.2 i, q.2) :=
      (hΨ.comp hsum).comp (measurable_const.prodMk measurable_snd)
    have h1 : ∫⁻ ω, Φ (shift z ω) ∂Measure.pi μs = ∫⁻ q, Ψ (z + ∑ i, q.2 i, q.2) ∂(μ.prod ν) := by
      rw [← mp.lintegral_comp hm]
      rfl
    rw [h1, lintegral_prod _ hm.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  simp only [hLz]
  have hsw := lintegral_lintegral_swap (μ := μ) (ν := ν)
    (f := fun z ξ => Ψ (z + ∑ i, ξ i, ξ)) (hΨ.comp hsum).aemeasurable
  rw [hR, hsw]
  refine lintegral_congr fun ξ => ?_
  exact lintegral_add_right_eq_self (fun z => Ψ (z, ξ)) (∑ i, ξ i)

variable {I : Type} [AddCommGroup I] {μ : Measure X} {χ : I → X → ℂ} {φ : ℕ → I → ℝ}

private lemma char_zero_arg (hu : Uklad μ χ) (y : I) : χ y 0 = 1 := by
  have h1 := hu.map_add_arg y 0 0
  have h2 : χ y 0 ≠ 0 := by
    intro h0
    have := hu.norm_eq_one y 0
    simp [h0] at this
  rw [add_zero] at h1
  exact (mul_eq_left₀ h2).mp h1.symm

private lemma char_mul_neg (hu : Uklad μ χ) (y : I) (θ : X) : χ y θ * χ (-y) θ = 1 := by
  rw [← hu.map_add, add_neg_cancel, GroupBasis.Przen.map_zero hu.toCharSystem]

private lemma char_neg_arg (hu : Uklad μ χ) (y : I) (θ : X) : χ y (-θ) = χ (-y) θ := by
  have h1 := hu.map_add_arg y θ (-θ)
  have h2 := char_mul_neg hu y θ
  rw [add_neg_cancel, char_zero_arg hu] at h1
  have h4 : χ y θ ≠ 0 := left_ne_zero_of_mul_eq_one h2
  exact mul_left_cancel₀ h4 (h1.symm.trans h2.symm)

private lemma char_sum_arg (hu : Uklad μ χ) (y : I) (ξ : Fin L → X) :
    χ y (∑ i, ξ i) = ∏ i, χ y (ξ i) := by
  classical
  have h : ∀ s : Finset (Fin L), χ y (∑ i ∈ s, ξ i) = ∏ i ∈ s, χ y (ξ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Finset.prod_empty, char_zero_arg hu]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, hu.map_add_arg, ih]
  exact h Finset.univ

variable (χ φ) in
/-- The martingale component for the character `χ_y`: the variables `ω_0, …, ω_j` stay, and the
later ones are replaced by the factors `φ_l(y)`. -/
private def pterm (y : I) (j : ℕ) (ω : Fin (L + 1) → X) : ℂ :=
  χ y (ω 0) * ∏ i : Fin L, if (i : ℕ) + 1 ≤ j then χ (-y) (ω i.succ) else (φ (i + 1) y : ℂ)

variable (χ φ) in
/-- The martingale `N_j = E[f(Z_0) | ℱ_j]` for `f = ∑_{y ∈ S} b_y χ_y`. -/
private def nproc (S : Finset I) (b : I → ℂ) (j : ℕ) (ω : Fin (L + 1) → X) : ℂ :=
  ∑ y ∈ S, b y * pterm χ φ y j ω

private lemma measurable_pterm (hu : Uklad μ χ) (y : I) (j : ℕ) :
    Measurable (pterm (L := L) χ φ y j) := by
  unfold pterm
  refine Measurable.mul ((hu.measurable y).comp (measurable_pi_apply 0))
    (Finset.measurable_fun_prod _ fun i _ => ?_)
  split_ifs
  · exact (hu.measurable (-y)).comp (measurable_pi_apply i.succ)
  · exact measurable_const

private lemma norm_pterm_le (hu : Uklad μ χ) (h : Skale μ χ φ L) (y : I) (j : ℕ)
    (ω : Fin (L + 1) → X) : ‖pterm χ φ y j ω‖ ≤ 1 := by
  rw [pterm, norm_mul, hu.norm_eq_one, one_mul, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  split_ifs
  · exact (hu.norm_eq_one _ _).le
  · rw [Complex.norm_real, Real.norm_of_nonneg (h.nonneg _ _)]
    exact h.le_one _ _

private lemma measurable_nproc (hu : Uklad μ χ) (S : Finset I) (b : I → ℂ) (j : ℕ) :
    Measurable (nproc (L := L) χ φ S b j) :=
  Finset.measurable_fun_sum _ fun y _ => (measurable_pterm hu y j).const_mul _

private lemma norm_nproc_le (hu : Uklad μ χ) (h : Skale μ χ φ L) (S : Finset I) (b : I → ℂ)
    (j : ℕ) (ω : Fin (L + 1) → X) : ‖nproc χ φ S b j ω‖ ≤ ∑ y ∈ S, ‖b y‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_pterm_le hu h y j ω)

/-- The last term of the martingale is `f(Z_0)`. -/
private lemma nproc_last [MeasurableNeg X] (hu : Uklad μ χ) (S : Finset I) (b : I → ℂ)
    (ω : Fin (L + 1) → X) : nproc χ φ S b L ω = ∑ y ∈ S, b y * χ y (walkZ ω) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [walkZ, sub_eq_add_neg, hu.map_add_arg, char_neg_arg hu, char_sum_arg hu, pterm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => ite_eq_left (by omega)

/-- `E[N_L | ℱ_j] = N_j`. -/
private lemma condExp_nproc_last (hu : Uklad μ χ) (h : Skale μ χ φ L)
    (ha : ∀ i : Fin L, ∀ y, ∫ θ, χ y θ ∂μs i.succ = (φ (i + 1) y : ℂ))
    (S : Finset I) (b : I → ℂ) (j : ℕ) :
    (Measure.pi μs)[nproc χ φ S b L | preFiltration X L j] =ᵐ[Measure.pi μs]
      nproc χ φ S b j := by
  have hterm : ∀ y, (Measure.pi μs)[pterm χ φ y L | preFiltration X L j] =ᵐ[Measure.pi μs]
      pterm χ φ y j := by
    intro y
    let F : Fin (L + 1) → X → ℂ := Fin.cons (χ y) fun _ => χ (-y)
    have hFm : ∀ i, Measurable (F i) := fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hu.measurable y
      · exact hu.measurable (-y)
    have hF1 : ∀ i x, ‖F i x‖ ≤ 1 := fun i x => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (hu.norm_eq_one y x).le
      · exact (hu.norm_eq_one (-y) x).le
    have h := condExp_prod μs F hFm hF1 j
    have e1 : (fun ω => ∏ i, F i (ω i)) = pterm χ φ y L := by
      funext ω
      rw [Fin.prod_univ_succ, pterm]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (by omega)).symm
    have e2 : (fun ω : Fin (L + 1) → X => ∏ i : Fin (L + 1),
        if (i : ℕ) ≤ j then F i (ω i) else ∫ θ, F i θ ∂μs i) = pterm χ φ y j := by
      funext ω
      rw [Fin.prod_univ_succ, pterm]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, F, Fin.cons_succ, ha, ‹Skale μ χ φ L›.even]
    rwa [e1, e2] at h
  have hint : ∀ y, Integrable (pterm (L := L) χ φ y L) (Measure.pi μs) := fun y =>
    Integrable.of_bound (measurable_pterm hu y L).aestronglyMeasurable 1
      (.of_forall fun ω => norm_pterm_le hu ‹_› y L ω)
  have e : nproc χ φ S b L = ∑ y ∈ S, b y • pterm (L := L) χ φ y L := by
    funext ω
    simp only [nproc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  refine (condExp_finsetSum (fun y _ => (hint y).smul (b y)) _).trans ?_
  have h2 : ∀ y ∈ S, (Measure.pi μs)[b y • pterm (L := L) χ φ y L | preFiltration X L j]
      =ᵐ[Measure.pi μs] b y • pterm χ φ y j := fun y _ =>
    (condExp_smul (b y) _ _).trans ((hterm y).const_smul (b y))
  filter_upwards [(Finset.eventually_all S).mpr h2] with ω hω
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl hω

private lemma stronglyMeasurable_nproc (hu : Uklad μ χ) (S : Finset I) (b : I → ℂ) (j : ℕ) :
    StronglyMeasurable[preFiltration X L j] (nproc χ φ S b j) := by
  have hmem : ∀ i : Fin (L + 1), (i : ℕ) ≤ j →
      Measurable[preFiltration X L j] fun ω : Fin (L + 1) → X => ω i := by
    intro i hi
    have hi' : i ∈ idxLE L j := by
      simp only [idxLE, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi
    exact (measurable_pi_apply (⟨i, hi'⟩ : idxLE L j)).comp (comap_measurable (preMap X L j))
  refine Finset.stronglyMeasurable_fun_sum _ fun y _ => ?_
  refine StronglyMeasurable.const_mul ?_ _
  refine StronglyMeasurable.mul ?_ (Finset.stronglyMeasurable_fun_prod _ fun i _ => ?_)
  · exact (hu.measurable y).stronglyMeasurable.comp_measurable (hmem 0 (by simp))
  · split_ifs with h
    · exact (hu.measurable (-y)).stronglyMeasurable.comp_measurable
        (hmem i.succ (by rw [Fin.val_succ]; exact h))
    · exact stronglyMeasurable_const

/-- `J^* N_j`: the multiplier with symbol `U_{j+1}`. -/
private lemma integral_nproc_shift (hu : Uklad μ χ) (h : Skale μ χ φ L)
    (ha : ∀ i : Fin L, ∀ y, ∫ θ, χ y θ ∂μs i.succ = (φ (i + 1) y : ℂ))
    (S : Finset I) (b : I → ℂ) (j : ℕ) (z : X) :
    ∫ ω, nproc χ φ S b j (shift z ω) ∂Measure.pi μs = mulp χ (symU φ L (j + 1)) S b z := by
  have hsc : Measurable fun ω : Fin (L + 1) → X => shift z ω := measurable_shift_right z
  have hterm : ∀ y, ∫ ω, pterm χ φ y j (shift z ω) ∂Measure.pi μs =
      χ y z * ((∏ i : Fin L, if (i : ℕ) + 1 ≤ j then 1 else φ (i + 1) y ^ 2 : ℝ) : ℂ) := by
    intro y
    let G : Fin (L + 1) → X → ℂ := Fin.cons 1 fun i =>
      if (i : ℕ) + 1 ≤ j then 1 else (φ (i + 1) y : ℂ) • χ y
    have e : ∀ ω : Fin (L + 1) → X,
        pterm χ φ y j (shift z ω) = χ y z * ∏ i, G i (ω i) := by
      intro ω
      simp only [pterm, shift, Fin.cons_zero, Fin.cons_succ]
      rw [hu.map_add_arg, char_sum_arg hu, mul_assoc, ← Finset.prod_mul_distrib,
        Fin.prod_univ_succ]
      congr 1
      have h0 : G 0 (ω 0) = 1 := rfl
      rw [h0, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [G, Fin.cons_succ]
      split_ifs
      · rw [char_mul_neg hu]
        rfl
      · rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    simp only [e]
    rw [integral_const_mul, integral_fintype_prod_eq_prod fun i => G i, Fin.prod_univ_succ]
    have h0 : ∫ θ, G 0 θ ∂μs 0 = 1 := by simp [G]
    rw [h0, one_mul, Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [G, Fin.cons_succ]
    split_ifs
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, ha]
      push_cast
      ring
  have hc : ∀ y, Integrable (fun ω => b y * pterm χ φ y j (shift z ω)) (Measure.pi μs) :=
    fun y => (Integrable.of_bound ((measurable_pterm hu y j).comp hsc).aestronglyMeasurable 1
      (.of_forall fun ω => norm_pterm_le hu h y j _)).const_mul _
  simp only [nproc]
  rw [integral_finsetSum _ fun y _ => hc y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, hterm, prod_eq_symU]
  ring

end Walk

/-! ## Existence of a dilation -/

section Istnienie

variable {X I : Type} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
  [AddCommGroup I] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {χ : I → X → ℂ} {φ : ℕ → I → ℝ} {L : ℕ}

/-- **Existence of a dilation** (Lemma E.6) for a polynomial `f = ∑_{y ∈ T} a_y χ_y`. -/
theorem Skale.dilation (hu : Uklad μ χ) (h : Skale μ χ φ L) (T : Finset I) (a : I → ℂ) :
    Nonempty (Dyl μ L (mulp χ 1 T a) fun j => mulp χ (symU φ L (j + 1)) T a) := by
  have hm : ∀ i : Fin L, ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      ∀ y, ∫ x, χ y x ∂ν = (φ (i + 1) y : ℂ) := fun i => h.meas (i + 1) (by omega) (by omega)
  choose m hmp hmφ using hm
  let μs : Fin (L + 1) → Measure X := Fin.cons μ m
  have hμs : ∀ i, IsProbabilityMeasure (μs i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact inferInstanceAs (IsProbabilityMeasure μ)
    · exact hmp i
  have h0 : μs 0 = μ := rfl
  have ha : ∀ i : Fin L, ∀ y, ∫ θ, χ y θ ∂μs i.succ = (φ (i + 1) y : ℂ) := fun i y => hmφ i y
  have hNL : ∀ (p : ℝ≥0∞) (j : ℕ), MemLp (nproc (L := L) χ φ T a j) p (Measure.pi μs) :=
    fun p j => MemLp.of_bound (measurable_nproc hu T a j).aestronglyMeasurable _
      (.of_forall (norm_nproc_le hu h T a j))
  exact ⟨{
    Ω := Fin (L + 1) → X
    mΩ := MeasurableSpace.pi
    ν := Measure.pi μs
    prob := inferInstance
    ℱ := preFiltration X L
    N := nproc χ φ T a
    σ := shift
    mart := ⟨fun j => stronglyMeasurable_nproc hu T a j, fun {i j} hij =>
      (condExp_congr_ae (condExp_nproc_last μs hu h ha T a j).symm).trans
        ((condExp_condExp_of_le ((preFiltration X L).mono hij) ((preFiltration X L).le j)).trans
          (condExp_nproc_last μs hu h ha T a i))⟩
    memLp := hNL
    last := fun P => by
      have hfm : Measurable fun z => ‖∑ y ∈ T, a y * χ y z‖ₑ ^ P :=
        ((Finset.measurable_fun_sum _ fun y _ => (hu.measurable y).const_mul _).eNorm).pow_const _
      have e : ∀ ω : Fin (L + 1) → X, ‖nproc χ φ T a L ω‖ₑ ^ P =
          (fun ω' => ‖∑ y ∈ T, a y * χ y (walkZ ω')‖ₑ ^ P) ω := fun ω => by
        rw [nproc_last hu]
      simp only [e]
      rw [← lintegral_shift μs h0 (Φ := fun ω' => ‖∑ y ∈ T, a y * χ y (walkZ ω')‖ₑ ^ P)
        (hfm.comp measurable_walkZ)]
      simp only [walkZ_shift, lintegral_const, measure_univ, mul_one, mulp_one]
    meas_σ := fun z => measurable_shift_right z
    lintegral_σ := fun G hG => lintegral_shift μs h0 hG
    int_σ := fun j z => Integrable.of_bound
      ((measurable_nproc hu T a j).comp (measurable_shift_right z)).aestronglyMeasurable _
      (.of_forall fun ω => norm_nproc_le hu h T a j _)
    avg := fun j z => integral_nproc_shift μs hu h ha T a j z }⟩

end Istnienie

/-! ## Properties of a dilation -/

namespace Dyl

section Ogolne

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {L : ℕ} {f : X → ℂ} {U : ℕ → X → ℂ}
  (𝒟 : Dyl μ L f U)

attribute [instance] Dyl.mΩ Dyl.prob

theorem measurable_N (j : ℕ) : Measurable (𝒟.N j) :=
  ((𝒟.mart.stronglyAdapted j).mono (𝒟.ℱ.le j)).measurable

theorem nrm_last (P : ℝ) :
    nrm P 𝒟.ν (fun ω => ‖𝒟.N L ω‖ₑ) = nrm P μ fun z => ‖f z‖ₑ := by
  rw [nrm, nrm, 𝒟.last]

/-- **Contractivity of `J^*`** (Jensen): if `W(z) ≤ ∫ G(σ z ω) dν(ω)`, then `‖W‖_P ≤ ‖G‖_P`. -/
theorem nrm_le {P : ℝ} (hP : 1 ≤ P) {G : 𝒟.Ω → ℝ≥0∞} (hG : Measurable G)
    {W : X → ℝ≥0∞} (hW : ∀ z, W z ≤ ∫⁻ ω, G (𝒟.σ z ω) ∂𝒟.ν) :
    nrm P μ W ≤ nrm P 𝒟.ν G := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  refine nrm_le_of_lintegral_le hP0 ?_
  rw [← 𝒟.lintegral_σ (fun ω => G ω ^ P) (hG.pow_const P)]
  refine lintegral_mono fun z => ?_
  have hGz : Measurable fun ω => G (𝒟.σ z ω) := hG.comp (𝒟.meas_σ z)
  have h1 : ∫⁻ ω, G (𝒟.σ z ω) ∂𝒟.ν ≤ (∫⁻ ω, G (𝒟.σ z ω) ^ P ∂𝒟.ν) ^ (1 / P) := by
    have h2 := eLpNorm'_le_eLpNorm'_of_exponent_le (f := fun ω => G (𝒟.σ z ω)) one_pos hP 𝒟.ν
      hGz.aestronglyMeasurable
    simpa only [eLpNorm'_eq_lintegral_eNorm, ENNReal.rpow_one, one_div, inv_one, eNorm_eq_self]
      using h2
  calc W z ^ P ≤ ((∫⁻ ω, G (𝒟.σ z ω) ^ P ∂𝒟.ν) ^ (1 / P)) ^ P :=
        ENNReal.rpow_le_rpow ((hW z).trans h1) hP0.le
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hP0.ne', ENNReal.rpow_one]

theorem int_mdiff (j : ℕ) (z : X) : Integrable (fun ω => mdiff 𝒟.N j (𝒟.σ z ω)) 𝒟.ν := by
  cases j with
  | zero => exact 𝒟.int_σ 0 z
  | succ j => exact (𝒟.int_σ (j + 1) z).sub (𝒟.int_σ j z)

theorem avg_mdiff (j : ℕ) (z : X) :
    ∫ ω, mdiff 𝒟.N j (𝒟.σ z ω) ∂𝒟.ν = mdiff (fun j z => U j z) j z := by
  cases j with
  | zero => exact 𝒟.avg 0 z
  | succ j =>
    simp only [mdiff]
    rw [integral_sub (𝒟.int_σ (j + 1) z) (𝒟.int_σ j z), 𝒟.avg, 𝒟.avg]

theorem measurable_mdiff (j : ℕ) : Measurable (mdiff 𝒟.N j) := by
  cases j with
  | zero => exact 𝒟.measurable_N 0
  | succ j => exact (𝒟.measurable_N (j + 1)).sub (𝒟.measurable_N j)

end Ogolne

end Dyl

/-- The differences `U_{j+1} f - U_j f` are `D_{j+1} f`. -/
theorem mdiff_U {X I : Type} {χ : I → X → ℂ} {φ : ℕ → I → ℝ} {L : ℕ} (T : Finset I) (a : I → ℂ)
    {j : ℕ} (hj : j < L) (z : X) :
    mdiff (fun j z => mulp χ (symU φ L (j + 1)) T a z) j z = mulp χ (symD φ L (j + 1)) T a z := by
  cases j with
  | zero =>
    have e : symD φ L (0 + 1) = symU φ L (0 + 1) := by
      funext y
      rw [symD_of_mem le_rfl hj, Nat.sub_self, symU_zero, sub_zero]
    rw [e]
    rfl
  | succ j =>
    have e : symD φ L (j + 1 + 1) = fun y => symU φ L (j + 1 + 1) y - symU φ L (j + 1) y := by
      funext y
      rw [symD_of_mem (m := j + 1 + 1) (by omega) hj, Nat.add_sub_cancel]
    simp only [mdiff]
    rw [e, mulp_sub_symbol]

end CompactVariation

#print axioms CompactVariation.Skale.dilation
