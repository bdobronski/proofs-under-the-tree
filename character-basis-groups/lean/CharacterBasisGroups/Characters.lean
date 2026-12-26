import CharacterBasisGroups.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UrysohnsLemma
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Characters of a compact metrizable abelian group

The facts used in Section 6 of the paper ("Preliminaries on `G`"): the characters form a character
system, the dual group is countable, it is infinite for infinite `G` and finite for finite `G`, and
the polynomials are dense in `L^p`, `p < ∞`. The statement is `CharacterFacts`; the proof
`characterFacts` has no hypotheses.

The paper quotes the theorem that the characters separate the points of `G`. Here it is proved
(`exists_char_ne_one`). The operator of convolution on `L²` with a continuous Hermitian function `h`
is compact (Arzelà–Ascoli) and self-adjoint (Fubini), so for `h ≠ 0` it has an eigenvalue `c ≠ 0`
with a finite-dimensional eigenspace. The eigenspace consists of continuous functions and is
invariant under translations, so it contains a common eigenvector of all translations. This is a
multiple of a continuous character `χ`, for which `∫ conj h · χ ≠ 0`. If `χ(a) = 1`, this integral
vanishes for `h(x) = 2q(x) - q(ax) - q(a⁻¹x)`.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.style.numericProjections false

namespace CharacterBasisGroups

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nonzero compact self-adjoint operator has a nonzero eigenvalue with a finite-dimensional
eigenspace. -/
theorem exists_eigen (T : H →L[ℂ] H) (hc : IsCompactOperator T) (hs : IsSelfAdjoint T)
    (h0 : T ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ Module.End.HasEigenvalue (T : Module.End ℂ H) c ∧
      FiniteDimensional ℂ (Module.End.eigenspace (T : Module.End ℂ H) c) := by
  have hnt : Nontrivial H := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact h0 (ContinuousLinearMap.ext fun x => Subsingleton.elim _ _)
  obtain ⟨c, hc1, hc2⟩ := exists_eNorm_spectrum_eq_spectralRadius T
  replace hc2 : ‖c‖ₑ = ‖T‖ₑ := hc2.trans (T.spectralRadius_eq_eNorm hs)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [enorm_zero] at hc2
    exact h0 (eNorm_eq_zero.1 hc2.symm)
  have hev := (hc.hasEigenvalue_iff_mem_spectrum hc0).2 hc1
  refine ⟨c, hc0, hev, ?_⟩
  set E := Module.End.eigenspace (T : Module.End ℂ H) c with hE
  have hcl : IsClosed (E : Set H) := by
    have : (E : Set H) = {x | T x = c • x} := by
      ext x; simp [hE]
    rw [this]; exact isClosed_eq T.continuous (continuous_const_smul c)
  have hinv : ∀ v ∈ E, (T : H →ₗ[ℂ] H) v ∈ E := fun v hv => by
    rw [Module.End.mem_eigenspace_iff.1 hv]; exact E.smul_mem c hv
  have hr := IsCompactOperator.restrict (f := (T : H →ₗ[ℂ] H)) hc hinv hcl
  have hid : IsCompactOperator (id : E → E) := by
    have h2 := hr.smul c⁻¹
    convert h2 using 1
    ext v
    have := Module.End.mem_eigenspace_iff.1 v.2
    simp [this, smul_smul, inv_mul_cancel₀ hc0]
  have : CompleteSpace E := hcl.completeSpace_coe
  exact FiniteDimensional.of_isCompactOperator_id hid

/-- Commuting linear maps have a common eigenvector in every nonzero finite-dimensional subspace
which is invariant under all of them. -/
theorem exists_joint_eigenvector {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (L : ι → V →ₗ[ℂ] V) (hcomm : ∀ i j, L i ∘ₗ L j = L j ∘ₗ L i) :
    ∀ (n : ℕ) (W : Submodule ℂ V), FiniteDimensional ℂ W → Module.finrank ℂ W = n → W ≠ ⊥ →
      (∀ i, ∀ v ∈ W, L i v ∈ W) → ∃ v ∈ W, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, L i v = c • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hfin hn hW hinv
  by_cases hsc : ∀ i, ∃ c : ℂ, ∀ v ∈ W, L i v = c • v
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hW
    exact ⟨v, hv, hv0, fun i => (hsc i).imp fun c hc => hc v hv⟩
  · push Not at hsc
    obtain ⟨i, hi⟩ := hsc
    have : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).2 hW
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((L i).restrict (hinv i))
    obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
    let W' : Submodule ℂ V := W ⊓ LinearMap.ker (L i - c • LinearMap.id)
    have hmem : ∀ v, v ∈ W' ↔ v ∈ W ∧ L i v = c • v := by
      intro v; simp [W', sub_eq_zero]
    have hle : W' ≤ W := inf_le_left
    have hlt : W' < W := by
      refine lt_of_le_of_ne hle fun h => ?_
      obtain ⟨v, hv, hv'⟩ := hi c
      exact hv' ((hmem v).1 (h ▸ hv)).2
    have hW' : W' ≠ ⊥ := by
      refine (Submodule.ne_bot_iff _).2 ⟨(w : V), (hmem _).2 ⟨w.2, ?_⟩, ?_⟩
      · have := hw.apply_eq_smul
        simpa using congrArg Subtype.val this
      · simpa using hw.2
    have : FiniteDimensional ℂ W' := Submodule.finiteDimensional_of_le hle
    refine (ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) W' inferInstance rfl hW' ?_).imp
      fun v hv => ⟨hle hv.1, hv.2⟩
    intro j v hv
    rw [hmem] at hv ⊢
    refine ⟨hinv j v hv.1, ?_⟩
    have := LinearMap.congr_fun (hcomm i j) v
    simp only [LinearMap.comp_apply] at this
    rw [this, hv.2, map_smul]

/-- Arzelà–Ascoli: the bounded functions whose oscillation is controlled by a continuous map `κ`
form a compact set. -/
theorem isCompact_modulus {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    (κ : C(X, E)) (C : ℝ) :
    IsCompact {F : C(X, ℂ) | (∀ x, ‖F x‖ ≤ C) ∧
      ∀ x x', dist (F x) (F x') ≤ dist (κ x) (κ x')} := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have hP : IsCompact {φ : X → ℂ | (∀ x, ‖φ x‖ ≤ C) ∧
        ∀ x x', dist (φ x) (φ x') ≤ dist (κ x) (κ x')} := by
      refine IsCompact.of_isClosed_subset
        (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) C) ?_ ?_
      · simp only [Set.ofPred_and, Set.ofPred_forall]
        exact IsClosed.inter
          (isClosed_iInter fun x => isClosed_le (continuous_norm.comp (continuous_apply x))
            continuous_const)
          (isClosed_iInter fun x => isClosed_iInter fun x' =>
            isClosed_le ((continuous_apply x).dist (continuous_apply x')) continuous_const)
      · intro φ hφ x _
        simpa using hφ.1 x
    convert hP using 1
    ext φ
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact hF
    · intro hφ
      have hcont : Continuous φ := continuous_iff_continuousAt.2 fun x =>
        tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun x' => hφ.2 x' x)
          (tendsto_iff_dist_tendsto_zero.1 κ.continuous.continuousAt))
      exact ⟨⟨φ, hcont⟩, hφ, rfl⟩
  · intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 (κ.continuous.tendsto x₀) ε hε] with x hx F
    exact (F.2.2 x₀ x).trans_lt (by rwa [dist_comm])

end Spectral


section Kernels

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- The kernel `(x, y) ↦ conj h(x y⁻¹)` as a continuous function `x ↦ k_x`. -/
def kerC (h : C(G, ℂ)) : C(G, C(G, ℂ)) :=
  (⟨fun p : G × G => conj (h (p.1 * p.2⁻¹)),
    Complex.continuous_conj.comp (h.continuous.comp (by fun_prop))⟩ : C(G × G, ℂ)).curry

/-- `x ↦ k_x` as a continuous function with values in `L²`. -/
def kap (h : C(G, ℂ)) : C(G, Lp ℂ 2 μ) :=
  ⟨fun x => ContinuousMap.toLp 2 μ ℂ (kerC h x),
    (ContinuousMap.toLp 2 μ ℂ).continuous.comp (kerC h).continuous⟩

/-- Convolution with `h`: `f ↦ (x ↦ ∫ h(x y⁻¹) f(y) dμ(y))`, from `L²` to `C(G)`. -/
def Phi (h : C(G, ℂ)) : Lp ℂ 2 μ →L[ℂ] C(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => inner ℂ (kap μ h x) f,
        (kap μ h).continuous.inner continuous_const⟩
      map_add' := fun f g => by ext x; simp [inner_add_right]
      map_smul' := fun c f => by ext x; simp [inner_smul_right] }
    ‖kap μ h‖ (fun f => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((kap μ h).norm_coe_le_norm x) (norm_nonneg _)))

theorem Phi_apply (h : C(G, ℂ)) (f : Lp ℂ 2 μ) (x : G) :
    Phi μ h f x = inner ℂ (kap μ h x) f := rfl

theorem Phi_toLp (h F : C(G, ℂ)) (x : G) :
    Phi μ h (ContinuousMap.toLp 2 μ ℂ F) x = ∫ y, F y * h (x * y⁻¹) ∂μ := by
  rw [Phi_apply]
  show inner ℂ (ContinuousMap.toLp 2 μ ℂ (kerC h x)) _ = _
  rw [ContinuousMap.inner_toLp]
  simp [kerC]

/-- The convolution operator on `L²`. -/
def Top (h : C(G, ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (ContinuousMap.toLp 2 μ ℂ).comp (Phi μ h)

theorem isCompactOperator_Top (h : C(G, ℂ)) : IsCompactOperator (Top μ h) := by
  have hΦ : IsCompactOperator (Phi μ h) := by
    refine ⟨_, isCompact_modulus (kap μ h) ‖kap μ h‖,
      Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) ?_⟩
    intro f hf
    have hf1 : ‖f‖ ≤ 1 := by simpa using hf
    refine ⟨fun x => ?_, fun x x' => ?_⟩
    · show ‖inner ℂ (kap μ h x) f‖ ≤ _
      calc ‖inner ℂ (kap μ h x) f‖ ≤ ‖kap μ h x‖ * ‖f‖ := norm_inner_le_norm _ _
        _ ≤ ‖kap μ h‖ * 1 :=
          mul_le_mul (ContinuousMap.norm_coe_le_norm _ x) hf1 (norm_nonneg _) (norm_nonneg _)
        _ = _ := mul_one _
    · show dist (inner ℂ (kap μ h x) f) (inner ℂ (kap μ h x') f) ≤ _
      rw [dist_eq_norm, ← inner_sub_left, dist_eq_norm]
      calc ‖inner ℂ (kap μ h x - kap μ h x') f‖ ≤ ‖kap μ h x - kap μ h x'‖ * ‖f‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖kap μ h x - kap μ h x'‖ * 1 :=
          mul_le_mul_of_nonneg_left hf1 (norm_nonneg _)
        _ = _ := mul_one _
  exact hΦ.clm_comp (ContinuousMap.toLp 2 μ ℂ)

theorem isSelfAdjoint_Top (h : C(G, ℂ)) (hh : ∀ z, h z⁻¹ = conj (h z)) :
    IsSelfAdjoint (Top μ h) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  have hd := ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by norm_num)
  refine hd.induction_on₂ (p := fun f g => inner ℂ (Top μ h f) g = inner ℂ f (Top μ h g))
    ?_ ?_ f g
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro F F'
    show inner ℂ (ContinuousMap.toLp 2 μ ℂ (Phi μ h (ContinuousMap.toLp 2 μ ℂ F)))
        (ContinuousMap.toLp 2 μ ℂ F') =
      inner ℂ (ContinuousMap.toLp 2 μ ℂ F)
        (ContinuousMap.toLp 2 μ ℂ (Phi μ h (ContinuousMap.toLp 2 μ ℂ F')))
    rw [ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
    simp only [Phi_toLp]
    have hJ : Integrable (Function.uncurry fun x y => F' x * h (y * x⁻¹) * conj (F y))
        (μ.prod μ) :=
      Continuous.integrable_of_hasCompactSupport
        ((by fun_prop : Continuous fun p : G × G => F' p.1 * h (p.2 * p.1⁻¹)).mul
          (Complex.continuous_conj.comp (by fun_prop))) (HasCompactSupport.of_compactSpace _)
    calc ∫ x, F' x * conj (∫ y, F y * h (x * y⁻¹) ∂μ) ∂μ
        = ∫ x, ∫ y, F' x * h (y * x⁻¹) * conj (F y) ∂μ ∂μ := by
          refine integral_congr_ae (.of_forall fun x => ?_)
          simp only
          rw [← integral_conj, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun y => ?_)
          simp only [map_mul, ← hh, mul_inv_rev, inv_inv]
          ring
      _ = ∫ y, ∫ x, F' x * h (y * x⁻¹) * conj (F y) ∂μ ∂μ := integral_integral_swap hJ
      _ = ∫ y, (∫ x, F' x * h (y * x⁻¹) ∂μ) * conj (F y) ∂μ := by
          refine integral_congr_ae (.of_forall fun y => ?_)
          simp only
          rw [integral_mul_const]

/-- Convolution as a linear map `C(G) → C(G)`. -/
def Kt (h : C(G, ℂ)) : C(G, ℂ) →ₗ[ℂ] C(G, ℂ) :=
  (Phi μ h).toLinearMap ∘ₗ (ContinuousMap.toLp 2 μ ℂ).toLinearMap

theorem Kt_apply (h F : C(G, ℂ)) (x : G) : Kt μ h F x = ∫ y, F y * h (x * y⁻¹) ∂μ :=
  Phi_toLp μ h F x

/-- The translation `F ↦ F(g ·)`. -/
def trans (g : G) : C(G, ℂ) →ₗ[ℂ] C(G, ℂ) where
  toFun F := F.comp ⟨fun x => g * x, by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem trans_apply (g : G) (F : C(G, ℂ)) (x : G) : trans g F x = F (g * x) := rfl

theorem Kt_trans (h : C(G, ℂ)) (g : G) (F : C(G, ℂ)) :
    Kt μ h (trans g F) = trans g (Kt μ h F) := by
  ext x
  simp only [Kt_apply, trans_apply]
  rw [← integral_mul_left_eq_self (fun y => F y * h (g * x * y⁻¹)) g]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have : g * x * (g * y)⁻¹ = x * y⁻¹ := by
    rw [mul_inv_rev, mul_comm g x, mul_assoc, mul_comm y⁻¹, ← mul_assoc g, mul_inv_cancel,
      one_mul]
  simp only [this]

/-- A nonzero continuous function which every translation multiplies by a constant is a multiple of
a continuous character. -/
theorem exists_char_of_eigen (F : C(G, ℂ)) (hF : F ≠ 0)
    (hc : ∀ g, ∃ c : ℂ, ∀ x, F (g * x) = c * F x) :
    ∃ χ : PontryaginDual G, F 1 ≠ 0 ∧ ∀ x, F x = F 1 * (χ x : ℂ) := by
  have h1 : F 1 ≠ 0 := by
    intro h1
    refine hF (ContinuousMap.ext fun g => ?_)
    obtain ⟨c, hc⟩ := hc g
    simpa [h1] using hc 1
  let c : G → ℂ := fun g => F g / F 1
  have hc' : ∀ g x, F (g * x) = c g * F x := by
    intro g x
    obtain ⟨c₀, hc₀⟩ := hc g
    have : c₀ = c g := by
      have := hc₀ 1
      rw [mul_one] at this
      simp only [c]
      rw [this, mul_div_cancel_right₀ _ h1]
    rw [← this]; exact hc₀ x
  have hmul : ∀ g g', c (g * g') = c g * c g' := by
    intro g g'
    simp only [c]
    rw [hc' g g']
    simp only [c]
    field_simp
  have hone : c 1 = 1 := div_self h1
  let φ : G →* ℂ := ⟨⟨c, hone⟩, hmul⟩
  have hbd : ∀ g, ‖c g‖ ≤ ‖F‖ / ‖F 1‖ := by
    intro g
    simp only [c]
    rw [norm_div]
    exact div_le_div_of_nonneg_right (F.norm_coe_le_norm g) (norm_nonneg _)
  have hle : ∀ g, ‖c g‖ ≤ 1 := by
    intro g
    by_contra hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖F‖ / ‖F 1‖) (not_le.1 hg)
    have h2 : c (g ^ n) = c g ^ n := map_pow φ g n
    have h3 := hbd (g ^ n)
    rw [h2, norm_pow] at h3
    exact absurd h3 (not_le.2 hn)
  have hnorm : ∀ g, ‖c g‖ = 1 := by
    intro g
    refine le_antisymm (hle g) ?_
    have h2 : ‖c g‖ * ‖c g⁻¹‖ = 1 := by
      rw [← norm_mul, ← hmul, mul_inv_cancel, hone, norm_one]
    nlinarith [hle g⁻¹, norm_nonneg (c g)]
  have hcont : Continuous c := F.continuous.div_const _
  let χ : G →ₜ* Circle :=
    { toFun := fun g => ⟨c g, mem_sphere_zero_iff_norm.2 (hnorm g)⟩
      map_one' := Circle.ext hone
      map_mul' := fun a b => Circle.ext (hmul a b)
      continuous_toFun := hcont.subtype_mk _ }
  refine ⟨χ, h1, fun x => ?_⟩
  show F x = F 1 * c x
  simp only [c]
  field_simp

/-- A nonzero Hermitian `h` has a nonzero Fourier coefficient. -/
theorem exists_char_integral_ne_zero (h : C(G, ℂ)) (hh : ∀ z, h z⁻¹ = conj (h z)) (h0 : h ≠ 0) :
    ∃ χ : PontryaginDual G, ∫ y, conj (h y) * (χ y : ℂ) ∂μ ≠ 0 := by
  have hT0 : Top μ h ≠ 0 := by
    intro hT
    have h1 : ContinuousMap.toLp 2 μ ℂ (Kt μ h h) = 0 := by
      show Top μ h (ContinuousMap.toLp 2 μ ℂ h) = 0
      rw [hT]; rfl
    have h2 : Kt μ h h = 0 := ContinuousMap.toLp_injective μ (by rw [h1, map_zero])
    have h3 : Kt μ h h 1 = 0 := by rw [h2]; rfl
    rw [Kt_apply] at h3
    have h4 : inner ℂ (ContinuousMap.toLp 2 μ ℂ h) (ContinuousMap.toLp 2 μ ℂ h) = 0 := by
      rw [ContinuousMap.inner_toLp, ← h3]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [one_mul, hh]
    rw [inner_self_eq_zero] at h4
    exact h0 (ContinuousMap.toLp_injective μ (by rw [h4, map_zero]))
  obtain ⟨c, hc0, hev, hfin⟩ := exists_eigen (Top μ h) (isCompactOperator_Top μ h)
    (isSelfAdjoint_Top μ h hh) hT0
  let W : Submodule ℂ C(G, ℂ) := Module.End.eigenspace (Kt μ h) c
  have hW : ∀ F, F ∈ W ↔ Kt μ h F = c • F := fun F => Module.End.mem_eigenspace_iff
  have hWfin : FiniteDimensional ℂ W := by
    let ψ : W →ₗ[ℂ] Module.End.eigenspace (Top μ h : Module.End ℂ (Lp ℂ 2 μ)) c :=
      LinearMap.codRestrict _ ((ContinuousMap.toLp 2 μ ℂ).toLinearMap ∘ₗ W.subtype) (fun F => by
        rw [Module.End.mem_eigenspace_iff]
        show ContinuousMap.toLp 2 μ ℂ (Kt μ h F.1) = c • ContinuousMap.toLp 2 μ ℂ F.1
        rw [(hW _).1 F.2, map_smul])
    refine FiniteDimensional.of_injective ψ fun a b hab => ?_
    exact Subtype.ext (ContinuousMap.toLp_injective μ (congrArg Subtype.val hab))
  have hWne : W ≠ ⊥ := by
    obtain ⟨f, hf⟩ := hev.exists_hasEigenvector
    have hf1 : ContinuousMap.toLp 2 μ ℂ (Phi μ h f) = c • f := hf.apply_eq_smul
    have hf2 : ContinuousMap.toLp 2 μ ℂ (c⁻¹ • Phi μ h f) = f := by
      rw [map_smul, hf1, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    refine (Submodule.ne_bot_iff _).2 ⟨c⁻¹ • Phi μ h f, (hW _).2 ?_, fun h0 => hf.2 ?_⟩
    · show Phi μ h (ContinuousMap.toLp 2 μ ℂ (c⁻¹ • Phi μ h f)) = _
      rw [hf2, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    · rw [← hf2, h0, map_zero]
  obtain ⟨F, hFW, hF0, hFc⟩ := exists_joint_eigenvector (fun g : G => trans g)
    (fun g g' => by
      ext F x
      simp only [LinearMap.comp_apply, trans_apply, mul_left_comm])
    _ W hWfin rfl hWne (fun g F hF => by
      rw [hW] at hF ⊢
      rw [Kt_trans, hF, map_smul])
  obtain ⟨χ, h1, hχ⟩ := exists_char_of_eigen F hF0 (fun g => by
    obtain ⟨c, hc⟩ := hFc g
    exact ⟨c, fun x => by simpa [trans_apply] using congrArg (fun K : C(G, ℂ) => K x) hc⟩)
  refine ⟨χ, ?_⟩
  have h5 : Kt μ h F 1 = c * F 1 := by rw [(hW F).1 hFW]; rfl
  rw [Kt_apply] at h5
  have h6 : ∫ y, F y * h (1 * y⁻¹) ∂μ = F 1 * ∫ y, conj (h y) * (χ y : ℂ) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [one_mul, hh]
    rw [hχ y]; ring
  rw [h6, mul_comm c] at h5
  rw [mul_left_cancel₀ h1 h5]
  exact hc0

include μ in
/-- The continuous characters separate the points of `G`: the case of a point and `1`. -/
theorem exists_char_ne_one (a : G) (ha : a ≠ 1) : ∃ χ : PontryaginDual G, χ a ≠ 1 := by
  by_contra! hall
  obtain ⟨q₀, hq0, hq1, -⟩ := exists_continuous_zero_one_of_isClosed (s := {a, a⁻¹}) (t := {1})
    (Set.toFinite _).isClosed isClosed_singleton (Set.disjoint_singleton_right.2 (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => ha h.symm, fun h => ha (inv_eq_one.1 h.symm)⟩))
  have hq0a : q₀ a = 0 := hq0 (by simp)
  have hq0a' : q₀ a⁻¹ = 0 := hq0 (by simp)
  have hq01 : q₀ 1 = 1 := hq1 rfl
  let q : G → ℝ := fun x => q₀ x * q₀ x⁻¹
  have hqc : Continuous q := by fun_prop
  have hqs : ∀ x, q x⁻¹ = q x := fun x => by simp only [q, inv_inv, mul_comm]
  have hq1' : q 1 = 1 := by simp [q, hq01]
  have hqa : q a = 0 := by simp [q, hq0a]
  have hqa' : q a⁻¹ = 0 := by simp [q, hq0a']
  let h : C(G, ℂ) := ⟨fun x => ((2 * q x - q (a * x) - q (a⁻¹ * x) : ℝ) : ℂ), by fun_prop⟩
  have hh : ∀ z, h z⁻¹ = conj (h z) := by
    intro z
    show ((2 * q z⁻¹ - q (a * z⁻¹) - q (a⁻¹ * z⁻¹) : ℝ) : ℂ) =
      conj ((2 * q z - q (a * z) - q (a⁻¹ * z) : ℝ) : ℂ)
    rw [Complex.conj_ofReal]
    have e1 : q (a * z⁻¹) = q (a⁻¹ * z) := by rw [← hqs (a⁻¹ * z), mul_inv_rev, inv_inv, mul_comm]
    have e2 : q (a⁻¹ * z⁻¹) = q (a * z) := by rw [← hqs (a * z), mul_inv_rev, mul_comm]
    rw [hqs, e1, e2]
    ring_nf
  have h0 : h ≠ 0 := by
    intro h0
    have : h 1 = 0 := by rw [h0]; rfl
    have h2 : h 1 = 2 := by
      show ((2 * q 1 - q (a * 1) - q (a⁻¹ * 1) : ℝ) : ℂ) = 2
      rw [mul_one, mul_one, hq1', hqa, hqa']; norm_num
    rw [h2] at this
    norm_num at this
  obtain ⟨χ, hχ⟩ := exists_char_integral_ne_zero μ h hh h0
  apply hχ
  have hχa : ∀ y, χ (a * y) = χ y := fun y => by rw [map_mul, hall, one_mul]
  have hχa' : ∀ y, χ (a⁻¹ * y) = χ y := fun y => by rw [map_mul, map_inv, hall, inv_one, one_mul]
  let ψ : G → ℂ := fun y => (q y : ℂ) * (χ y : ℂ)
  have hψc : Continuous ψ := by
    have : Continuous fun y => (χ y : ℂ) := continuous_subtypeVal.comp (map_continuous χ)
    fun_prop
  have hint : ∀ f : G → ℂ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have he : ∀ y, conj (h y) * (χ y : ℂ) = 2 * ψ y - ψ (a * y) - ψ (a⁻¹ * y) := by
    intro y
    show conj ((2 * q y - q (a * y) - q (a⁻¹ * y) : ℝ) : ℂ) * (χ y : ℂ) = _
    simp only [ψ, hχa, hχa', Complex.conj_ofReal]
    push_cast; ring
  simp only [he]
  rw [integral_sub, integral_sub, integral_const_mul, integral_mul_left_eq_self ψ,
    integral_mul_left_eq_self ψ]
  · ring
  · exact (hint _ hψc).const_mul 2
  · exact hint _ (hψc.comp (by fun_prop))
  · exact ((hint _ hψc).const_mul 2).sub (hint _ (hψc.comp (by fun_prop)))
  · exact hint _ (hψc.comp (by fun_prop))

end Kernels


section MainFacts

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

include μ in
/-- The continuous characters separate the points of `G`. -/
theorem exists_char_ne (x y : G) (hxy : x ≠ y) : ∃ χ : PontryaginDual G, χ x ≠ χ y := by
  obtain ⟨χ, hχ⟩ := exists_char_ne_one μ (x * y⁻¹) (fun h => hxy (mul_inv_eq_one.1 h))
  refine ⟨χ, fun h => hχ ?_⟩
  rw [map_mul, map_inv, h, mul_inv_cancel]

theorem integral_char_eq_zero (χ : PontryaginDual G) (hχ : χ ≠ 1) : ∫ x, (χ x : ℂ) ∂μ = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, χ a ≠ 1 := by
    by_contra! h
    exact hχ (PontryaginDual.ext fun a => by rw [h a]; rfl)
  have h1 : ∫ x, (χ x : ℂ) ∂μ = (χ a : ℂ) * ∫ x, (χ x : ℂ) ∂μ := by
    rw [← integral_const_mul, ← integral_mul_left_eq_self (fun x => (χ x : ℂ)) a]
    simp only [map_mul, Circle.coe_mul]
  have h2 : (1 - (χ a : ℂ)) * ∫ x, (χ x : ℂ) ∂μ = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd (Circle.coe_eq_one.1 (sub_eq_zero.1 h).symm) ha
  · exact h

/-- A set is finite if it embeds into the functions from a finite set to the `N`-th roots of unity.
-/
theorem finite_of_circle_pow {A B : Type*} [Finite B] (N : ℕ) (hN : 0 < N) (f : A → B → Circle)
    (hf : Function.Injective f) (hp : ∀ a b, f a b ^ N = 1) : Finite A := by
  have hS : {z : Circle | z ^ N = 1}.Finite := by
    have h1 : {z : ℂ | z ^ N = 1}.Finite :=
      (Polynomial.nthRootsFinset N (1 : ℂ)).finite_toSet.subset fun z hz =>
        (Polynomial.mem_nthRootsFinset hN 1).2 hz
    refine (h1.preimage (Circle.coe_injective.injOn)).subset fun z hz => ?_
    exact congrArg (fun w : Circle => (w : ℂ)) hz
  have := hS.to_subtype
  refine Finite.of_injective (fun a b => (⟨f a b, hp a b⟩ : {z : Circle | z ^ N = 1})) ?_
  intro a a' h
  exact hf (funext fun b => congrArg Subtype.val (congrFun h b))

include μ in
/-- The polynomials are uniformly dense in `C(G)` (Stone–Weierstrass). -/
theorem span_charG_dense :
    (Submodule.span ℂ (Set.range (charG : PontryaginDual G → C(G, ℂ)))).topologicalClosure
      = ⊤ := by
  set S := Submodule.span ℂ (Set.range (charG : PontryaginDual G → C(G, ℂ))) with hS
  have hmem : ∀ γ, charG γ ∈ S := fun γ => Submodule.subset_span ⟨γ, rfl⟩
  have hone : (1 : C(G, ℂ)) ∈ S := by
    have : charG (1 : PontryaginDual G) = 1 := by
      ext x; show (((1 : PontryaginDual G) x : Circle) : ℂ) = 1
      rw [PontryaginDual.one_apply, Circle.coe_one]
    exact this ▸ hmem 1
  have hmul : ∀ x y, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    have h1 : x * y ∈ S * S := Submodule.mul_mem_mul hx hy
    rw [hS, Submodule.span_mul_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨γ, rfl⟩, _, ⟨γ', rfl⟩, rfl⟩
    exact ⟨γ * γ', rfl⟩
  have hstar : ∀ x, x ∈ S → star x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      convert hmem γ⁻¹ using 1
      ext x
      show conj ((γ x : Circle) : ℂ) = (((γ x)⁻¹ : Circle) : ℂ)
      rw [Circle.coe_inv_eq_conj]
    | zero => simp
    | add x y _ _ hx hy => rw [star_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [star_smul]; exact S.smul_mem _ hx
  let A : StarSubalgebra ℂ C(G, ℂ) :=
    { toSubalgebra := S.toSubalgebra hone hmul
      star_mem' := fun {x} hx => hstar x hx }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨χ, hχ⟩ := exists_char_ne μ x y hxy
    exact ⟨_, ⟨charG χ, hmem χ, rfl⟩, fun h => hχ (Circle.ext h)⟩
  have hA := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  have h2 : closure (A : Set C(G, ℂ)) = Set.univ := by
    rw [← StarSubalgebra.topologicalClosure_coe, hA]; rfl
  exact dense_iff_closure_eq.2 h2

end MainFacts

/-- **The facts about characters** used in Section 6 of the paper. -/
theorem characterFacts : CharacterFacts.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro γ
    exact (charG (Additive.toMul γ)).continuous.measurable
  · intro γ x
    exact Circle.norm_coe _
  · intro i j x
    rfl
  · intro γ hγ
    exact integral_char_eq_zero μ (Additive.toMul γ) (fun h => hγ (toMul_eq_one.1 h))
  · refine Pairwise.countable_of_isOpen_disjoint (X := C(G, ℂ))
      (s := fun γ : PontryaginDual G => Metric.ball (charG γ) (1 / 2)) ?_
      (fun γ => Metric.isOpen_ball) (fun γ => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
    intro γ γ' hne
    rw [Function.onFun, Set.disjoint_left]
    intro F hF hF'
    rw [Metric.mem_ball] at hF hF'
    have hd : dist (charG γ) (charG γ') < 1 := by
      have := dist_triangle_right (charG γ) (charG γ') F
      linarith [dist_comm F (charG γ), dist_comm F (charG γ')]
    have hψ : γ * γ'⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.1 h)
    have hI := integral_char_eq_zero μ _ hψ
    have hint : Integrable (fun x => (((γ * γ'⁻¹) x : Circle) : ℂ)) μ :=
      (continuous_subtypeVal.comp (map_continuous (γ * γ'⁻¹))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : ∫ x, (1 - ((γ * γ'⁻¹) x : ℂ)) ∂μ = 1 := by
      rw [integral_sub (integrable_const _) hint, hI, integral_const]
      simp
    have h2 : ‖∫ x, (1 - ((γ * γ'⁻¹) x : ℂ)) ∂μ‖ ≤
        dist (charG γ) (charG γ') * μ.real Set.univ := by
      refine norm_integral_le_of_norm_le_const (.of_forall fun x => ?_)
      have : (1 - ((γ * γ'⁻¹) x : ℂ)) = ((γ' x : ℂ) - γ x) * (γ' x : ℂ)⁻¹ := by
        show 1 - ((γ x * (γ' x)⁻¹ : Circle) : ℂ) = _
        rw [Circle.coe_mul, Circle.coe_inv, sub_mul, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
      rw [this, norm_mul, norm_inv, Circle.norm_coe, inv_one, mul_one, ← dist_eq_norm, dist_comm]
      exact ContinuousMap.dist_apply_le_dist (f := charG γ) (g := charG γ') x
    rw [h1, norm_one, probReal_univ, mul_one] at h2
    linarith
  · intro hinf
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hpow : ∀ (γ : PontryaginDual G) (x : G) (n : ℕ), (γ ^ n) x = γ x ^ n := by
      intro γ x n
      induction n with
      | zero => rw [pow_zero, pow_zero]; rfl
      | succ n ih => rw [pow_succ, pow_succ, ← ih]; rfl
    have : Finite G := finite_of_circle_pow (Nat.card (PontryaginDual G)) Nat.card_pos
      (fun (x : G) (γ : PontryaginDual G) => γ x)
      (fun x y h => by
        by_contra hxy
        obtain ⟨χ, hχ⟩ := exists_char_ne μ x y hxy
        exact hχ (congrFun h χ))
      (fun x γ => by
        show γ x ^ Nat.card (PontryaginDual G) = 1
        rw [← hpow, pow_card_eq_one']; rfl)
    exact not_finite G
  · intro hfin
    infer_instance
  · intro p _ hp
    show (Submodule.span ℂ (Set.range fun γ : PontryaginDual G =>
      ContinuousMap.toLp p μ ℂ (charG γ))).topologicalClosure = ⊤
    simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
      Function.comp_def] using
      (ContinuousMap.toLp_denseRange ℂ μ ℂ hp).topologicalClosure_map_submodule
        (span_charG_dense μ)

end CharacterBasisGroups
