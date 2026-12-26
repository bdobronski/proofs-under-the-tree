import VariationCompactGroups.CompactVariation.Interface
import VariationCompactGroups.GroupBasis.Characters

/-!
# Passage from polynomials to `L^p(G)`, and convergence

Reference: `variation-compact-groups.tex`, "Proof of Theorems A(i) and B(i)", paragraph
"Convergence". UNCONDITIONAL.

* `extend`: an `r`-variation estimate for a finite family of sums `∑_{γ ∈ A_i}` passes from
  trigonometric polynomials to all of `L^p(G)` with the same constant;
* `extend_bound`, `extend_boundFin`: versions yielding `CompactVariation.Bound` and
  `CompactVariation.BoundFin` directly;
* `zbieznosc`: `CompactVariation.Bound` implies convergence almost everywhere and in `L^p`.

Difference from the paper: almost everywhere convergence is proved through the maximal inequality
(`sup_N |S_N f| ≤ V^r`, since `S_0 f = 0`) and approximation by polynomials, not through the
Cauchy condition obtained by counting jumps.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CompactVariation

universe u

variable {G : Type u} [CommGroup G] [TopologicalSpace G]

private theorem continuous_coeChar (γ : PontryaginDual G) : Continuous fun x => (γ x : ℂ) :=
  continuous_subtypeVal.comp (map_continuous γ)

private theorem eNorm_coeChar (γ : PontryaginDual G) (x : G) : ‖(γ x : ℂ)‖ₑ = 1 := by
  rw [← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one]

variable [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-! ## Fourier coefficients -/

private theorem integrable_mul_conj {f : G → ℂ} (hf : Integrable f μ) (γ : PontryaginDual G) :
    Integrable (fun x => f x * conj (γ x : ℂ)) μ := by
  refine hf.mul_bdd (c := 1)
    (Complex.continuous_conj.comp (continuous_coeChar γ)).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [RCLike.norm_conj, Circle.norm_coe]

private theorem coeff_sub {f g : G → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (γ : PontryaginDual G) : coeff μ (fun x => f x - g x) γ = coeff μ f γ - coeff μ g γ := by
  simp only [coeff, sub_mul]
  exact integral_sub (integrable_mul_conj μ hf γ) (integrable_mul_conj μ hg γ)

private theorem integral_char_mul_conj [DecidableEq (PontryaginDual G)] (δ γ : PontryaginDual G) :
    ∫ x, (δ x : ℂ) * conj (γ x : ℂ) ∂μ = if δ = γ then 1 else 0 := by
  have e : ∀ x, (δ x : ℂ) * conj (γ x : ℂ) = (((δ * γ⁻¹) x : Circle) : ℂ) := by
    intro x
    change _ = (((δ x) * (γ x)⁻¹ : Circle) : ℂ)
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
  simp only [e]
  split_ifs with h
  · subst h
    have h1 : ∀ x, (((δ * δ⁻¹) x : Circle) : ℂ) = 1 := fun x => by
      rw [mul_inv_cancel]
      rfl
    simp only [h1, integral_const, probReal_univ, one_smul]
  · exact GroupBasis.integral_char_eq_zero μ _ fun h' => h (mul_inv_eq_one.1 h')

/-- Fourier coefficients of a trigonometric polynomial. -/
private theorem coeff_poly (b : PontryaginDual G →₀ ℂ) (γ : PontryaginDual G) :
    coeff μ (fun x => ∑ δ ∈ b.support, b δ * (δ x : ℂ)) γ = b γ := by
  classical
  have hint : ∀ δ ∈ b.support,
      Integrable (fun x => b δ * (δ x : ℂ) * conj (γ x : ℂ)) μ := fun δ _ =>
    (((continuous_const.mul (continuous_coeChar δ)).mul
      (Complex.continuous_conj.comp (continuous_coeChar γ)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp only [coeff, Finset.sum_mul]
  rw [integral_finsetSum _ hint]
  simp only [mul_assoc, integral_const_mul, integral_char_mul_conj μ, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

private theorem enorm_coeff_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f : G → ℂ} (hf : AEStronglyMeasurable f μ)
    (γ : PontryaginDual G) : ‖coeff μ f γ‖ₑ ≤ eLpNorm f p μ := by
  have h1 : ‖coeff μ f γ‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun x => ?_))
    rw [eNorm_mul, ← ofReal_norm (conj (γ x : ℂ)), RCLike.norm_conj, Circle.norm_coe,
      ENNReal.ofReal_one, mul_one]
  rw [← eLpNorm_one_eq_lintegral_eNorm hf] at h1
  exact h1.trans (eLpNorm_le_eLpNorm_of_exponent_le hp)

/-! ## Approximation by polynomials -/

private theorem memLp_poly (b : PontryaginDual G →₀ ℂ) (p : ℝ≥0∞) :
    MemLp (fun x => ∑ δ ∈ b.support, b δ * (δ x : ℂ)) p μ := by
  refine MemLp.of_bound (continuous_finsetSum _ fun δ _ =>
    continuous_const.mul (continuous_coeChar δ)).aestronglyMeasurable (∑ δ ∈ b.support, ‖b δ‖)
    (.of_forall fun x => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => le_of_eq ?_)
  rw [norm_mul, Circle.norm_coe, mul_one]

/-- Trigonometric polynomials are dense in `L^p(G)`, `p < ∞`. -/
private theorem exists_poly_approx {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : G → ℂ} (hf : MemLp f p μ)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ b : PontryaginDual G →₀ ℂ,
      eLpNorm (fun x => f x - ∑ γ ∈ b.support, b γ * (γ x : ℂ)) p μ < δ := by
  have hfact : Fact (1 ≤ p) := ⟨hp1⟩
  have hdense := (GroupBasis.charaktery.{u} G μ).2.2.2.2 p hp
  have hmem : hf.toLp f ∈ closure
      (Submodule.span ℂ (Set.range (GroupBasis.charGLp μ p : PontryaginDual G → Lp ℂ p μ)) :
        Set (Lp ℂ p μ)) := by
    have h : hf.toLp f ∈ (Submodule.span ℂ
        (Set.range (GroupBasis.charGLp μ p : PontryaginDual G → Lp ℂ p μ))).topologicalClosure := by
      rw [hdense]
      exact Submodule.mem_top
    exact h
  obtain ⟨g, hg, hfg⟩ := EMetric.mem_closure_iff.mp hmem δ hδ
  obtain ⟨b, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  refine ⟨b, ?_⟩
  have e2 : (b.sum fun γ c => c • GroupBasis.charGLp μ p γ) =ᵐ[μ]
      fun x => ∑ γ ∈ b.support, b γ * (γ x : ℂ) := by
    have h1 : (b.sum fun γ c => c • GroupBasis.charGLp μ p γ) =
        ContinuousMap.toLp p μ ℂ (∑ γ ∈ b.support, b γ • GroupBasis.charG γ) := by
      simp only [Finsupp.sum, map_sum, map_smul, GroupBasis.charGLp]
    rw [h1]
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ
      (∑ γ ∈ b.support, b γ • GroupBasis.charG γ)] with x hx
    rw [hx]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rfl
  rw [Lp.edist_def] at hfg
  refine lt_of_le_of_lt (le_of_eq (eLpNorm_congr_ae ?_)) hfg
  filter_upwards [hf.coeFn_toLp, e2] with x h1 h2
  rw [Pi.sub_apply, h1, h2]

/-! ## Passage to the limit for a finite family -/

/-- **Passage to the limit**: an `r`-variation estimate for a finite family of sums of characters,
valid for trigonometric polynomials, passes to all `f ∈ L^p(G)` with the same constant. -/
theorem extend {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞) (hr : 1 ≤ r) {M : ℕ}
    (A : Fin M → Finset (PontryaginDual G)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ (T : Finset (PontryaginDual G)) (a : PontryaginDual G → ℂ),
      TorusMaximal.nrm p.toReal μ (fun x => TorusVariation.rVar r fun i =>
          pol (fun (γ : PontryaginDual G) (x : G) => (γ x : ℂ)) T a ↑(A i) x) ≤
        C * TorusMaximal.nrm p.toReal μ fun x =>
          ‖pol (fun (γ : PontryaginDual G) (x : G) => (γ x : ℂ)) T a Set.univ x‖ₑ)
    {f : G → ℂ} (hf : MemLp f p μ) :
    eLpNorm (fun x => TorusVariation.rVar r fun i => ∑ γ ∈ A i, coeff μ f γ * (γ x : ℂ)) p μ ≤
      C * eLpNorm f p μ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 ≤ p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.ne).2 hp1
    rw [ENNReal.toReal_one] at this
    exact this.le
  have hP0 : 0 < p.toReal := by linarith
  have hfi : Integrable f μ := hf.integrable hp1.le
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (G → ℂ) → G → Fin M → ℂ,
      Φ = fun g x i => ∑ γ ∈ A i, coeff μ g γ * (γ x : ℂ) := ⟨_, rfl⟩
  have hΦm : ∀ g : G → ℂ, Measurable fun x => TorusVariation.rVar r (Φ g x) := by
    intro g
    refine TorusVariation.measurable_rVar r fun i => ?_
    rw [hΦ]
    exact (continuous_finsetSum _ fun γ _ =>
      continuous_const.mul (continuous_coeChar γ)).measurable
  have hmain : TorusMaximal.nrm p.toReal μ (fun x => TorusVariation.rVar r (Φ f x)) ≤
      C * TorusMaximal.nrm p.toReal μ fun x => ‖f x‖ₑ := by
    obtain ⟨c, hc, hcQ⟩ := (TorusVariation.varNorm r hr).fin_le M
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ i, (A i).card := ⟨_, rfl⟩
    have hbound : ∀ δ : ℝ≥0∞, 0 < δ → TorusMaximal.nrm p.toReal μ (fun x => TorusVariation.rVar r (Φ f x)) ≤
        C * TorusMaximal.nrm p.toReal μ (fun x => ‖f x‖ₑ) + (C + c * N) * δ := by
      intro δ hδ
      obtain ⟨b, hfg⟩ := exists_poly_approx μ hp1.le hp.ne hf hδ
      obtain ⟨g, hg⟩ : ∃ g : G → ℂ, g = fun x => ∑ γ ∈ b.support, b γ * (γ x : ℂ) := ⟨_, rfl⟩
      have hgL : MemLp g p μ := hg ▸ memLp_poly μ b p
      have hgi : Integrable g μ := hgL.integrable hp1.le
      have hum : AEStronglyMeasurable (fun x => f x - g x) μ :=
        hf.aestronglyMeasurable.sub hgL.aestronglyMeasurable
      have hfg' : eLpNorm (fun x => f x - g x) p μ ≤ δ := by
        rw [hg]
        exact hfg.le
      have hfgn : TorusMaximal.nrm p.toReal μ (fun x => ‖f x - g x‖ₑ) ≤ δ := by
        rwa [← TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne hum]
      -- the decomposition `Φ f = Φ g + Φ (f - g)`
      have h1 : ∀ x, TorusVariation.rVar r (Φ f x) ≤ TorusVariation.rVar r (Φ g x) + c * (N * δ) := by
        intro x
        have e1 : Φ f x = fun i => Φ g x i + Φ (fun y => f y - g y) x i := by
          funext i
          simp only [hΦ, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [coeff_sub μ hfi hgi]
          ring
        rw [e1]
        refine ((TorusVariation.varNorm r hr).add_le (Fin M) _ _).trans (add_le_add le_rfl
          (hcQ _ _ fun i => ?_))
        have h2 : ‖Φ (fun y => f y - g y) x i‖ₑ ≤ (A i).card * δ := by
          rw [hΦ]
          refine (eNorm_sum_le _ _).trans ?_
          rw [← nsmul_eq_mul]
          refine Finset.sum_le_card_nsmul _ _ _ fun γ _ => ?_
          rw [eNorm_mul, eNorm_coeChar, mul_one]
          exact (enorm_coeff_le μ hp1.le hum γ).trans hfg'
        refine h2.trans (mul_le_mul' ?_ le_rfl)
        rw [hN]
        exact_mod_cast Finset.single_le_sum (f := fun i => (A i).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      -- the polynomial
      have h2 : TorusMaximal.nrm p.toReal μ (fun x => TorusVariation.rVar r (Φ g x)) ≤
          C * TorusMaximal.nrm p.toReal μ fun x => ‖g x‖ₑ := by
        have e1 : ∀ x, Φ g x = fun i =>
            pol (fun (γ : PontryaginDual G) (x : G) => (γ x : ℂ)) b.support b ↑(A i) x := by
          intro x
          funext i
          have hb : ∀ γ, coeff μ g γ = b γ := fun γ => by
            rw [hg]
            exact coeff_poly μ b γ
          have e2 : pol (fun (γ : PontryaginDual G) (x : G) => (γ x : ℂ)) b.support b ↑(A i) x =
              ∑ γ ∈ b.support ∩ A i, b γ * (γ x : ℂ) := by
            rw [← Finset.sum_ite_mem]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Set.indicator_apply]
            simp only [Finset.mem_coe, ite_mul, zero_mul]
          simp only [hΦ, hb]
          rw [e2]
          refine (Finset.sum_subset Finset.inter_subset_right fun γ hγ hγ' => ?_).symm
          have h0 : γ ∉ b.support := fun hs => hγ' (Finset.mem_inter.2 ⟨hs, hγ⟩)
          rw [Finsupp.notMem_support_iff.1 h0, zero_mul]
        have e3 : ∀ x,
            pol (fun (γ : PontryaginDual G) (x : G) => (γ x : ℂ)) b.support b Set.univ x = g x := by
          intro x
          rw [pol_univ, hg]
        simp only [e1]
        refine (h b.support b).trans (le_of_eq ?_)
        simp only [e3]
      have h3 : TorusMaximal.nrm p.toReal μ (fun x => ‖g x‖ₑ) ≤
          TorusMaximal.nrm p.toReal μ (fun x => ‖f x‖ₑ) + δ := by
        calc _ ≤ TorusMaximal.nrm p.toReal μ (fun x => ‖f x‖ₑ + ‖f x - g x‖ₑ) := by
              refine TorusMaximal.nrm_mono hP0.le (.of_forall fun x => ?_)
              have e2 : g x = f x - (f x - g x) := by ring
              nth_rewrite 1 [e2]
              exact eNorm_sub_le
          _ ≤ _ := TorusMaximal.nrm_add_le hP1 hf.aestronglyMeasurable.eNorm hum.eNorm
          _ ≤ _ := add_le_add le_rfl hfgn
      have hconst : TorusMaximal.nrm p.toReal μ (fun _ => c * (N * δ)) = c * (N * δ) := by
        rw [TorusMaximal.nrm, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
          mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
      calc _ ≤ _ := TorusMaximal.nrm_mono hP0.le (.of_forall h1)
        _ ≤ _ := TorusMaximal.nrm_add_le hP1 (hΦm g).aemeasurable aemeasurable_const
        _ ≤ C * (TorusMaximal.nrm p.toReal μ (fun x => ‖f x‖ₑ) + δ) + c * (N * δ) :=
            add_le_add (h2.trans (mul_le_mul' le_rfl h3)) hconst.le
        _ = _ := by ring
    -- `δ → 0`
    have hK : C + c * N ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨hC, ENNReal.mul_ne_top hc (ENNReal.natCast_ne_top N)⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hδ : (0 : ℝ≥0∞) < ε / (C + c * N + 1) :=
      ENNReal.div_pos (by exact_mod_cast hε.ne') (ENNReal.add_ne_top.2 ⟨hK, ENNReal.one_ne_top⟩)
    refine (hbound _ hδ).trans (add_le_add le_rfl ?_)
    calc (C + c * N) * (ε / (C + c * N + 1)) ≤ (C + c * N + 1) * (ε / (C + c * N + 1)) :=
          mul_le_mul' le_self_add le_rfl
      _ = ε := ENNReal.mul_div_cancel (by simp) (ENNReal.add_ne_top.2 ⟨hK, ENNReal.one_ne_top⟩)
  have e : ∀ x, TorusVariation.rVar r (fun i => ∑ γ ∈ A i, coeff μ f γ * (γ x : ℂ)) =
      TorusVariation.rVar r (Φ f x) := fun x => by rw [hΦ]
  simp only [e]
  rw [TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne (hΦm f).aestronglyMeasurable,
    TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne hf.aestronglyMeasurable]
  simpa only [eNorm_eq_self] using hmain

/-! ## Enumerations: `Bound` and `BoundFin` -/

private theorem continuous_S_dual (e : ℕ ≃ PontryaginDual G) (N : ℕ) (f : G → ℂ) :
    Continuous (S μ e N f) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_coeChar (e j))

/-- An estimate for polynomials in an enumeration `e` of an infinite dual gives `(∗)` on
`L^p(G)`. -/
theorem extend_bound {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞) (hr : 1 ≤ r)
    (e : ℕ ≃ PontryaginDual G) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ (T : Finset (PontryaginDual G)) (a : PontryaginDual G → ℂ),
      TorusMaximal.nrm p.toReal μ (fun x => TorusVariation.rVar r fun N : ℕ =>
          pol (fun (γ : PontryaginDual G) (x : G) => (γ x : ℂ)) T a {γ | e.symm γ < N} x) ≤
        C * TorusMaximal.nrm p.toReal μ fun x =>
          ‖pol (fun (γ : PontryaginDual G) (x : G) => (γ x : ℂ)) T a Set.univ x‖ₑ) :
    Bound μ e p r C.toReal := by
  classical
  intro f hf
  rw [ENNReal.ofReal_toReal hC]
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp.ne
  have hr0 : 0 < r := by linarith
  have hSm : ∀ N, Measurable (S μ e N f) := fun N => (continuous_S_dual μ e N f).measurable
  have hm : ∀ M : ℕ, Measurable fun x => TorusVariation.rVar r fun i : Fin M => S μ e i f x := fun M =>
    TorusVariation.measurable_rVar r fun i => hSm i
  -- a finite segment
  have hfin : ∀ M : ℕ, TorusMaximal.nrm p.toReal μ (fun x => TorusVariation.rVar r fun i : Fin M => S μ e i f x) ≤
      C * TorusMaximal.nrm p.toReal μ fun x => ‖f x‖ₑ := by
    intro M
    have eS : ∀ (i : ℕ) x,
        ∑ γ ∈ (Finset.range i).map e.toEmbedding, coeff μ f γ * (γ x : ℂ) = S μ e i f x := by
      intro i x
      rw [Finset.sum_map]
      rfl
    have h1 := extend μ hp1 hp hr (M := M)
      (fun i : Fin M => (Finset.range i).map e.toEmbedding) hC (fun T a => ?_) hf
    · simp only [eS] at h1
      rw [TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne (hm M).aestronglyMeasurable,
        TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne hf.aestronglyMeasurable] at h1
      simpa only [eNorm_eq_self] using h1
    · refine (TorusMaximal.nrm_mono hP0.le (.of_forall fun x => ?_)).trans (h T a)
      have eA : ∀ i : ℕ, (↑((Finset.range i).map e.toEmbedding) : Set (PontryaginDual G)) =
          {γ | e.symm γ < i} := by
        intro i
        ext γ
        simp
      simp only [eA]
      exact TorusVariation.rVar_comp_le hr0 (φ := fun i : Fin M => (i : ℕ)) (fun i j hij => hij)
        fun N : ℕ => pol (fun (γ : PontryaginDual G) (x : G) => (γ x : ℂ)) T a {γ | e.symm γ < N} x
  -- monotone convergence
  have hmono : Monotone fun (M : ℕ) x => TorusVariation.rVar r fun i : Fin M => S μ e i f x := by
    intro M M' hM x
    exact TorusVariation.rVar_comp_le hr0 (φ := Fin.castLE hM) (fun i j hij => hij)
      fun i : Fin M' => S μ e i f x
  have h1 : ∫⁻ x, (TorusVariation.rVar r fun N : ℕ => S μ e N f x) ^ p.toReal ∂μ ≤
      ⨆ M : ℕ, ∫⁻ x, (TorusVariation.rVar r fun i : Fin M => S μ e i f x) ^ p.toReal ∂μ := by
    rw [← lintegral_iSup (fun M => (hm M).pow_const _)
      fun M M' hM x => ENNReal.rpow_le_rpow (hmono hM x) hP0.le]
    refine lintegral_mono fun x => ?_
    refine (ENNReal.rpow_le_rpow ((TorusVariation.varNorm r hr).nat_le fun N => S μ e N f x)
      hP0.le).trans (le_of_eq ?_)
    exact (ENNReal.orderIsoRpow p.toReal hP0).map_iSup _
  have h2 : ∀ M : ℕ, ∫⁻ x, (TorusVariation.rVar r fun i : Fin M => S μ e i f x) ^ p.toReal ∂μ ≤
      (C * TorusMaximal.nrm p.toReal μ fun x => ‖f x‖ₑ) ^ p.toReal := by
    intro M
    rw [← TorusMaximal.nrm_rpow hP0]
    exact ENNReal.rpow_le_rpow (hfin M) hP0.le
  have hmN : Measurable fun x => TorusVariation.rVar r fun N : ℕ => S μ e N f x :=
    TorusVariation.measurable_rVar r hSm
  rw [TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne hmN.aestronglyMeasurable,
    TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc TorusMaximal.nrm p.toReal μ (fun x => TorusVariation.rVar r fun N : ℕ => S μ e N f x)
      ≤ ((C * TorusMaximal.nrm p.toReal μ fun x => ‖f x‖ₑ) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (h1.trans (iSup_le h2)) (by positivity)
    _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne', ENNReal.rpow_one]

/-- The same for enumerations of a finite dual. -/
theorem extend_boundFin {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞) (hr : 1 ≤ r) {n : ℕ}
    (e : Fin n ≃ PontryaginDual G) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ (T : Finset (PontryaginDual G)) (a : PontryaginDual G → ℂ),
      TorusMaximal.nrm p.toReal μ (fun x => TorusVariation.rVar r fun N : Fin (n + 1) =>
          pol (fun (γ : PontryaginDual G) (x : G) => (γ x : ℂ)) T a
            {γ | (e.symm γ : ℕ) < (N : ℕ)} x) ≤
        C * TorusMaximal.nrm p.toReal μ fun x =>
          ‖pol (fun (γ : PontryaginDual G) (x : G) => (γ x : ℂ)) T a Set.univ x‖ₑ) :
    BoundFin μ e p r C.toReal := by
  classical
  intro f hf
  rw [ENNReal.ofReal_toReal hC]
  have eS : ∀ (N : ℕ) x,
      ∑ γ ∈ (Finset.univ.filter fun j : Fin n => (j : ℕ) < N).map e.toEmbedding,
        coeff μ f γ * (γ x : ℂ) = Sfin μ e N f x := by
    intro N x
    rw [Finset.sum_map]
    rfl
  have h1 := extend μ hp1 hp hr (M := n + 1)
    (fun N : Fin (n + 1) =>
      (Finset.univ.filter fun j : Fin n => (j : ℕ) < (N : ℕ)).map e.toEmbedding)
    hC (fun T a => ?_) hf
  · simpa only [eS] using h1
  · have eA : ∀ N : ℕ,
        (↑((Finset.univ.filter fun j : Fin n => (j : ℕ) < N).map e.toEmbedding) :
          Set (PontryaginDual G)) = {γ | (e.symm γ : ℕ) < N} := by
      intro N
      ext γ
      simp
    simp only [eA]
    exact h T a

/-! ## Convergence -/

/-- `(∗)` implies convergence almost everywhere and in `L^p`. -/
theorem zbieznosc {p : ℝ≥0∞} {r C : ℝ} (hp1 : 1 < p) (hp : p < ∞) (hr : 1 ≤ r)
    (e : ℕ ≃ PontryaginDual G) (h : Bound μ e p r C) {f : G → ℂ} (hf : MemLp f p μ) :
    (∀ᵐ x ∂μ, Tendsto (fun N => S μ e N f x) atTop (𝓝 (f x))) ∧
      Tendsto (fun N => eLpNorm (fun x => S μ e N f x - f x) p μ) atTop (𝓝 0) := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 ≤ p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.ne).2 hp1
    rw [ENNReal.toReal_one] at this
    exact this.le
  have hP0 : 0 < p.toReal := by linarith
  have hr0 : 0 < r := by linarith
  have hfi : Integrable f μ := hf.integrable hp1.le
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0∞, K = ENNReal.ofReal C := ⟨_, rfl⟩
  have hKt : K ≠ ∞ := hK ▸ ENNReal.ofReal_ne_top
  have hK1 : K + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hKt, ENNReal.one_ne_top⟩
  -- maximal inequality
  have hmax : ∀ v : G → ℂ, MemLp v p μ →
      TorusMaximal.nrm p.toReal μ (fun x => ⨆ N : ℕ, ‖S μ e N v x‖ₑ) ≤
        K * TorusMaximal.nrm p.toReal μ fun x => ‖v x‖ₑ := by
    intro v hv
    have hmV : Measurable fun x => TorusVariation.rVar r fun N : ℕ => S μ e N v x :=
      TorusVariation.measurable_rVar r fun N => (continuous_S_dual μ e N v).measurable
    have h1 := h v hv
    rw [TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne hmV.aestronglyMeasurable,
      TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne hv.aestronglyMeasurable, ← hK] at h1
    simp only [eNorm_eq_self] at h1
    refine (TorusMaximal.nrm_mono hP0.le (.of_forall fun x => iSup_le fun N => ?_)).trans h1
    have h2 := TorusVariation.enorm_sub_le_rVar hr0 (fun N : ℕ => S μ e N v x) (Nat.zero_le N)
    have h0 : S μ e 0 v x = 0 := by simp [S]
    simpa only [h0, sub_zero] using h2
  -- common preparation: the approximation `g` and the error function `(K+1) δ`
  have key : ∀ δ : ℝ≥0∞, 0 < δ → ∃ W : G → ℝ≥0∞,
      TorusMaximal.nrm p.toReal μ W ≤ (K + 1) * δ ∧ ∀ᶠ N in atTop, ∀ x, ‖S μ e N f x - f x‖ₑ ≤ W x := by
    intro δ hδ
    obtain ⟨b, hfg⟩ := exists_poly_approx μ hp1.le hp.ne hf hδ
    obtain ⟨g, hg⟩ : ∃ g : G → ℂ, g = fun x => ∑ γ ∈ b.support, b γ * (γ x : ℂ) := ⟨_, rfl⟩
    have hgL : MemLp g p μ := hg ▸ memLp_poly μ b p
    have hgi : Integrable g μ := hgL.integrable hp1.le
    have huL : MemLp (fun x => f x - g x) p μ := hf.sub hgL
    have hum := huL.aestronglyMeasurable
    have hfg' : eLpNorm (fun x => f x - g x) p μ ≤ δ := by
      rw [hg]
      exact hfg.le
    rw [TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne hum] at hfg'
    have hm : Measurable fun x => ⨆ N : ℕ, ‖S μ e N (fun y => f y - g y) x‖ₑ :=
      .iSup fun N => (continuous_S_dual μ e N _).measurable.eNorm
    refine ⟨fun x => (⨆ N : ℕ, ‖S μ e N (fun y => f y - g y) x‖ₑ) + ‖f x - g x‖ₑ, ?_, ?_⟩
    · refine (TorusMaximal.nrm_add_le hP1 hm.aemeasurable hum.eNorm).trans ?_
      rw [add_mul, one_mul]
      exact add_le_add ((hmax _ huL).trans (mul_le_mul' le_rfl hfg')) hfg'
    · filter_upwards [eventually_gt_atTop (b.support.sup fun γ => e.symm γ)] with N hN x
      have hSg : S μ e N g x = g x := by
        have hb : ∀ γ, coeff μ g γ = b γ := fun γ => by
          rw [hg]
          exact coeff_poly μ b γ
        have e2 : S μ e N g x =
            ∑ γ ∈ (Finset.range N).map e.toEmbedding, b γ * (γ x : ℂ) := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun j _ => by rw [hb]; rfl
        have hsub : b.support ⊆ (Finset.range N).map e.toEmbedding := by
          intro γ hγ
          rw [Finset.mem_map_equiv, Finset.mem_range]
          exact (Finset.le_sup (f := fun γ => e.symm γ) hγ).trans_lt hN
        rw [e2, hg]
        refine (Finset.sum_subset hsub fun γ _ hγ => ?_).symm
        rw [Finsupp.notMem_support_iff.1 hγ, zero_mul]
      have hSsub : S μ e N (fun y => f y - g y) x = S μ e N f x - S μ e N g x := by
        simp only [S, coeff_sub μ hfi hgi, sub_mul, Finset.sum_sub_distrib]
      have e1 : S μ e N f x - f x = S μ e N (fun y => f y - g y) x - (f x - g x) := by
        rw [hSsub, hSg]
        ring
      rw [e1]
      exact eNorm_sub_le.trans (add_le_add
        (le_iSup (fun N => ‖S μ e N (fun y => f y - g y) x‖ₑ) N) le_rfl)
  constructor
  · -- almost everywhere
    obtain ⟨Ω, hΩdef⟩ : ∃ Ω : G → ℝ≥0∞,
        Ω = fun x => limsup (fun N => ‖S μ e N f x - f x‖ₑ) atTop := ⟨_, rfl⟩
    have hΩm : AEMeasurable Ω μ := by
      rw [hΩdef]
      refine AEMeasurable.limsup fun N => ?_
      exact ((continuous_S_dual μ e N f).aestronglyMeasurable.sub hf.aestronglyMeasurable).eNorm
    have hΩ : TorusMaximal.nrm p.toReal μ Ω = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
      have hδ : (0 : ℝ≥0∞) < ε / (K + 1) :=
        ENNReal.div_pos (by exact_mod_cast hε.ne') hK1
      obtain ⟨W, hW, hN⟩ := key _ hδ
      rw [zero_add]
      calc TorusMaximal.nrm p.toReal μ Ω ≤ TorusMaximal.nrm p.toReal μ W :=
            TorusMaximal.nrm_mono hP0.le (.of_forall fun x => by
              rw [hΩdef]
              exact limsup_le_of_le (by isBoundedDefault) (hN.mono fun N h => h x))
        _ ≤ _ := hW
        _ = ε := ENNReal.mul_div_cancel (by simp) hK1
    rw [TorusMaximal.nrm, ENNReal.rpow_eq_zero_iff_of_pos (by positivity),
      lintegral_eq_zero_iff' (hΩm.pow_const _)] at hΩ
    filter_upwards [hΩ] with x hx
    have h0 : Ω x = 0 := (ENNReal.rpow_eq_zero_iff_of_pos hP0).mp hx
    rw [hΩdef] at h0
    rw [tendsto_iff_edist_tendsto_0]
    have e0 : ∀ N, edist (S μ e N f x) (f x) = ‖S μ e N f x - f x‖ₑ := fun N => by
      rw [edist_dist, dist_eq_norm, ofReal_norm]
    simp only [e0]
    exact tendsto_of_le_liminf_of_limsup_le zero_le h0.le
  · -- in norm
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hδ : (0 : ℝ≥0∞) < ε / (K + 1) := ENNReal.div_pos hε.ne' hK1
    obtain ⟨W, hW, hN⟩ := key _ hδ
    filter_upwards [hN] with N hN
    have hNm : AEStronglyMeasurable (fun x => S μ e N f x - f x) μ :=
      (continuous_S_dual μ e N f).aestronglyMeasurable.sub hf.aestronglyMeasurable
    rw [TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne hNm]
    refine (TorusMaximal.nrm_mono hP0.le (.of_forall hN)).trans (hW.trans ?_)
    exact ENNReal.mul_div_le

end CompactVariation

#print axioms CompactVariation.extend
#print axioms CompactVariation.extend_bound
#print axioms CompactVariation.extend_boundFin
#print axioms CompactVariation.zbieznosc
