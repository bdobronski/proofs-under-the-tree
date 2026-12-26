import VariationCompactGroups.CompactVariation.Transference
import VariationCompactGroups.CompactVariation.Embedding
import VariationCompactGroups.CompactVariation.LexModel
import VariationCompactGroups.CompactVariation.Assembly
import VariationCompactGroups.CompactVariation.Extension
import VariationCompactGroups.GroupBasis.Model
import VariationCompactGroups.GroupBasis.Characters
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Fintype.Sort

/-!
# Theorems A(i) and B(i)

Paper: `variation-compact-groups.tex`, section "Proof of Theorems A(i) and B(i)". The statements
are exactly `CompactVariation.Theorem_A_i` and `CompactVariation.Theorem_B_i` from
`CompactVariation.Statements`.

**Conditional results.** Besides the hypothesis from the literature
`TorusVariation.VariationalCarleson`, the theorems `theorem_A_i_of`, `theorem_B_i_of` take as
explicit hypotheses three results of other modules (they are supplied in `CompactVariation.Main`):

* `czescI : TorusVariation.VariationalCarleson → CzescI`;
* `konce`: the variation of the projections onto `F_k`;
* `bloki_unimod`: blocks with coefficients of modulus at most `1`.

Auxiliary results proved here:

* `rdzen_przeniesiony`: `rdzen` transferred from the models `Md d` to an arbitrary system of
  characters whose frequency group embeds in `U` (embedding into a model and transference of the
  joint distribution);
* `exists_enum_inf`, `exists_enum_fin`: an enumeration compatible with the order given by a number;
* `rVar_enum_le`: passage from the numbers `rkU` to the positions in the enumeration.
-/

open MeasureTheory Filter Topology
open scoped ENNReal Nat

noncomputable section

namespace CompactVariation

universe u

/-! ## Transferring `rdzen` to an abstract system of characters -/

/-- `rdzen` for an arbitrary system of characters `χ` with frequency group `I` embedded in `U`.
The constant does not depend on `I`, `X`, `μ`, `χ` or the embedding. -/
theorem rdzen_przeniesiony (hLex : LexModel) {p : ℝ≥0∞} {r : ℝ} (h : Admissible p r)
    (hkonce : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ),
      TorusMaximal.nrm p.toReal (μd d) (fun x => TorusVariation.rVar r fun k : Fin (d + 1) =>
          pol (χd d) T a {y | emb d y ∈ F k} x) ≤
        C * TorusMaximal.nrm p.toReal (μd d) fun x => ‖pol (χd d) T a Set.univ x‖ₑ)
    (hbloki : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ),
      ∀ c : ℕ → ℂ, (∀ k, ‖c k‖ ≤ 1) →
      TorusMaximal.nrm p.toReal (μd d) (fun x => ‖∑ k ∈ Finset.range d,
          c k * pol (χd d) T a {y | emb d y ∈ F (k + 1) \ F k} x‖ₑ) ≤
        C * TorusMaximal.nrm p.toReal (μd d) fun x => ‖pol (χd d) T a Set.univ x‖ₑ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (I : Type u) [AddCommGroup I] (X : Type u) [MeasurableSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] (χ : I → X → ℂ), GroupBasis.CharSystem μ χ →
      ∀ θ : I →+ U, Function.Injective θ → ∀ (T : Finset I) (a : I → ℂ),
      TorusMaximal.nrm p.toReal μ (fun x => TorusVariation.rVar r fun W : ℕ =>
          pol χ T a {i | rkU (θ i) < W} x) ≤
        C * TorusMaximal.nrm p.toReal μ fun x => ‖pol χ T a Set.univ x‖ₑ := by
  classical
  obtain ⟨C, hC, hR⟩ := rdzen hLex h hkonce hbloki
  refine ⟨C, hC, fun I _ X _ μ _ χ hχ θ hθ T a => ?_⟩
  -- a model `Md d` containing the whole spectrum, and its image in `F d`
  obtain ⟨d₀, hd₀⟩ := exists_emb (T.image θ)
  choose k hk using F_cover
  obtain ⟨d, hd⟩ : ∃ d, d = max (max d₀ (T.sup fun i => k (θ i))) 1 := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := hd ▸ le_max_right _ _
  have hex : ∀ i : T, ∃ y : Md d, emb d y = θ i := fun i =>
    hd₀ d (hd ▸ (le_max_left _ _).trans (le_max_left _ _)) _ (Finset.mem_image_of_mem θ i.property)
  choose v hv using hex
  have hvinj : Function.Injective v := fun i j hij =>
    Subtype.ext (hθ (by rw [← hv i, ← hv j, hij]))
  have hF : ∀ i : T, emb d (v i) ∈ F d := fun i => by
    rw [hv]
    refine F_mono ?_ (hk (θ i))
    rw [hd]
    exact (Finset.le_sup (f := fun i => k (θ i)) i.property).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (Md d), T' = Finset.univ.map ⟨v, hvinj⟩ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Md d → ℂ, b = Function.extend v (fun i : T => a i) 0 := ⟨_, rfl⟩
  have hbv : ∀ i : T, b (v i) = a i := fun i => by
    rw [hb]
    exact hvinj.extend_apply _ _ i
  -- the same integer relations
  have hrel : ∀ c : T → ℤ, ∑ i, c i • (i : I) = 0 ↔ ∑ i, c i • v i = 0 := by
    intro c
    have e1 : emb d (∑ i, c i • v i) = θ (∑ i, c i • (i : I)) := by
      simp only [map_sum, map_zsmul, hv]
    rw [← map_eq_zero_iff θ hθ, ← e1, map_eq_zero_iff (emb d) (emb_injective d)]
  have hmodel : GroupBasis.CharSystem (μd d) (χd d) := GroupBasis.modelSystem d d (fun _ : Fin d => d !)
  -- polynomials as functions of the joint value of the characters
  obtain ⟨V, hV⟩ : ∃ V : (T → ℂ) → ℝ≥0∞, V = fun z => TorusVariation.rVar r fun W : ℕ =>
      ∑ i : T, {j : T | rkU (θ j) < W}.indicator (fun j : T => a j) i * z i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : (T → ℂ) → ℝ≥0∞, A = fun z => ‖∑ i : T, a i * z i‖ₑ := ⟨_, rfl⟩
  have hVm : Measurable V := by
    rw [hV]
    exact TorusVariation.measurable_rVar r fun W =>
      Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).const_mul _
  have hAm : Measurable A := by
    rw [hA]
    exact (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).const_mul _).eNorm
  have eV : ∀ x, (TorusVariation.rVar r fun W : ℕ => pol χ T a {i | rkU (θ i) < W} x) =
      V fun i : T => χ i x := by
    intro x
    simp only [hV]
    refine congrArg (TorusVariation.rVar r) (funext fun W => ?_)
    unfold pol
    rw [← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have eA : ∀ x, ‖pol χ T a Set.univ x‖ₑ = A fun i : T => χ i x := by
    intro x
    simp only [hA]
    rw [pol_univ, ← Finset.sum_coe_sort T]
  have eV' : ∀ x, (TorusVariation.rVar r fun W : ℕ => pol (χd d) T' b {y | rkU (emb d y) < W} x) =
      V fun i : T => χd d (v i) x := by
    intro x
    simp only [hV]
    refine congrArg (TorusVariation.rVar r) (funext fun W => ?_)
    unfold pol
    rw [hT', Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.Embedding.coeFn_mk, Set.indicator_apply, Set.mem_ofPred_eq, hv, hbv]
  have eA' : ∀ x, ‖pol (χd d) T' b Set.univ x‖ₑ = A fun i : T => χd d (v i) x := by
    intro x
    simp only [hA]
    rw [pol_univ, hT', Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, hbv]
  -- transferring the norms
  have htr : ∀ Φ : (T → ℂ) → ℝ≥0∞, Measurable Φ →
      TorusMaximal.nrm p.toReal μ (fun x => Φ fun i : T => χ i x) =
        TorusMaximal.nrm p.toReal (μd d) fun x => Φ fun i : T => χd d (v i) x := by
    intro Φ hΦ
    unfold TorusMaximal.nrm
    rw [lintegral_transfer hχ hmodel (fun i : T => (i : I)) v hrel
      (Φ := fun z => Φ z ^ p.toReal) (hΦ.pow_const _)]
  have h1 := hR d hd1 T' b (fun y hy => by
    rw [hT', Finset.mem_map] at hy
    obtain ⟨i, -, rfl⟩ := hy
    exact hF i)
  simp only [eV', eA'] at h1
  simp only [eV, eA]
  rw [htr V hVm, htr A hAm]
  exact h1

/-! ## Enumerations compatible with a number -/

/-- An infinite set numbered injectively in `ℕ` has an enumeration compatible with the numbers. -/
theorem exists_enum_inf {A : Type*} [Infinite A] (f : A → ℕ) (hf : Function.Injective f) :
    ∃ e : ℕ ≃ A, ∀ a b, e.symm a ≤ e.symm b ↔ f a ≤ f b := by
  have : Infinite (Set.range f) := (Set.infinite_range_of_injective hf).to_subtype
  refine ⟨(Nat.Subtype.orderIsoOfNat (Set.range f)).toEquiv.trans
    (Equiv.ofInjective f hf).symm, fun a b => ?_⟩
  exact (Nat.Subtype.orderIsoOfNat (Set.range f)).symm.le_iff_le

/-- The same for a finite set. -/
theorem exists_enum_fin {A : Type*} [Finite A] (f : A → ℕ) (hf : Function.Injective f) :
    ∃ e : Fin (Nat.card A) ≃ A, ∀ a b, e.symm a ≤ e.symm b ↔ f a ≤ f b := by
  have := Fintype.ofFinite A
  let _ : LinearOrder A := LinearOrder.lift' f hf
  refine ⟨(monoEquivOfFin A (Nat.card_eq_fintype_card (α := A)).symm).toEquiv, fun a b => ?_⟩
  exact (monoEquivOfFin A (Nat.card_eq_fintype_card (α := A)).symm).symm.le_iff_le

/-- Partial sums in an enumeration compatible with the number `f` are controlled by the sums over
`{f < W}`. -/
theorem rVar_enum_le {I X : Type*} {r : ℝ} (hr : 0 < r) (χ : I → X → ℂ) (T : Finset I) (a : I → ℂ)
    (n f : I → ℕ) (h : ∀ i j, n i ≤ n j ↔ f i ≤ f j) (x : X) :
    (TorusVariation.rVar r fun N : ℕ => pol χ T a {i | n i < N} x) ≤
      TorusVariation.rVar r fun W : ℕ => pol χ T a {i | f i < W} x :=
  rVar_key_le hr χ T a (fun i => n i + 1) (fun i => f i + 1)
    (fun i _ j _ => by simp only [Nat.add_le_add_iff_right, h]) 0 (fun _ _ => Nat.succ_pos _) x

/-! ## The theorems -/

/-- **Theorem A(i)**, CONDITIONAL: on `TorusVariation.VariationalCarleson` and on the results
`czescI`, `konce`, `bloki_unimod` given as hypotheses. -/
theorem theorem_A_i_of (h : TorusVariation.VariationalCarleson) (czescI : TorusVariation.VariationalCarleson → CzescI)
    (konce : ∀ {p : ℝ≥0∞} {r : ℝ}, 1 < p → p < ∞ → 2 < r →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ),
        TorusMaximal.nrm p.toReal (μd d) (fun x => TorusVariation.rVar r fun k : Fin (d + 1) =>
            pol (χd d) T a {y | emb d y ∈ F k} x) ≤
          C * TorusMaximal.nrm p.toReal (μd d) fun x => ‖pol (χd d) T a Set.univ x‖ₑ)
    (bloki_unimod : ∀ {p : ℝ≥0∞}, 1 < p → p < ∞ →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ),
        ∀ c : ℕ → ℂ, (∀ k, ‖c k‖ ≤ 1) →
          TorusMaximal.nrm p.toReal (μd d) (fun x => ‖∑ k ∈ Finset.range d,
              c k * pol (χd d) T a {y | emb d y ∈ F (k + 1) \ F k} x‖ₑ) ≤
            C * TorusMaximal.nrm p.toReal (μd d) fun x => ‖pol (χd d) T a Set.univ x‖ₑ) :
    Theorem_A_i.{u} := by
  classical
  have hLex : LexModel := lexModel (czescI h)
  have key : ∀ (p : ℝ≥0∞) (r : ℝ), Admissible p r →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (I : Type u) [AddCommGroup I] (X : Type u) [MeasurableSpace X]
        (μ : Measure X) [IsProbabilityMeasure μ] (χ : I → X → ℂ), GroupBasis.CharSystem μ χ →
        ∀ θ : I →+ U, Function.Injective θ → ∀ (T : Finset I) (a : I → ℂ),
        TorusMaximal.nrm p.toReal μ (fun x => TorusVariation.rVar r fun W : ℕ =>
            pol χ T a {i | rkU (θ i) < W} x) ≤
          C * TorusMaximal.nrm p.toReal μ fun x => ‖pol χ T a Set.univ x‖ₑ := fun p r hpr =>
    rdzen_przeniesiony hLex hpr
      (konce hpr.1 hpr.2.1 (max_lt_iff.1 hpr.2.2).1) (bloki_unimod hpr.1 hpr.2.1)
  choose C hC hbound using key
  refine ⟨fun p r => if hpr : Admissible p r then (C p r hpr).toReal else 0, ?_⟩
  intro G _ _ _ _ _ _ _ _ μ _ _
  obtain ⟨hsys, hcount, hinf, -, -⟩ := GroupBasis.charaktery.{u} G μ
  have : Countable (Additive (PontryaginDual G)) := hcount
  have : Infinite (PontryaginDual G) := hinf inferInstance
  obtain ⟨θ, hθ⟩ := exists_embU (Additive (PontryaginDual G))
  obtain ⟨rk, hrk⟩ : ∃ rk : PontryaginDual G → ℕ, rk = fun γ => rkU (θ (Additive.ofMul γ)) :=
    ⟨_, rfl⟩
  have hrkinj : Function.Injective rk := by
    rw [hrk]
    exact fun γ δ hγδ => Additive.ofMul.injective (hθ (rkU_injective hγδ))
  obtain ⟨e, he⟩ := exists_enum_inf rk hrkinj
  have hB : ∀ (p : ℝ≥0∞) (r : ℝ) (hpr : Admissible p r), Bound μ e p r (C p r hpr).toReal := by
    intro p r hpr
    have hr2 : 2 < r := (max_lt_iff.1 hpr.2.2).1
    refine extend_bound μ hpr.1 hpr.2.1 (by linarith) e (hC p r hpr) fun T a => ?_
    have hP0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
    refine (TorusMaximal.nrm_mono hP0 (.of_forall fun x => ?_)).trans
      (hbound p r hpr (Additive (PontryaginDual G)) G μ _ hsys θ hθ T a)
    refine (rVar_enum_le (by linarith : (0 : ℝ) < r) _ T a (fun γ => e.symm γ) rk
      (fun γ δ => he γ δ) x).trans_eq ?_
    rw [hrk]
    rfl
  refine ⟨e, fun p r hpr => ?_, fun p hp1 hp f hf => ?_⟩
  · simp only [dite_eq_left hpr]
    exact hB p r hpr
  · have hpr : Admissible p (max 2 (TorusVariation.conjExp p) + 1) := ⟨hp1, hp, lt_add_one _⟩
    exact zbieznosc μ hp1 hp (by linarith [le_max_left (2 : ℝ) (TorusVariation.conjExp p)]) e (hB _ _ hpr) hf

/-- **Theorem B(i)**, CONDITIONAL, under the same hypotheses. -/
theorem theorem_B_i_of (h : TorusVariation.VariationalCarleson) (czescI : TorusVariation.VariationalCarleson → CzescI)
    (konce : ∀ {p : ℝ≥0∞} {r : ℝ}, 1 < p → p < ∞ → 2 < r →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ),
        TorusMaximal.nrm p.toReal (μd d) (fun x => TorusVariation.rVar r fun k : Fin (d + 1) =>
            pol (χd d) T a {y | emb d y ∈ F k} x) ≤
          C * TorusMaximal.nrm p.toReal (μd d) fun x => ‖pol (χd d) T a Set.univ x‖ₑ)
    (bloki_unimod : ∀ {p : ℝ≥0∞}, 1 < p → p < ∞ →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ d, 1 ≤ d → ∀ (T : Finset (Md d)) (a : Md d → ℂ),
        ∀ c : ℕ → ℂ, (∀ k, ‖c k‖ ≤ 1) →
          TorusMaximal.nrm p.toReal (μd d) (fun x => ‖∑ k ∈ Finset.range d,
              c k * pol (χd d) T a {y | emb d y ∈ F (k + 1) \ F k} x‖ₑ) ≤
            C * TorusMaximal.nrm p.toReal (μd d) fun x => ‖pol (χd d) T a Set.univ x‖ₑ) :
    Theorem_B_i.{u} := by
  classical
  have hLex : LexModel := lexModel (czescI h)
  have key : ∀ (p : ℝ≥0∞) (r : ℝ), Admissible p r →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (I : Type u) [AddCommGroup I] (X : Type u) [MeasurableSpace X]
        (μ : Measure X) [IsProbabilityMeasure μ] (χ : I → X → ℂ), GroupBasis.CharSystem μ χ →
        ∀ θ : I →+ U, Function.Injective θ → ∀ (T : Finset I) (a : I → ℂ),
        TorusMaximal.nrm p.toReal μ (fun x => TorusVariation.rVar r fun W : ℕ =>
            pol χ T a {i | rkU (θ i) < W} x) ≤
          C * TorusMaximal.nrm p.toReal μ fun x => ‖pol χ T a Set.univ x‖ₑ := fun p r hpr =>
    rdzen_przeniesiony hLex hpr
      (konce hpr.1 hpr.2.1 (max_lt_iff.1 hpr.2.2).1) (bloki_unimod hpr.1 hpr.2.1)
  choose C hC hbound using key
  refine ⟨fun p r => if hpr : Admissible p r then (C p r hpr).toReal else 0, ?_⟩
  intro G _ _ _ _ _ _ _ _ μ _ _
  obtain ⟨hsys, hcount, -, hfin, -⟩ := GroupBasis.charaktery.{u} G μ
  have : Countable (Additive (PontryaginDual G)) := hcount
  have : Finite (PontryaginDual G) := hfin inferInstance
  obtain ⟨θ, hθ⟩ := exists_embU (Additive (PontryaginDual G))
  obtain ⟨rk, hrk⟩ : ∃ rk : PontryaginDual G → ℕ, rk = fun γ => rkU (θ (Additive.ofMul γ)) :=
    ⟨_, rfl⟩
  have hrkinj : Function.Injective rk := by
    rw [hrk]
    exact fun γ δ hγδ => Additive.ofMul.injective (hθ (rkU_injective hγδ))
  obtain ⟨e, he⟩ := exists_enum_fin rk hrkinj
  refine ⟨e, fun p r hpr => ?_⟩
  simp only [dite_eq_left hpr]
  have hr2 : 2 < r := (max_lt_iff.1 hpr.2.2).1
  have hr0 : 0 < r := by linarith
  refine extend_boundFin μ hpr.1 hpr.2.1 (by linarith) e (hC p r hpr) fun T a => ?_
  have hP0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  refine (TorusMaximal.nrm_mono hP0 (.of_forall fun x => ?_)).trans
    (hbound p r hpr (Additive (PontryaginDual G)) G μ _ hsys θ hθ T a)
  refine (TorusVariation.rVar_comp_le hr0
    (show Monotone fun N : Fin (Nat.card (PontryaginDual G) + 1) => (N : ℕ) from
      fun _ _ hNM => hNM) (fun N : ℕ =>
      pol (fun (γ : PontryaginDual G) (x : G) => (γ x : ℂ)) T a
        {γ | (e.symm γ : ℕ) < N} x)).trans ?_
  refine (rVar_enum_le hr0 _ T a (fun γ => (e.symm γ : ℕ)) rk (fun γ δ => he γ δ) x).trans_eq ?_
  rw [hrk]
  rfl

end CompactVariation

#print axioms CompactVariation.rdzen_przeniesiony
#print axioms CompactVariation.theorem_A_i_of
#print axioms CompactVariation.theorem_B_i_of
