import CharacterBasisGroups.Basic
import CharacterBasisGroups.Enumeration
import CharacterBasisGroups.Model
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Proof of Theorem 1.1 from the intermediate statements

`theorem_1_1_of` derives `Theorem_1_1` from `ModelSystem`, `ModelCuts`, `ModelBoxes`,
`TransferStatement` and `CharacterFacts`. It corresponds to Section 6 of the paper. The enumeration
by blocks is `enumerate`, and the passage to a basis is `basis_of_bound`, both from
`CharacterBasisGroups.Enumeration`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasisGroups

/-! ## Two more rules for `MultBound` -/

section Calculus

variable {I X : Type*} [MeasurableSpace X] {μ : Measure X} {χ : I → X → ℂ} {p : ℝ≥0∞}

theorem MultBound.empty : MultBound μ χ p (∅ : Set I) 0 := fun S a => by
  simp

/-- Difference: `‖E \ F‖_p ≤ ‖E‖_p + ‖F‖_p` for `F ⊆ E`. -/
theorem MultBound.sdiff {E F : Set I} {C D : ℝ≥0∞} (hp : 1 ≤ p)
    (hd : F ⊆ E) (hE : MultBound μ χ p E C) (hF : MultBound μ χ p F D) :
    MultBound μ χ p (E \ F) (C + D) := fun S a => by
  have e : (fun x => ∑ k ∈ S, (E \ F).indicator a k * χ k x) =
      (fun x => ∑ k ∈ S, E.indicator a k * χ k x) - fun x => ∑ k ∈ S, F.indicator a k * χ k x := by
    funext x
    rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Set.indicator_sdiff hd]
    simp only [Pi.sub_apply]
    ring
  rw [e, add_mul]
  exact (eLpNorm_sub_le hp).trans (add_le_add (hE S a) (hF S a))

end Calculus

/-! ## The order on the model and rankings of finite blocks -/

section Order

variable {n r : ℕ} {m : Fin r → ℕ}

/-- A key which describes the order on the model: first the free part, lexicographically, then the
digits from the last to the first. -/
def key (y : (Fin n → ℤ) × (∀ j, ZMod (m j))) : Lex (Fin n → ℤ) ×ₗ Lex (Fin r → ℕ) :=
  toLex (toLex y.1, toLex fun j => (y.2 (Fin.rev j)).val)

private theorem val_rev_rev (x : ∀ j, ZMod (m j)) (j : Fin r) :
    (x (Fin.rev (Fin.rev j))).val = (x j).val := congrArg (fun i => (x i).val) (Fin.rev_rev j)

private theorem eq_of_rev [∀ j, NeZero (m j)] {x y : ∀ j, ZMod (m j)}
    (h : (fun j : Fin r => (x (Fin.rev j)).val) = fun j => (y (Fin.rev j)).val) : x = y := by
  funext j
  have h4 : (x (Fin.rev (Fin.rev j))).val = (y (Fin.rev (Fin.rev j))).val := congrFun h (Fin.rev j)
  rw [val_rev_rev, val_rev_rev] at h4
  exact ZMod.val_injective _ h4

theorem key_injective [∀ j, NeZero (m j)] :
    Function.Injective (key : (Fin n → ℤ) × (∀ j, ZMod (m j)) → _) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨h2, h3⟩ := Prod.mk.inj (toLex.injective h)
  exact Prod.ext (toLex.injective h2) (eq_of_rev (toLex.injective h3))

theorem lastLE_iff [∀ j, NeZero (m j)] (φ b : ∀ j, ZMod (m j)) : LastLE φ b ↔
    toLex (fun j : Fin r => (φ (Fin.rev j)).val) ≤ toLex fun j => (b (Fin.rev j)).val := by
  rw [le_iff_eq_or_lt]
  refine or_congr ⟨fun h => by rw [h], fun h => eq_of_rev (toLex.injective h)⟩ ?_
  constructor
  · rintro ⟨j, hj, hi⟩
    refine ⟨Fin.rev j, fun i hij => ?_, ?_⟩
    · have hij' : i < Fin.rev j := hij
      have h := hi (Fin.rev i) (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact hij')
      exact congrArg ZMod.val h
    · change (φ (Fin.rev (Fin.rev j))).val < (b (Fin.rev (Fin.rev j))).val
      rwa [val_rev_rev, val_rev_rev]
  · rintro ⟨j, hi, hj⟩
    refine ⟨Fin.rev j, hj, fun i hij => ZMod.val_injective _ ?_⟩
    have hij' : Fin.rev i < j := by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact hij
    have h : (φ (Fin.rev (Fin.rev i))).val = (b (Fin.rev (Fin.rev i))).val := hi (Fin.rev i) hij'
    rwa [val_rev_rev, val_rev_rev] at h

/-- The cuts of the model are the initial segments with respect to `key`. -/
theorem cut_iff [∀ j, NeZero (m j)] (y a : (Fin n → ℤ) × (∀ j, ZMod (m j))) :
    (toLex y.1 < toLex a.1 ∨ (y.1 = a.1 ∧ LastLE y.2 a.2)) ↔ key y ≤ key a := by
  rw [key, key, Prod.Lex.toLex_le_toLex, lastLE_iff]
  exact or_congr Iff.rfl (and_congr toLex.injective.eq_iff.symm Iff.rfl)

/-- An injective key with values in a linear order gives a ranking of a finite set. -/
theorem exists_rank {ι L : Type*} [LinearOrder L] (B : Finset ι) (k : ι → L)
    (hk : Set.InjOn k B) : ∃ rk : ι → ℕ, Set.InjOn rk B ∧
      ∀ x ∈ B, ∀ a ∈ B, rk x ≤ rk a ↔ k x ≤ k a := by
  classical
  let rk : ι → ℕ := fun x => (B.filter fun z => k z ≤ k x).card
  have h1 : ∀ x ∈ B, ∀ a ∈ B, rk x ≤ rk a ↔ k x ≤ k a := by
    intro x hx a ha
    constructor
    · intro h
      by_contra! hlt
      have hss : (B.filter fun z => k z ≤ k a) ⊂ B.filter fun z => k z ≤ k x := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun he => ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hz.2.trans hlt.le⟩
        · have : x ∈ B.filter fun z => k z ≤ k a := by
            rw [he]; exact Finset.mem_filter.mpr ⟨hx, le_rfl⟩
          exact absurd (Finset.mem_filter.mp this).2 (not_le.mpr hlt)
      exact absurd (Finset.card_lt_card hss) (not_lt.mpr h)
    · intro h
      refine Finset.card_le_card fun z hz => ?_
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans h⟩
  refine ⟨rk, fun x hx a ha h => hk hx ha ?_, h1⟩
  exact le_antisymm ((h1 x hx a ha).mp h.le) ((h1 a ha x hx).mp h.ge)

end Order

/-! ## Finitely generated subgroups -/

/-- Every finite subset of an abelian group lies in the image of an injective homomorphism from some
`ℤ^n ⊕ ⨁_j ℤ/m_j`. This follows from the structure theorem in Mathlib. -/
theorem exists_model {Γ : Type*} [AddCommGroup Γ] (S : Finset Γ) :
    ∃ (n r : ℕ) (m : Fin r → ℕ) (_ : ∀ j, NeZero (m j))
      (f : (Fin n → ℤ) × (∀ j, ZMod (m j)) →+ Γ), Function.Injective f ∧ ∀ x ∈ S, ∃ y, f y = x := by
  classical
  let H := AddSubgroup.closure (S : Set Γ)
  have : IsAddFG H := (AddSubgroup.fg_iff H).mpr ⟨S, rfl, S.finite_toSet⟩
  obtain ⟨n, ι, _, q, hq, k, ⟨g⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod H
  let ε := (Fintype.equivFin ι).symm
  let m : Fin (Fintype.card ι) → ℕ := fun j => q (ε j) ^ k (ε j)
  have hm : ∀ j, NeZero (m j) := fun j => ⟨pow_ne_zero _ (hq _).ne_zero⟩
  let g1 : (Fin n → ℤ) ≃+ (Fin n →₀ ℤ) := (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).symm.toAddEquiv
  let g2 : (∀ j, ZMod (m j)) ≃+ (∀ i : ι, ZMod (q i ^ k i)) :=
    { Equiv.piCongrLeft (fun i : ι => ZMod (q i ^ k i)) ε with
      map_add' := fun x y => by
        funext i
        obtain ⟨j, rfl⟩ := ε.surjective i
        simp [Equiv.piCongrLeft_apply_apply] }
  let g3 : (∀ i : ι, ZMod (q i ^ k i)) ≃+ (DirectSum ι fun i => ZMod (q i ^ k i)) :=
    (DirectSum.addEquivProd _).symm
  let F := (g1.prodCongr (g2.trans g3)).trans g.symm
  refine ⟨n, _, m, hm, H.subtype.comp F.toAddMonoidHom,
    H.subtype_injective.comp F.injective, fun x hx => ?_⟩
  exact ⟨F.symm ⟨x, AddSubgroup.subset_closure hx⟩, by simp⟩

/-! ## From inequalities on polynomials to operator norms on `L^p(G)` -/

section Operator

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ]

/-- The characters of `G`, indexed by the additive version of the dual group. -/
def chi (γ : Additive (PontryaginDual G)) (x : G) : ℂ := charG γ.toMul x

variable [DecidableEq (PontryaginDual G)]

theorem integral_charG_mul_conj (hs : CharSystem μ (chi : Additive (PontryaginDual G) → G → ℂ))
    (γ δ : PontryaginDual G) : ∫ x, charG δ x * conj (charG γ x) ∂μ = if γ = δ then 1 else 0 := by
  have e : ∀ x, charG δ x * conj (charG γ x) = charG (δ * γ⁻¹) x := by
    intro x
    change (δ x : ℂ) * conj (γ x : ℂ) = ((δ * γ⁻¹) x : Circle)
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
    rfl
  simp_rw [e]
  split_ifs with h
  · subst h
    have : ∀ x, charG (γ * γ⁻¹) x = 1 := by
      intro x
      rw [mul_inv_cancel]
      rfl
    rw [integral_congr_ae (.of_forall this)]
    simp
  · refine hs.integral_eq_zero (Additive.ofMul (δ * γ⁻¹)) fun h0 => h ?_
    exact (mul_inv_eq_one.mp (ofMul_eq_zero.mp h0)).symm

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem coeff_charGLp (hs : CharSystem μ (chi : Additive (PontryaginDual G) → G → ℂ))
    (γ δ : PontryaginDual G) : CharacterBasis.coeff μ p (charG γ) (charGLp μ p δ) = if γ = δ then 1 else 0 := by
  rw [CharacterBasis.coeff_apply, ← integral_charG_mul_conj hs]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ (charG δ)] with x hx
  rw [charGLp, hx]

private theorem poly_ae (S : Finset (PontryaginDual G)) (a : PontryaginDual G → ℂ) :
    (ContinuousMap.toLp p μ ℂ (∑ γ ∈ S, a γ • charG γ) : G → ℂ) =ᵐ[μ]
      fun x => ∑ γ ∈ S, a γ * charG γ x := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ (∑ γ ∈ S, a γ • charG γ)] with x hx
  rw [hx]
  simp

theorem norm_poly (S : Finset (PontryaginDual G)) (a : PontryaginDual G → ℂ) :
    ‖∑ γ ∈ S, a γ • charGLp μ p γ‖ = (eLpNorm (fun x => ∑ γ ∈ S, a γ * charG γ x) p μ).toReal := by
  have h : ∑ γ ∈ S, a γ • charGLp μ p γ = ContinuousMap.toLp p μ ℂ (∑ γ ∈ S, a γ • charG γ) := by
    simp only [charGLp, map_sum, map_smul]
  rw [h, Lp.norm_def, eLpNorm_congr_ae (poly_ae p S a)]

theorem eLpNorm_poly_ne_top (S : Finset (PontryaginDual G)) (a : PontryaginDual G → ℂ) :
    eLpNorm (fun x => ∑ γ ∈ S, a γ * charG γ x) p μ ≠ ∞ := by
  rw [← eLpNorm_congr_ae (poly_ae p S a)]
  exact Lp.eLpNorm_ne_top _

theorem multiplier_poly (hs : CharSystem μ (chi : Additive (PontryaginDual G) → G → ℂ))
    (A S : Finset (PontryaginDual G)) (a : PontryaginDual G → ℂ) :
    CharacterBasis.multiplier μ p charG A (∑ γ ∈ S, a γ • charGLp μ p γ) =
      ∑ γ ∈ S, (if γ ∈ A then a γ else 0) • charGLp μ p γ := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_smul, CharacterBasis.multiplier_apply]
  have h : ∀ y ∈ A, CharacterBasis.coeff μ p (charG y) (charGLp μ p γ) • ContinuousMap.toLp p μ ℂ (charG y) =
      if y = γ then charGLp μ p γ else 0 := by
    intro y _
    rw [coeff_charGLp p hs]
    split_ifs with h
    · rw [h, one_smul, charGLp]
    · rw [zero_smul]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs <;> simp

/-- A `MultBound` for a finite set of characters bounds the norm of the multiplier on `L^p(G)`, by
the density of polynomials. -/
theorem norm_multiplier_le (hs : CharSystem μ (chi : Additive (PontryaginDual G) → G → ℂ))
    (hd : (Submodule.span ℂ (Set.range (charGLp μ p : PontryaginDual G → _))).topologicalClosure = ⊤)
    (A : Finset (PontryaginDual G)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : MultBound μ (chi : Additive (PontryaginDual G) → G → ℂ) p {γ | γ.toMul ∈ A} C) :
    ‖CharacterBasis.multiplier μ p charG A‖ ≤ C.toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f => ?_
  have hcl : IsClosed {f : Lp ℂ p μ | ‖CharacterBasis.multiplier μ p charG A f‖ ≤ C.toReal * ‖f‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hf : f ∈ closure (Submodule.span ℂ (Set.range (charGLp μ p)) : Set (Lp ℂ p μ)) :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr hd) f
  refine closure_minimal (fun g hg => ?_) hcl hf
  obtain ⟨a, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hg
  change ‖CharacterBasis.multiplier μ p charG A (∑ γ ∈ a.support, a γ • charGLp μ p γ)‖ ≤
    _ * ‖∑ γ ∈ a.support, a γ • charGLp μ p γ‖
  rw [multiplier_poly p hs, norm_poly, norm_poly, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hC (eLpNorm_poly_ne_top p _ _)) ?_
  have h1 := h (a.support.map Additive.ofMul.toEmbedding) (fun γ => a γ.toMul)
  simpa [Finset.sum_map, Set.indicator_apply, chi] using h1

end Operator

/-! ## One step of the construction: a new set and a ranking of the new block -/

section Step

/-- One step of the construction. The new set `F` contains the previous set `F₀` and a given set
`S`, and has norm at most `C_p`. Every cut of the new block is its intersection with a set `E` of
norm at most `s_p`. Everything is chosen before `p`. -/
theorem exists_step.{u, w} (hM : ModelSystem) (hT : TransferStatement.{u, 0, w, 0}) {C s : ℝ≥0∞ → ℝ≥0∞}
    (hA : ∀ n N : ℕ, ∃ A : Finset (Fin n → ℤ),
      (∀ y : Fin n → ℤ, (∀ i, |y i| ≤ (N : ℤ)) → y ∈ A) ∧
      ∀ (r : ℕ) (m : Fin r → ℕ) [∀ j, NeZero (m j)] (p : ℝ≥0∞), 1 < p → p < ∞ →
        MultBound (muM n m) (charM n m) p {y | y.1 ∈ A} (C p))
    (hc : ∀ p : ℝ≥0∞, 1 < p → p < ∞ → ∀ (n r : ℕ) (m : Fin r → ℕ) [∀ j, NeZero (m j)]
      (a : Fin n → ℤ) (b : ∀ j, ZMod (m j)), MultBound (muM n m) (charM n m) p
        {y | toLex y.1 < toLex a ∨ (y.1 = a ∧ LastLE y.2 b)} (s p))
    {I : Type u} {X : Type w} [AddCommGroup I] [DecidableEq I] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {χ : I → X → ℂ} (hs : CharSystem μ χ) (F₀ S : Finset I) :
    ∃ (F : Finset I) (rk : I → ℕ), F₀ ⊆ F ∧ S ⊆ F ∧
      (∀ p, 1 < p → p < ∞ → MultBound μ χ p (F : Set I) (C p)) ∧
      Set.InjOn rk ((F \ F₀ : Finset I) : Set I) ∧
      ∀ a ∈ F \ F₀, ∃ E : Set I, (∀ p, 1 < p → p < ∞ → MultBound μ χ p E (s p)) ∧
        ∀ x ∈ F \ F₀, x ∈ E ↔ rk x ≤ rk a := by
  classical
  obtain ⟨n, r, m, hm, f, hf, hS⟩ := exists_model (F₀ ∪ S)
  let g : I → (Fin n → ℤ) × (∀ j, ZMod (m j)) := Function.invFun f
  have hg : ∀ y, g (f y) = y := Function.leftInverse_invFun hf
  let N := (F₀ ∪ S).sup fun x => Finset.univ.sup fun i => ((g x).1 i).natAbs
  obtain ⟨A, hbox, hA⟩ := hA n N
  let F : Finset I := (A ×ˢ (Finset.univ : Finset (∀ j, ZMod (m j)))).map ⟨f, hf⟩
  have hFmem : ∀ x, x ∈ F ↔ ∃ y, y.1 ∈ A ∧ f y = x := by
    intro x
    simp only [F, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true,
      Function.Embedding.coeFn_mk]
  have hsub : F₀ ∪ S ⊆ F := by
    intro x hx
    obtain ⟨y, rfl⟩ := hS x hx
    refine (hFmem _).mpr ⟨y, hbox _ fun i => ?_, rfl⟩
    have h1 : ((g (f y)).1 i).natAbs ≤ N :=
      (Finset.le_sup (f := fun i => ((g (f y)).1 i).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun x => Finset.univ.sup fun i => ((g x).1 i).natAbs) hx)
    rw [hg] at h1
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  obtain ⟨rk, hrk, hle⟩ := exists_rank (F \ F₀) (fun x => key (g x)) (by
    intro x hx y hy h
    obtain ⟨x', -, rfl⟩ := (hFmem x).mp (Finset.mem_sdiff.mp hx).1
    obtain ⟨y', -, rfl⟩ := (hFmem y).mp (Finset.mem_sdiff.mp hy).1
    have h' := key_injective h
    rw [hg, hg] at h'
    rw [h'])
  refine ⟨F, rk, Finset.subset_union_left.trans hsub, Finset.subset_union_right.trans hsub,
    fun p h1 h2 => ?_, hrk, fun a ha => ?_⟩
  · have h := hT I _ X _ μ (muM n m) χ (charM n m) hs (hM n r m) f hf p (C p) _ h1 h2 (hA r m p h1 h2)
    have e : (F : Set I) = f '' {y | y.1 ∈ A} := by
      ext x
      rw [Finset.mem_coe, hFmem]
      rfl
    rwa [e]
  · refine ⟨f '' {y | toLex y.1 < toLex (g a).1 ∨ (y.1 = (g a).1 ∧ LastLE y.2 (g a).2)},
      fun p h1 h2 => hT I _ X _ μ (muM n m) χ (charM n m) hs (hM n r m) f hf p (s p) _ h1 h2
        (hc p h1 h2 n r m (g a).1 (g a).2), fun x hx => ?_⟩
    rw [hle x hx a ha]
    obtain ⟨y, -, rfl⟩ := (hFmem x).mp (Finset.mem_sdiff.mp hx).1
    rw [hf.mem_set_image, hg]
    exact cut_iff y (g a)

end Step

/-- A finite set as a set (an explicit coercion). -/
def asSet {I : Type*} (A : Finset I) : Set I := {x | x ∈ A}

theorem coe_eq_asSet {I : Type*} (A : Finset I) : (A : Set I) = asSet A := rfl

/-- A finite type with an injective ranking can be enumerated in the order of the ranking. -/
theorem exists_fin_enum {α : Type*} [Fintype α] (rk : α → ℕ) (h : Function.Injective rk) :
    ∃ e : Fin (Fintype.card α) ≃ α, ∀ i j, i ≤ j ↔ rk (e i) ≤ rk (e j) := by
  let := LinearOrder.lift' rk h
  let e := Fintype.orderIsoFinOfCardEq α rfl
  exact ⟨e.toEquiv, fun i j => (e.le_iff_le (x := i) (y := j)).symm⟩

/-- **Theorem 1.1 from the intermediate statements.** The constant is `C_p + s_p (C_p + C_p) + s_p`.
-/
theorem theorem_1_1_of.{u} (hM : ModelSystem) (hC : ModelCuts) (hP : ModelBoxes)
    (hT : TransferStatement.{u, 0, u, 0}) (hK : CharacterFacts.{u}) : Theorem_1_1.{u} := by
  classical
  obtain ⟨C, hCtop, hA⟩ := hP
  choose! s hs using hC
  let K : ℝ≥0∞ → ℝ≥0∞ := fun p => C p + s p * (C p + C p) + s p
  have hKtop : ∀ p, 1 < p → p < ∞ → K p ≠ ∞ := by
    intro p h1 h2
    have := hCtop p h1 h2
    have := (hs p h1 h2).1
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨‹_›, ENNReal.mul_ne_top ‹_›
      (ENNReal.add_ne_top.mpr ⟨‹_›, ‹_›⟩)⟩, ‹_›⟩
  refine ⟨fun p => (K p).toReal, ?_⟩
  intro G _ _ _ _ _ _ _ μ _ _
  obtain ⟨hsys, hcount, hinf, hfin, hdense⟩ := hK G μ
  change CharSystem μ (chi : Additive (PontryaginDual G) → G → ℂ) at hsys
  have step := exists_step hM hT hA (fun p h1 h2 => (hs p h1 h2).2) hsys
  constructor
  · intro hG
    have := hinf hG
    have : Infinite (Additive (PontryaginDual G)) := this
    have : Countable (Additive (PontryaginDual G)) := hcount
    obtain ⟨γ, hγ⟩ := exists_surjective_nat (Additive (PontryaginDual G))
    choose st rk h1 h2 h3 h4 h5 using step
    let F : ℕ → Finset (Additive (PontryaginDual G)) :=
      fun k => Nat.rec ∅ (fun k Fk => st Fk {γ k}) k
    have hF : ∀ k, F (k + 1) = st (F k) {γ k} := fun k => rfl
    have hmono : ∀ k, F k ⊆ F (k + 1) := fun k => h1 _ _
    obtain ⟨e, he⟩ := enumerate F (fun k => rk (F k) {γ k}) rfl hmono (fun x => by
      obtain ⟨k, rfl⟩ := hγ x
      exact ⟨k + 1, h2 _ _ (Finset.mem_singleton_self _)⟩) (fun k => h4 _ _)
    let e' : ℕ ≃ PontryaginDual G := e.trans Additive.toMul
    refine ⟨e', fun p _ hp1 hp2 => ?_⟩
    have hFb : ∀ k : ℕ, MultBound μ chi p (asSet (F k)) (C p) := by
      intro k
      cases k with
      | zero =>
        have h0 : asSet (F 0) = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
          Finset.notMem_empty x hx
        rw [h0]
        exact MultBound.empty.mono zero_le
      | succ k => exact h3 _ _ p hp1 hp2
    have hb : ∀ j, ‖CharacterBasis.multiplier μ p charG ((Finset.range j).map e'.toEmbedding)‖ ≤
        (K p).toReal := by
      intro j
      refine norm_multiplier_le p hsys (hdense p hp2.ne) _ (hKtop p hp1 hp2) ?_
      have e1 : {δ : Additive (PontryaginDual G) |
          δ.toMul ∈ (Finset.range j).map e'.toEmbedding} =
          ((Finset.range j).map e.toEmbedding : Finset _) := by
        ext δ
        simp only [Set.mem_ofPred_eq, Finset.mem_map, Finset.coe_map, Set.mem_image,
          Finset.mem_coe, Equiv.coe_toEmbedding]
        exact Iff.rfl
      rw [e1]
      cases j with
      | zero => simpa using (MultBound.empty (μ := μ) (χ := chi) (p := p)).mono zero_le
      | succ l =>
        obtain ⟨k, ha, hpre⟩ := he l
        obtain ⟨E, hE, hEx⟩ := h5 _ _ (e l) ha
        have e2 : (((Finset.range (l + 1)).map e.toEmbedding : Finset _) :
            Set (Additive (PontryaginDual G))) =
            asSet (F k) ∪ (E ∩ (asSet (F (k + 1)) \ asSet (F k))) := by
          rw [hpre]
          ext x
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.coe_filter, asSet,
            Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_sdiff]
          refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
          · exact ⟨(hEx x h.1).mpr h.2, Finset.mem_sdiff.mp h.1⟩
          · have hx : x ∈ F (k + 1) \ F k := Finset.mem_sdiff.mpr h.2
            exact ⟨hx, (hEx x hx).mp h.1⟩
        rw [e2]
        refine (MultBound.union hp1.le ?_ (hFb k) ((hE p hp1 hp2).inter
          (MultBound.sdiff hp1.le (fun x hx => hmono k hx)
            (hFb (k + 1)) (hFb k)))).mono le_self_add
        exact Set.disjoint_left.mpr fun x hx h => h.2.2 hx
    refine ⟨?_, hb⟩
    obtain ⟨b, hb1, -⟩ := basis_of_bound (charGLp μ p : PontryaginDual G → _)
      (fun γ => CharacterBasis.coeff μ p (charG γ)) (coeff_charGLp p hsys) (hdense p hp2.ne) e' hb
    have := CharacterBasis.isSchauderBasis_of_mathlib b
    rwa [hb1] at this
  · intro hG
    have := hfin hG
    have : Finite (Additive (PontryaginDual G)) := this
    have := Fintype.ofFinite (Additive (PontryaginDual G))
    obtain ⟨F, rk, -, h2, -, h4, h5⟩ := step ∅ Finset.univ
    have hFu : F \ ∅ = Finset.univ := by
      rw [Finset.sdiff_empty]
      exact Finset.univ_subset_iff.mp h2
    rw [hFu] at h4 h5
    obtain ⟨e, he⟩ := exists_fin_enum rk (fun x y h => h4 (by simp) (by simp) h)
    let e' : Fin (Fintype.card (Additive (PontryaginDual G))) ≃ PontryaginDual G :=
      e.trans Additive.toMul
    refine ⟨_, e', fun p _ hp1 hp2 => ⟨fun f => ?_, fun k => ?_⟩⟩
    · have := Fintype.ofEquiv _ e'
      have hid : ∀ f : Lp ℂ p μ, CharacterBasis.multiplier μ p charG Finset.univ f = f := by
        intro f
        have hcl : IsClosed {f : Lp ℂ p μ | CharacterBasis.multiplier μ p charG Finset.univ f = f} :=
          isClosed_eq (by fun_prop) continuous_id
        have hf : f ∈ closure (Submodule.span ℂ (Set.range (charGLp μ p)) : Set (Lp ℂ p μ)) :=
          (Submodule.dense_iff_topologicalClosure_eq_top.mpr (hdense p hp2.ne)) f
        refine closure_minimal (fun g hg => ?_) hcl hf
        obtain ⟨a, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hg
        change CharacterBasis.multiplier μ p charG Finset.univ (∑ γ ∈ a.support, a γ • charGLp μ p γ) =
          ∑ γ ∈ a.support, a γ • charGLp μ p γ
        rw [multiplier_poly p hsys]
        simp
      refine ⟨fun l => CharacterBasis.coeff μ p (charG (e' l)) f, ?_, fun a ha => ?_⟩
      · have h := hid f
        rw [CharacterBasis.multiplier_apply] at h
        rw [← Equiv.sum_comp e'] at h
        exact h
      · funext l
        change a l = _
        rw [← ha, map_sum]
        simp only [map_smul, coeff_charGLp p hsys, e'.injective.eq_iff, smul_eq_mul, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · refine norm_multiplier_le p hsys (hdense p hp2.ne) _ (hKtop p hp1 hp2) ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using (MultBound.empty (μ := μ) (χ := chi) (p := p)).mono zero_le
      · have hd : 0 < Fintype.card (Additive (PontryaginDual G)) := Fintype.card_pos
        let i : Fin (Fintype.card (Additive (PontryaginDual G))) :=
          ⟨min (k - 1) (Fintype.card (Additive (PontryaginDual G)) - 1), by omega⟩
        obtain ⟨E, hE, hEx⟩ := h5 (e i) (Finset.mem_univ _)
        have e1 : {δ : Additive (PontryaginDual G) | δ.toMul ∈
            (Finset.univ.filter fun l : Fin (Fintype.card (Additive (PontryaginDual G))) =>
              (l : ℕ) < k).map e'.toEmbedding} = E := by
          ext δ
          rw [hEx δ (Finset.mem_univ _)]
          obtain ⟨l, rfl⟩ := e.surjective δ
          rw [← he, Set.mem_ofPred_eq, Fin.le_def]
          have h0 : (e l).toMul = e'.toEmbedding l := rfl
          rw [h0, Finset.mem_map' e'.toEmbedding, Finset.mem_filter]
          have := l.isLt
          change _ ∧ (l : ℕ) < k ↔ (l : ℕ) ≤ min (k - 1) (_ - 1)
          simp only [Finset.mem_univ, true_and]
          omega
        rw [e1]
        exact (hE p hp1 hp2).mono le_add_self

end CharacterBasisGroups
