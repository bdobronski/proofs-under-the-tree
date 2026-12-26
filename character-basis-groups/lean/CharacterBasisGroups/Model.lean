import CharacterBasis.Main
import CharacterBasisGroups.Basic

/-!
# The model `ℤ^n ⊕ Φ`

The part "The groups `ℤ^n ⊕ Φ`" of Section 6 of the paper, and the rules (2.1) for multiplier norms.
Three of the statements from `CharacterBasisGroups.Basic` are proved here:
* `modelSystem`: the characters of the model form a character system;
* `modelBoxes`: the sets `A × Φ` with `A` from Theorem 1.2, with the constant `max(1, C_p)`;
* `modelCuts`: the cuts of the order, with the constant `(1 + ρ_p) + Y_p`; Lemma 4.2
  (`FiniteGroupBound`) is a hypothesis here.

Theorem 1.2 and the theorem of M. Riesz are taken from the project `character-basis`, where they are
proved.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasisGroups

/-! ## Rules for `MultBound` -/

section Calculus

variable {I J K X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {ν : Measure Y} {χ : I → X → ℂ} {ψ : J → Y → ℂ} {p C D : ℝ≥0∞} {E F : Set I}

theorem MultBound.mono (h : MultBound μ χ p E C) (hC : C ≤ D) : MultBound μ χ p E D :=
  fun S a => (h S a).trans (by gcongr)

/-- The set of all frequencies has norm at most `1`. -/
theorem multBound_univ : MultBound μ χ p Set.univ 1 := fun S a => by
  simp only [Set.indicator_univ, one_mul, le_refl]

/-- Intersection: the composition of the two truncations. -/
theorem MultBound.inter (h1 : MultBound μ χ p E C) (h2 : MultBound μ χ p F D) :
    MultBound μ χ p (E ∩ F) (C * D) := by
  intro S a
  have h := h1 S (F.indicator a)
  rw [Set.indicator_indicator] at h
  rw [mul_assoc]
  exact h.trans (by gcongr; exact h2 S a)

/-- Disjoint union: the triangle inequality. -/
theorem MultBound.union (hp : 1 ≤ p) (hd : Disjoint E F) (h1 : MultBound μ χ p E C)
    (h2 : MultBound μ χ p F D) : MultBound μ χ p (E ∪ F) (C + D) := by
  intro S a
  have he : (fun x => ∑ k ∈ S, (E ∪ F).indicator a k * χ k x) =
      (fun x => ∑ k ∈ S, E.indicator a k * χ k x) +
        fun x => ∑ k ∈ S, F.indicator a k * χ k x := by
    funext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib, ← add_mul,
      Set.indicator_union_of_disjoint hd]
  rw [he, add_mul]
  exact (eLpNorm_add_le hp).trans (add_le_add (h1 S a) (h2 S a))

/-- Complement: `‖I \ E‖_p ≤ 1 + ‖E‖_p`. -/
theorem MultBound.compl (hp : 1 ≤ p) (h : MultBound μ χ p E C) :
    MultBound μ χ p Eᶜ (1 + C) := by
  intro S a
  have he : (fun x => ∑ k ∈ S, Eᶜ.indicator a k * χ k x) =
      (fun x => ∑ k ∈ S, a k * χ k x) - fun x => ∑ k ∈ S, E.indicator a k * χ k x := by
    funext x
    simp only [Pi.sub_apply, ← Finset.sum_sub_distrib, ← sub_mul, Set.indicator_compl]
  rw [he, add_mul, one_mul]
  exact (eLpNorm_sub_le hp).trans (by gcongr; exact h S a)

/-- Repeated frequencies (index set `K` over `I`): the coefficients in each fibre are added. -/
theorem MultBound.comap (h : MultBound μ χ p E C) (π : K → I) :
    MultBound μ (fun k => χ (π k)) p (π ⁻¹' E) C := by
  classical
  intro S a
  have key : ∀ (G : Set I) (x : X), ∑ k ∈ S, (π ⁻¹' G).indicator a k * χ (π k) x =
      ∑ i ∈ S.image π, G.indicator (fun i => ∑ k ∈ S with π k = i, a k) i * χ i x := by
    intro G x
    rw [← Finset.sum_fiberwise_of_maps_to (t := S.image π) (g := π)
      fun k hk => Finset.mem_image_of_mem π hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ G
    · rw [Set.indicator_of_mem hi, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain rfl := (Finset.mem_filter.mp hk).2
      rw [Set.indicator_of_mem (by exact hi)]
    · rw [Set.indicator_of_notMem hi, zero_mul]
      refine Finset.sum_eq_zero fun k hk => ?_
      obtain rfl := (Finset.mem_filter.mp hk).2
      rw [Set.indicator_of_notMem (by exact hi), zero_mul]
  have h1 := h (S.image π) fun i => ∑ k ∈ S with π k = i, a k
  have h2 := fun x => key Set.univ x
  simp only [Set.preimage_univ, Set.indicator_univ] at h2
  simpa only [key E, h2] using h1

private lemma eLpNorm_rpow_eq' (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : X → ℂ} (hf : Measurable f) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hP.ne', ENNReal.rpow_one]

private lemma lintegral_le_of_eLpNorm_le (hp0 : p ≠ 0) (hp : p ≠ ∞) {u v : X → ℂ}
    (hu : Measurable u) (hv : Measurable v) (h : eLpNorm u p μ ≤ C * eLpNorm v p μ) :
    ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ ≤ C ^ p.toReal * ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ := by
  have h' := ENNReal.rpow_le_rpow h (ENNReal.toReal_nonneg (a := p))
  rwa [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, eLpNorm_rpow_eq' hp0 hp hu,
    eLpNorm_rpow_eq' hp0 hp hv] at h'

private lemma eLpNorm_le_of_lintegral_le (hp0 : p ≠ 0) (hp : p ≠ ∞) {u v : X → ℂ}
    (hu : Measurable u) (hv : Measurable v)
    (h : ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ ≤ C ^ p.toReal * ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂μ) :
    eLpNorm u p μ ≤ C * eLpNorm v p μ := by
  rwa [← ENNReal.rpow_le_rpow_iff (ENNReal.toReal_pos hp0 hp),
    ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, eLpNorm_rpow_eq' hp0 hp hu,
    eLpNorm_rpow_eq' hp0 hp hv]

/-- Fubini, first variable. -/
private lemma fubini_fst [SFinite μ] [SFinite ν] (hp0 : p ≠ 0) (hp : p ≠ ∞) {u v : X × Y → ℂ}
    (hu : Measurable u) (hv : Measurable v)
    (h : ∀ y, eLpNorm (fun x => u (x, y)) p μ ≤ C * eLpNorm (fun x => v (x, y)) p μ) :
    eLpNorm u p (μ.prod ν) ≤ C * eLpNorm v p (μ.prod ν) := by
  have hu' : Measurable fun z => ‖u z‖ₑ ^ p.toReal := by fun_prop
  have hv' : Measurable fun z => ‖v z‖ₑ ^ p.toReal := by fun_prop
  refine eLpNorm_le_of_lintegral_le hp0 hp hu hv ?_
  rw [lintegral_prod_symm' _ hu', lintegral_prod_symm' _ hv',
    ← lintegral_const_mul _ hv'.lintegral_prod_left']
  exact lintegral_mono fun y => lintegral_le_of_eLpNorm_le hp0 hp
    (hu.comp (by fun_prop)) (hv.comp (by fun_prop)) (h y)

/-- Fubini, second variable. -/
private lemma fubini_snd [SFinite ν] (hp0 : p ≠ 0) (hp : p ≠ ∞) {u v : X × Y → ℂ}
    (hu : Measurable u) (hv : Measurable v)
    (h : ∀ x, eLpNorm (fun y => u (x, y)) p ν ≤ C * eLpNorm (fun y => v (x, y)) p ν) :
    eLpNorm u p (μ.prod ν) ≤ C * eLpNorm v p (μ.prod ν) := by
  have hu' : Measurable fun z => ‖u z‖ₑ ^ p.toReal := by fun_prop
  have hv' : Measurable fun z => ‖v z‖ₑ ^ p.toReal := by fun_prop
  refine eLpNorm_le_of_lintegral_le hp0 hp hu hv ?_
  rw [lintegral_prod _ hu'.aemeasurable, lintegral_prod _ hv'.aemeasurable,
    ← lintegral_const_mul _ hv'.lintegral_prod_right']
  exact lintegral_mono fun x => lintegral_le_of_eLpNorm_le hp0 hp
    (hu.comp (by fun_prop)) (hv.comp (by fun_prop)) (h x)

private lemma measurable_poly (hχ : ∀ i, Measurable (χ i)) (hψ : ∀ j, Measurable (ψ j))
    (S : Finset (I × J)) (a : I × J → ℂ) :
    Measurable fun z : X × Y => ∑ k ∈ S, a k * (χ k.1 z.1 * ψ k.2 z.2) :=
  Finset.measurable_fun_sum _ fun k _ => measurable_const.mul
    (((hχ k.1).comp measurable_fst).mul ((hψ k.2).comp measurable_snd))

/-- `‖E × J‖_p ≤ ‖E‖_p` on the product. -/
theorem MultBound.prod_fst [SFinite μ] [SFinite ν] (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hχ : ∀ i, Measurable (χ i)) (hψ : ∀ j, Measurable (ψ j)) (h : MultBound μ χ p E C) :
    MultBound (μ.prod ν) (fun (k : I × J) z => χ k.1 z.1 * ψ k.2 z.2) p {k | k.1 ∈ E} C := by
  intro S a
  refine fubini_fst hp0 hp (measurable_poly hχ hψ S _) (measurable_poly hχ hψ S a) fun y => ?_
  have h1 := h.comap (Prod.fst : I × J → I) S fun k => a k * ψ k.2 y
  have e1 : ∀ x, ∑ k ∈ S, {k : I × J | k.1 ∈ E}.indicator a k * (χ k.1 x * ψ k.2 y) =
      ∑ k ∈ S, (Prod.fst ⁻¹' E).indicator (fun k : I × J => a k * ψ k.2 y) k * χ k.1 x := by
    refine fun x => Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 ∈ E
    · rw [Set.indicator_of_mem (by exact hk), Set.indicator_of_mem (by exact hk)]; ring
    · rw [Set.indicator_of_notMem (by exact hk), Set.indicator_of_notMem (by exact hk)]; ring
  have e2 : ∀ x, ∑ k ∈ S, a k * (χ k.1 x * ψ k.2 y) = ∑ k ∈ S, a k * ψ k.2 y * χ k.1 x :=
    fun x => Finset.sum_congr rfl fun k _ => by ring
  simp only [e1, e2]
  exact h1

/-- `‖I × F‖_p ≤ ‖F‖_p` on the product. -/
theorem MultBound.prod_snd [SFinite ν] {F : Set J} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hχ : ∀ i, Measurable (χ i)) (hψ : ∀ j, Measurable (ψ j)) (h : MultBound ν ψ p F C) :
    MultBound (μ.prod ν) (fun (k : I × J) z => χ k.1 z.1 * ψ k.2 z.2) p {k | k.2 ∈ F} C := by
  intro S a
  refine fubini_snd hp0 hp (measurable_poly hχ hψ S _) (measurable_poly hχ hψ S a) fun x => ?_
  have h1 := h.comap (Prod.snd : I × J → J) S fun k => a k * χ k.1 x
  have e1 : ∀ y, ∑ k ∈ S, {k : I × J | k.2 ∈ F}.indicator a k * (χ k.1 x * ψ k.2 y) =
      ∑ k ∈ S, (Prod.snd ⁻¹' F).indicator (fun k : I × J => a k * χ k.1 x) k * ψ k.2 y := by
    refine fun y => Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.2 ∈ F
    · rw [Set.indicator_of_mem (by exact hk), Set.indicator_of_mem (by exact hk)]; ring
    · rw [Set.indicator_of_notMem (by exact hk), Set.indicator_of_notMem (by exact hk)]; ring
  have e2 : ∀ y, ∑ k ∈ S, a k * (χ k.1 x * ψ k.2 y) = ∑ k ∈ S, a k * χ k.1 x * ψ k.2 y :=
    fun y => Finset.sum_congr rfl fun k _ => by ring
  simp only [e1, e2]
  exact h1

end Calculus

/-! ## Character systems -/

section Systems

variable {I J X Y : Type*} [AddCommGroup I] [AddCommGroup J] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {χ : I → X → ℂ} {ψ : J → Y → ℂ}

theorem CharSystem.map_zero (h : CharSystem μ χ) (x : X) : χ 0 x = 1 := by
  have h1 := h.map_add 0 0 x
  have h2 : χ 0 x ≠ 0 := norm_ne_zero_iff.mp (by rw [h.norm_eq_one]; exact one_ne_zero)
  rw [add_zero] at h1
  exact (mul_eq_left₀ h2).mp h1.symm

/-- The product of two character systems. -/
theorem CharSystem.prod [SFinite μ] [SFinite ν] (h1 : CharSystem μ χ) (h2 : CharSystem ν ψ) :
    CharSystem (μ.prod ν) (fun (k : I × J) z => χ k.1 z.1 * ψ k.2 z.2) where
  measurable k := ((h1.measurable k.1).comp measurable_fst).mul
    ((h2.measurable k.2).comp measurable_snd)
  norm_eq_one k z := by rw [norm_mul, h1.norm_eq_one, h2.norm_eq_one, one_mul]
  map_add k l z := by
    rw [Prod.fst_add, Prod.snd_add, h1.map_add, h2.map_add]; ring
  integral_eq_zero k hk := by
    rw [integral_prod_mul]
    by_cases h : k.1 = 0
    · have h' : k.2 ≠ 0 := fun h' => hk (Prod.ext h h')
      rw [h2.integral_eq_zero _ h', mul_zero]
    · rw [h1.integral_eq_zero _ h, zero_mul]

/-- A single frequency: `|a_i| = |∫ f \bar χ_i| ≤ ‖f‖_1 ≤ ‖f‖_p`. -/
theorem CharSystem.multBound_singleton [IsProbabilityMeasure μ] (h : CharSystem μ χ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (i : I) : MultBound μ χ p {i} 1 := by
  classical
  intro S a
  have hint : ∀ k, Integrable (χ k) μ := fun k =>
    Integrable.of_bound (h.measurable k).aestronglyMeasurable 1
      (.of_forall fun x => (h.norm_eq_one k x).le)
  set f : X → ℂ := fun x => ∑ k ∈ S, a k * χ k x with hf
  have hfm : Measurable f :=
    Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (h.measurable k)
  set c : ℂ := if i ∈ S then a i else 0 with hc
  have hsum : (fun x => ∑ k ∈ S, ({i} : Set I).indicator a k * χ k x) = fun x => c * χ i x := by
    funext x
    simp only [Set.indicator_apply, Set.mem_singleton_iff, ite_mul, zero_mul, Finset.sum_ite_eq',
      hc]
  have hcoef : ∫ x, f x * χ (-i) x ∂μ = c := by
    have h1 : ∀ x, f x * χ (-i) x = ∑ k ∈ S, a k * χ (k - i) x := fun x => by
      simp only [hf, Finset.sum_mul, sub_eq_add_neg, h.map_add, mul_assoc]
    simp only [h1]
    rw [integral_finsetSum _ fun k _ => (hint _).const_mul _]
    have h2 : ∀ k ∈ S, ∫ x, a k * χ (k - i) x ∂μ = if k = i then a k else 0 := by
      intro k _
      rw [integral_const_mul]
      split_ifs with hk
      · rw [hk, sub_self]
        simp only [h.map_zero, integral_const, probReal_univ, one_smul, mul_one]
      · rw [h.integral_eq_zero _ (sub_ne_zero.mpr hk), mul_zero]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
  have hle : ‖c‖ₑ ≤ eLpNorm f p μ := by
    rw [← hcoef]
    calc ‖∫ x, f x * χ (-i) x ∂μ‖ₑ ≤ ∫⁻ x, ‖f x * χ (-i) x‖ₑ ∂μ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ x, ‖f x‖ₑ ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [eNorm_mul, ← ofReal_norm (χ (-i) x), h.norm_eq_one, ENNReal.ofReal_one, mul_one]
      _ = eLpNorm f 1 μ := (eLpNorm_one_eq_lintegral_eNorm hfm.aestronglyMeasurable).symm
      _ ≤ eLpNorm f p μ := eLpNorm_le_eLpNorm_of_exponent_le hp
  rw [hsum, one_mul]
  refine le_trans ?_ hle
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  calc eLpNorm (fun x => c * χ i x) p μ = eLpNorm (fun _ : X => c) p μ := by
        refine eLpNorm_congr_norm_ae ?_ ?_ (.of_forall fun x => ?_)
        · exact (measurable_const.mul (h.measurable i)).aestronglyMeasurable
        · exact aestronglyMeasurable_const
        · rw [norm_mul, h.norm_eq_one, mul_one]
    _ ≤ ‖c‖ₑ := by
        rw [eLpNorm_const c hp0 (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
          mul_one]

/-! ### The torus, `ℤ/m` and `Φ` -/

/-- The characters of `𝕋^n`. -/
theorem torusSystem (n : ℕ) :
    CharSystem (CharacterBasis.haarN n) (fun (y : Fin n → ℤ) x => CharacterBasis.charN y x) where
  measurable y := (CharacterBasis.charN y).continuous.measurable
  norm_eq_one y x := by
    simp only [CharacterBasis.charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod,
      AddCircle.fourier_apply, Circle.norm_coe, Finset.prod_const_one]
  map_add y z x := UnitAddTorus.mFourier_add
  integral_eq_zero y hy := by
    have h := CharacterBasis.integral_charN_mul_conj y 0
    have h0 : ∀ x, CharacterBasis.charN (0 : Fin n → ℤ) x = 1 := fun x => by
      rw [CharacterBasis.charN, UnitAddTorus.mFourier_zero, one_apply]
    simpa only [h0, map_one, mul_one, hy, ite_false] using h

/-- The characters of `ℤ/m`. -/
theorem unifSystem (m : ℕ) [NeZero m] : CharSystem (unif m) (charZ m) where
  measurable _ := Measurable.of_discrete
  norm_eq_one φ x := Circle.norm_coe _
  map_add φ φ' x := by
    simp only [charZ, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
  integral_eq_zero φ hφ := by
    have h := AddChar.sum_mulShift φ (ZMod.isPrimitive_stdAddChar m)
    rw [ite_eq_right hφ] at h
    have h' : ∑ x, charZ m φ x = 0 := by
      simpa only [ZMod.stdAddChar_apply, charZ, mul_comm, Nat.cast_zero] using h
    rw [unif, integral_smul_measure, integral_count, h', smul_zero]

/-- The characters of `∏_j ℤ/m_j`. -/
theorem finiteSystem {r : ℕ} (m : Fin r → ℕ) [∀ j, NeZero (m j)] :
    CharSystem (unifPi m) (charF m) where
  measurable φ := Finset.measurable_fun_prod _ fun j _ =>
    ((unifSystem (m j)).measurable (φ j)).comp (measurable_pi_apply j)
  norm_eq_one φ x := by
    simp only [charF, norm_prod, (unifSystem _).norm_eq_one, Finset.prod_const_one]
  map_add φ φ' x := by
    simp only [charF, Pi.add_apply, (unifSystem _).map_add, Finset.prod_mul_distrib]
  integral_eq_zero φ hφ := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hφ
    simp only [charF, unifPi]
    rw [integral_fintype_prod_eq_prod fun j x => charZ (m j) (φ j) x]
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((unifSystem (m j)).integral_eq_zero _ hj)

/-- **The characters of the model `ℤ^n ⊕ Φ` form a character system on `𝕋^n × Φ̂`.** -/
theorem modelSystem : ModelSystem := fun n _ m _ => (torusSystem n).prod (finiteSystem m)

end Systems

/-! ## Sets of frequencies on the torus -/

section Torus

variable {n : ℕ} {p : ℝ≥0∞}

/-- An operator of norm `≤ c` which acts on characters as the symbol `𝟏_E` gives `MultBound`. -/
theorem multBound_of_op [Fact (1 ≤ p)] {E : Set (Fin n → ℤ)} {c : ℝ}
    (Q : Lp ℂ p (CharacterBasis.haarN n) →L[ℂ] Lp ℂ p (CharacterBasis.haarN n)) (hQ : ‖Q‖ ≤ c)
    (hE : ∀ y ∈ E, Q (ContinuousMap.toLp p (CharacterBasis.haarN n) ℂ (CharacterBasis.charN y)) =
      ContinuousMap.toLp p (CharacterBasis.haarN n) ℂ (CharacterBasis.charN y))
    (hE' : ∀ y ∉ E, Q (ContinuousMap.toLp p (CharacterBasis.haarN n) ℂ (CharacterBasis.charN y)) = 0) :
    MultBound (CharacterBasis.haarN n) (fun y x => CharacterBasis.charN y x) p E (ENNReal.ofReal c) := by
  intro S a
  have key : ∀ b : (Fin n → ℤ) → ℂ,
      eLpNorm (fun x => ∑ y ∈ S, b y * CharacterBasis.charN y x) p (CharacterBasis.haarN n) =
        ‖∑ y ∈ S, b y • ContinuousMap.toLp p (CharacterBasis.haarN n) ℂ (CharacterBasis.charN y)‖ₑ := by
    intro b
    have h1 : ∑ y ∈ S, b y • ContinuousMap.toLp p (CharacterBasis.haarN n) ℂ (CharacterBasis.charN y) =
        ContinuousMap.toLp p (CharacterBasis.haarN n) ℂ (∑ y ∈ S, b y • CharacterBasis.charN y) := by
      simp only [map_sum, map_smul]
    rw [h1, Lp.eNorm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) _ _)]
    congr 1
    funext x
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
  have hQs : ∑ y ∈ S, E.indicator a y • ContinuousMap.toLp p (CharacterBasis.haarN n) ℂ (CharacterBasis.charN y) =
      Q (∑ y ∈ S, a y • ContinuousMap.toLp p (CharacterBasis.haarN n) ℂ (CharacterBasis.charN y)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul]
    by_cases hy : y ∈ E
    · rw [hE y hy, Set.indicator_of_mem hy]
    · rw [hE' y hy, Set.indicator_of_notMem hy, zero_smul, smul_zero]
  rw [key, key, hQs, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul ((norm_nonneg Q).trans hQ)]
  exact ENNReal.ofReal_le_ofReal (Q.le_of_opNorm_le hQ _)

/-- The bound for lexicographic half-spaces (Section 2 of the paper) as a `MultBound`:
`‖{y ≥_lex w}‖_p ≤ ρ_p`. The proof uses `CharacterBasis.exists_lexProjLp` and
`CharacterBasis.rieszTheorem`. -/
theorem exists_multBound_lex (h1 : 1 < p) (h2 : p < ∞) : ∃ ρ : ℝ, ∀ (n : ℕ) (w : Fin n → ℤ),
    MultBound (CharacterBasis.haarN n) (fun y x => CharacterBasis.charN y x) p {y | toLex y ≥ toLex w}
      (ENNReal.ofReal ρ) := by
  have : Fact (1 ≤ p) := ⟨h1.le⟩
  obtain ⟨ρ, hρ⟩ := CharacterBasis.rieszTheorem p h1 h2
  refine ⟨ρ, fun n w => ?_⟩
  obtain ⟨Q, hQ, -, hn⟩ := CharacterBasis.exists_lexProjLp h2.ne hρ w
  refine multBound_of_op Q hn (fun y hy => ?_) fun y hy => ?_
  · rw [hQ, ite_eq_left (by exact hy)]
  · rw [hQ, ite_eq_right (by exact hy)]

end Torus

/-! ## Boxes and cuts in the model -/

section Model

variable {n r : ℕ} {m : Fin r → ℕ} [∀ j, NeZero (m j)] {p C : ℝ≥0∞}

/-- `‖E × Φ‖_p ≤ ‖E‖_p` on `𝕋^n × Φ̂`: the second inequality in (6.1). -/
theorem multBound_model_fst (hp0 : p ≠ 0) (hp : p ≠ ∞) {E : Set (Fin n → ℤ)}
    (h : MultBound (CharacterBasis.haarN n) (fun y x => CharacterBasis.charN y x) p E C) :
    MultBound (muM n m) (charM n m) p {k | k.1 ∈ E} C := by
  have h' := h.prod_fst (ν := unifPi m) hp0 hp (torusSystem n).measurable
    (finiteSystem m).measurable
  unfold muM
  exact h'

/-- `‖ℤ^n × F‖_p ≤ ‖F‖_p` on `𝕋^n × Φ̂`. -/
theorem multBound_model_snd (hp0 : p ≠ 0) (hp : p ≠ ∞) {F : Set (∀ j, ZMod (m j))}
    (h : MultBound (unifPi m) (charF m) p F C) :
    MultBound (muM n m) (charM n m) p {k | k.2 ∈ F} C := by
  have h' := h.prod_snd (μ := CharacterBasis.haarN n) hp0 hp (torusSystem n).measurable
    (finiteSystem m).measurable
  unfold muM
  exact h'

end Model

/-- Theorem 1.2 as a `MultBound` on the torus, also for `n = 0` (then `A = ℤ^0`). -/
theorem exists_boxes : ∃ C : ℝ≥0∞ → ℝ≥0∞, (∀ p, C p ≠ ∞) ∧ ∀ n N : ℕ, ∃ A : Finset (Fin n → ℤ),
    (∀ y : Fin n → ℤ, (∀ i, |y i| ≤ (N : ℤ)) → y ∈ A) ∧ ∀ p : ℝ≥0∞, 1 < p → p < ∞ →
      MultBound (CharacterBasis.haarN n) (fun y x => CharacterBasis.charN y x) p {y | y ∈ A} (C p) := by
  obtain ⟨C, hC⟩ := CharacterBasis.theorem_1_2
  refine ⟨fun p => max 1 (ENNReal.ofReal (C p)),
    fun p => (max_lt ENNReal.one_lt_top ENNReal.ofReal_lt_top).ne, fun n N => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Finset.univ, fun y _ => Finset.mem_univ y, fun p _ _ => ?_⟩
    have hu : {y : Fin 0 → ℤ | y ∈ Finset.univ} = Set.univ :=
      Set.eq_univ_of_forall fun y => Finset.mem_univ y
    rw [hu]
    exact multBound_univ.mono (le_max_left _ _)
  · obtain ⟨A, hA, hT⟩ := hC n (max N 1) hn (le_max_right _ _)
    refine ⟨A, fun y hy => hA y fun i => (hy i).trans (by exact_mod_cast le_max_left N 1),
      fun p h1 h2 => ?_⟩
    have : Fact (1 ≤ p) := ⟨h1.le⟩
    refine (multBound_of_op (CharacterBasis.T p A) (hT p h1 h2) (fun y hy => ?_) fun y hy => ?_).mono
      (le_max_right _ _)
    · rw [CharacterBasis.T_char, ite_eq_left (by exact hy)]
    · rw [CharacterBasis.T_char, ite_eq_right (by exact hy)]

/-- **The sets `A × Φ` with `A` from Theorem 1.2**, with the constant `max(1, C_p)`; for `n = 0` we
take `A = ℤ^0`. -/
theorem modelBoxes : ModelBoxes := by
  obtain ⟨C, hC, hb⟩ := exists_boxes
  refine ⟨C, fun p _ _ => hC p, fun n N => ?_⟩
  obtain ⟨A, hA, h⟩ := hb n N
  refine ⟨A, hA, ?_⟩
  intro r m _ p h1 h2
  exact multBound_model_fst (zero_lt_one.trans h1).ne' h2.ne (h p h1 h2)

/-- **The cuts of the order on `ℤ^n ⊕ Φ`**, the first inequality in (6.1), with the constant
`(1 + ρ_p) + Y_p`; Lemma 4.2 is a hypothesis. -/
theorem modelCuts (h : FiniteGroupBound) : ModelCuts := by
  intro p h1 h2
  obtain ⟨ρ, hρ⟩ := exists_multBound_lex h1 h2
  obtain ⟨Y, hY, hb⟩ := h p h1 h2
  refine ⟨1 + ENNReal.ofReal ρ + 1 * Y, ?_, ?_⟩
  · rw [one_mul]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩, hY⟩
  intro n r m _ a b
  have hp0 : p ≠ 0 := (zero_lt_one.trans h1).ne'
  -- `{y < a} × Φ`
  have e1 := multBound_model_fst (m := m) hp0 h2.ne ((hρ n a).compl h1.le)
  -- `{a} × {φ ≼ b}`
  have e2 := (multBound_model_fst (m := m) hp0 h2.ne
    ((torusSystem n).multBound_singleton h1.le a)).inter
      (multBound_model_snd (n := n) hp0 h2.ne (hb r m b))
  have hd : Disjoint {k : (Fin n → ℤ) × (∀ j, ZMod (m j)) | k.1 ∈ {y | toLex y ≥ toLex a}ᶜ}
      ({k | k.1 ∈ ({a} : Set (Fin n → ℤ))} ∩ {k | k.2 ∈ {φ | LastLE φ b}}) := by
    refine Set.disjoint_left.mpr fun k hk hk' => hk ?_
    have h' : k.1 = a := hk'.1
    exact ge_of_eq (congrArg toLex h')
  have hs : {y : (Fin n → ℤ) × (∀ j, ZMod (m j)) |
      toLex y.1 < toLex a ∨ (y.1 = a ∧ LastLE y.2 b)} =
      {k | k.1 ∈ {y | toLex y ≥ toLex a}ᶜ} ∪
        ({k | k.1 ∈ ({a} : Set (Fin n → ℤ))} ∩ {k | k.2 ∈ {φ | LastLE φ b}}) := by
    refine Set.ext fun k => or_congr ?_ Iff.rfl
    exact not_le.symm
  rw [hs]
  exact e1.union h1.le hd e2

end CharacterBasisGroups
