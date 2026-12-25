import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import CharacterBasis.Main

/-!
# All characters, and Mathlib's Schauder bases

* `character_existsUnique`: every continuous character of `𝕋^∞` is `charInf y` for exactly one
  finitely supported integer sequence `y`. The proof uses `theorem_1_1` for `p = 2`. This is not
  circular, because `theorem_1_1` is about the functions `charInf y` and does not use the
  classification.
* `full_basis`: Theorem 1.1 for the set of all continuous characters, with Mathlib's
  `SchauderBasis`.
* `refute_no_order`: for `1 < p < ∞`, `p ≠ 2`, it is false that no enumeration of all characters is
  a basis.
* `norm_TInf_emb_eq`: a finite multiplier has the same norm on `L^p(𝕋^n)` and on `L^p(𝕋^∞)`.
* `sets_of_basis`: the converse implication, Theorem 1.1 ⇒ Theorem 1.2 (Remark 6.1 of the paper),
  proved from its hypothesis alone.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

private lemma lift_char (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (i : Fin n → ℤ) :
    Lp.compMeasurePreservingₗᵢ ℂ (projT n) (measurePreserving_projT n)
        (ContinuousMap.toLp p (haarN n) ℂ (charN i)) =
      ContinuousMap.toLp p haarInf ℂ (charInf (emb n i)) := by
  have hπ := measurePreserving_projT n
  let J : Lp ℂ p (haarN n) →ₗᵢ[ℂ] Lp ℂ p haarInf :=
    Lp.compMeasurePreservingₗᵢ ℂ (projT n) hπ
  refine Lp.ext ?_
  have h1 : J (ContinuousMap.toLp p (haarN n) ℂ (charN i)) =ᵐ[haarInf]
      (ContinuousMap.toLp p (haarN n) ℂ (charN i)) ∘ projT n :=
    Lp.coeFn_compMeasurePreserving _ hπ
  have h2 := hπ.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n) (charN i))
  filter_upwards [h1, h2, ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ)
    haarInf (charInf (emb n i))] with x ha hb hc
  rw [ha, hb, hc, Function.comp_apply, charInf_emb]

/-- A finite multiplier has the same norm on `L^p(𝕋^n)` and on `L^p(𝕋^∞)`. The inequality `≤` is
`norm_TInf_emb_le`; the other one follows from the isometric embedding of `L^p(𝕋^n)`. -/
theorem norm_TInf_emb_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (F : Finset (Fin n → ℤ)) :
    ‖TInf p (F.map (emb n))‖ = ‖T p F‖ := by
  refine le_antisymm (norm_TInf_emb_le p F) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  have hπ := measurePreserving_projT n
  let J : Lp ℂ p (haarN n) →ₗᵢ[ℂ] Lp ℂ p haarInf :=
    Lp.compMeasurePreservingₗᵢ ℂ (projT n) hπ
  have hcoeff (i : Fin n → ℤ) :
      coeff haarInf p (charInf (emb n i)) (J f) = coeff (haarN n) p (charN i) f := by
    rw [coeff_apply, coeff_apply]
    calc
      _ = ∫ x, (fun y => f y * conj (charN i y)) (projT n x) ∂haarInf := by
        refine integral_congr_ae ?_
        have h1 : J f =ᵐ[haarInf] f ∘ projT n := Lp.coeFn_compMeasurePreserving _ hπ
        filter_upwards [h1] with x hx
        rw [hx, Function.comp_apply, charInf_emb]
      _ = _ := by
        have hm : AEStronglyMeasurable (fun y => f y * conj (charN i y))
            (Measure.map (projT n) haarInf) := by
          rw [hπ.map_eq]
          exact (Lp.memLp f).aestronglyMeasurable.mul
            (show Continuous (fun y => conj (charN i y)) by fun_prop).aestronglyMeasurable
        have hmap := integral_map hπ.measurable.aemeasurable hm
        rw [hπ.map_eq] at hmap
        exact hmap.symm
  have hchar (i : Fin n → ℤ) : J (ContinuousMap.toLp p (haarN n) ℂ (charN i)) =
      ContinuousMap.toLp p haarInf ℂ (charInf (emb n i)) := lift_char p n i
  have hcomm : TInf p (F.map (emb n)) (J f) = J (T p F f) := by
    simp only [TInf, T, multiplier_apply, Finset.sum_map, hcoeff, map_sum, map_smul, hchar]
  have h := (TInf p (F.map (emb n))).le_opNorm (J f)
  rwa [hcomm, J.norm_map, J.norm_map] at h

abbrev TorusInf := ℕ → UnitAddCircle

/-- A continuous character is a continuous function with values in the unit circle
that turns addition into multiplication. -/
def IsCharacter (g : C(TorusInf, ℂ)) : Prop :=
  (∀ t, ‖g t‖ = 1) ∧ ∀ t x, g (t + x) = g t * g x

theorem charInf_isCharacter (y : ℕ →₀ ℤ) : IsCharacter (charInf y) := by
  constructor
  · intro t
    simp only [charInf, ContinuousMap.coe_mk, norm_prod, AddCircle.fourier_apply,
      Circle.norm_coe, Finset.prod_const_one]
  · intro t x
    simp only [charInf, ContinuousMap.coe_mk, Pi.add_apply, AddCircle.fourier_apply,
      smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma fourierIntegral (g h : C(TorusInf, ℂ)) :
    coeff haarInf 2 h (ContinuousMap.toLp 2 haarInf ℂ g) =
      ∫ x, g x * conj (h x) ∂haarInf := by
  rw [coeff_apply]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarInf g] with x hx
  rw [hx]

private lemma unit_mul (z : ℂ) (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

/-- Completeness at p=2 gives a nonzero coefficient. Invariance of the measure then forces
pointwise equality of the characters. -/
theorem character_existsUnique (g : C(TorusInf, ℂ)) (hg : IsCharacter g) :
    ∃! y : ℕ →₀ ℤ, charInf y = g := by
  let f := ContinuousMap.toLp 2 haarInf ℂ g
  have hne : f ≠ 0 := by
    have h : coeff haarInf 2 g f = 1 := by
      unfold f
      rw [fourierIntegral]
      simp_rw [fun x => unit_mul (g x) (hg.1 x)]
      simp
    intro he
    rw [he, map_zero] at h
    exact zero_ne_one h
  obtain ⟨e, he⟩ := theorem_1_1
  obtain ⟨a, ha, -⟩ := he 2 (by norm_num) (by norm_num) f
  obtain ⟨l, hl⟩ : ∃ l, a l ≠ 0 := by
    by_contra! h
    simp only [h, zero_smul, Finset.sum_const_zero] at ha
    exact hne (tendsto_nhds_unique ha tendsto_const_nhds)
  let y := e l
  let H := fun x => g x * conj (charInf y x)
  have hc : (∫ x, H x ∂haarInf) ≠ 0 := by
    rw [coeff_of_tendsto 2 e f a ha l] at hl
    unfold f at hl
    rw [fourierIntegral] at hl
    exact hl
  have eq : charInf y = g := by
    ext t
    have hH : Continuous H := by unfold H; fun_prop
    have htrans : ∫ x, H (t + x) ∂haarInf = ∫ x, H x ∂haarInf := by
      exact (integral_map (μ := haarInf) (φ := fun x => t + x) (f := H)
        (measurable_const_add t).aemeasurable hH.aestronglyMeasurable).symm.trans
        (by rw [haarInf_map_add])
    have hfactor (x : TorusInf) : H (t + x) = H t * H x := by
      unfold H
      rw [hg.2, (charInf_isCharacter y).2, map_mul]
      ring
    simp_rw [hfactor] at htrans
    rw [integral_const_mul] at htrans
    have hu : H t = 1 := mul_right_cancel₀ hc (by rw [one_mul]; exact htrans)
    calc
      charInf y t = H t * charInf y t := by rw [hu, one_mul]
      _ = g t := by
        unfold H
        rw [mul_assoc, mul_comm (conj _), unit_mul _ ((charInf_isCharacter y).1 t), mul_one]
  exact ⟨y, eq, fun z hz => charInf_injective (hz.trans eq.symm)⟩

/-- Bijection onto the entire set of continuous unit-circle-valued characters. -/
def allChars : (ℕ →₀ ℤ) ≃ {g : C(TorusInf, ℂ) // IsCharacter g} :=
  Equiv.ofBijective (fun y => ⟨charInf y, charInf_isCharacter y⟩) (by
    constructor
    · intro y z h
      exact charInf_injective (congrArg Subtype.val h)
    · intro g
      obtain ⟨y, hy, -⟩ := character_existsUnique g.val g.property
      exact ⟨y, Subtype.ext hy⟩)

/-- One enumeration of all continuous characters, with a basis in the sense of Mathlib. -/
theorem full_basis :
    ∃ e : ℕ ≃ {g : C(TorusInf, ℂ) // IsCharacter g},
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
        ∃ b : SchauderBasis ℂ (Lp ℂ p haarInf),
          b.basis = fun j => ContinuousMap.toLp p haarInf ℂ (e j).val := by
  obtain ⟨e, he⟩ := theorem_1_1
  refine ⟨e.trans allChars, ?_⟩
  intro p hp hp1 hp2
  exact (isSchauderBasis_iff_mathlib p e).mp (he p hp1 hp2)

/-- Formal negation of the statement that, for a fixed `p` with `1 < p < ∞` and `p ≠ 2`, no
enumeration of all characters is a Schauder basis of `L^p(𝕋^∞)`. This is the version of the
conjecture quoted in the last example of arXiv:2401.00612. -/
theorem refute_no_order (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p < ∞)
    (_hne : p ≠ 2) :
    ¬ (∀ e : ℕ ≃ {g : C(TorusInf, ℂ) // IsCharacter g},
      ¬ ∃ b : SchauderBasis ℂ (Lp ℂ p haarInf),
        b.basis = fun j => ContinuousMap.toLp p haarInf ℂ (e j).val) := by
  obtain ⟨e, he⟩ := full_basis
  exact fun h => h e (he p hp1 hp2)

/-- Restriction of an arbitrary finite multiplier to the first n coordinates. -/
theorem norm_restrict {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (n : ℕ) (G : Finset (ℕ →₀ ℤ)) :
    ‖T p (G.preimage (emb n) (emb n).injective.injOn)‖ ≤ ‖TInf p G‖ := by
  classical
  let A := G.preimage (emb n) (emb n).injective.injOn
  have hπ := measurePreserving_projT n
  let J : Lp ℂ p (haarN n) →ₗᵢ[ℂ] Lp ℂ p haarInf :=
    Lp.compMeasurePreservingₗᵢ ℂ (projT n) hπ
  have hchar (i : Fin n → ℤ) : J (ContinuousMap.toLp p (haarN n) ℂ (charN i)) =
      ContinuousMap.toLp p haarInf ℂ (charInf (emb n i)) := lift_char p n i
  have heig (z : ℕ →₀ ℤ) :
      TInf p G (charInfLp p z) = if z ∈ G then charInfLp p z else 0 := by
    have hc (w : ℕ →₀ ℤ) : coeff haarInf p (charInf w) (charInfLp p z) =
        if z = w then 1 else 0 := by
      rw [coeff_apply, ← integral_charInf_mul_conj]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) haarInf (charInf z)]
        with x hx
      simp only [charInfLp, hx]
    simp [TInf, multiplier_apply, hc, ite_smul, ← show ∀ w, charInfLp p w =
      ContinuousMap.toLp p haarInf ℂ (charInf w) from fun _ => rfl]
  refine (norm_T_le_iff p hp A (norm_nonneg _)).mpr ?_
  intro f hf
  have e : TInf p G (J f) = J (T p A f) := by
    induction hf using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      rw [T_char, hchar]
      change TInf p G (charInfLp p (emb n i)) = _
      rw [heig]
      simp only [A, Finset.mem_preimage, apply_ite J, hchar, map_zero, charInfLp]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul a x _ hx => simp only [map_smul, hx]
  have h := (TInf p G).le_opNorm (J f)
  rwa [e, J.norm_map, J.norm_map] at h

/-- Remark 6.1. The constant comes from the chosen basis via Banach–Steinhaus.
Neither Theorem 1.2 nor its proof is used. -/
theorem sets_of_basis (h : Theorem_1_1) : Theorem_1_2 := by
  classical
  obtain ⟨e, he⟩ := h
  have bounds : ∀ p : ℝ≥0∞, ∃ C : ℝ, ∀ [Fact (1 ≤ p)], 1 < p → p < ∞ →
      ∀ j, ‖partialSum p e j‖ ≤ C := by
    intro p
    by_cases h1 : 1 < p ∧ p < ∞
    · let : Fact (1 ≤ p) := ⟨h1.1.le⟩
      have hb : ∃ C : ℝ, ∀ j, ‖partialSum p e j‖ ≤ C := by
        apply banach_steinhaus
        intro f
        obtain ⟨a, ha, -⟩ := he p h1.1 h1.2 f
        have ht : Tendsto (fun j => partialSum p e j f) atTop (𝓝 f) := by
          simpa only [partialSum_apply, ← coeff_of_tendsto p e f a ha] using ha
        obtain ⟨C, hC⟩ := ht.norm.bddAbove_range
        exact ⟨C, fun j => hC ⟨j, rfl⟩⟩
      obtain ⟨C, hC⟩ := hb
      refine ⟨C, ?_⟩
      intro _ _ _
      exact hC
    · refine ⟨0, ?_⟩
      intro _ a b
      exact (h1 ⟨a,b⟩).elim
  choose C hC using bounds
  refine ⟨C, ?_⟩
  intro n N _ _
  let B : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let j := B.sup (fun y => e.symm (emb n y)) + 1
  let G := (Finset.range j).map e.toEmbedding
  refine ⟨G.preimage (emb n) (emb n).injective.injOn, ?_, ?_⟩
  · intro y hy
    have hyB : y ∈ B := Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp (hy i))
    refine Finset.mem_preimage.mpr (Finset.mem_map.mpr ⟨e.symm (emb n y), ?_, e.apply_symm_apply _⟩)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup
      (f := fun z => e.symm (emb n z)) hyB))
  · intro p _ hp htop
    exact (norm_restrict htop.ne n G).trans (hC p hp htop j)

end CharacterBasis
