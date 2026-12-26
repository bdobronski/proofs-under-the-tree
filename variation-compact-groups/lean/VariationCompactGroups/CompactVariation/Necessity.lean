import VariationCompactGroups.CompactVariation.Statements
import VariationCompactGroups.TorusVariation.RandomWalk
import VariationCompactGroups.GroupBasis.Characters
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Algebra.Order.Chebyshev

/-!
# Theorems A(ii) and B(ii), Part IV of the paper

Paper: `variation-compact-groups.tex`, Part IV.
UNCONDITIONAL: `CompactVariation.theorem_A_ii` and `CompactVariation.theorem_B_ii`. The statements
are exactly those of `CompactVariation.Statements`.

The proof differs from the paper:
* `p ≥ 2` (`r = 2` suffices). Instead of distinguishing the orders of the elements of the dual and
  passing to a limit of distributions, one takes `f_θ = ∑_{j<n} z_j(θ) χ_j` with independent
  coefficients uniform on the circle and integrates the estimate in `θ`. For fixed `x` the factors
  `χ_j(x)` are only a shift of `θ`, so the partial sums are EXACTLY the walk `TorusVariation.walk`.
  The contradiction is given by `TorusVariation.no_linear_bound` (law of large numbers and CLT, as
  in the paper).
* `p < 2` (`r = p'` suffices, since the variation decreases in `r`; a separate case `r < p'` is not
  needed). Instead of the sum of the characters of a set `E` one takes the Fejér kernel
  `|A|⁻¹ |∑_{a ∈ A} a|²` of a set `A` with `|A/A| ≤ 2|A|` (a subgroup or a progression). It is
  nonnegative, has integral `1` and is `≤ |A|`, so `‖f‖_p^p ≤ |A|^{p-1}` without computing a
  distribution. Then the block energy argument as in O3.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate Pointwise

noncomputable section

namespace CompactVariation

universe u

/-! ## Arranging a finite set in the order of the enumeration -/

theorem listing {Γ : Type*} [Nonempty Γ] [DecidableEq Γ] (pos : Γ → ℕ)
    (hpos : Function.Injective pos) (F : Finset Γ) :
    ∃ (g : ℕ → Γ) (t : ℕ → ℕ), Monotone t ∧ Set.InjOn g (Finset.range F.card : Set ℕ) ∧
      (Finset.range F.card).image g = F ∧
      ∀ k ≤ F.card, F.filter (fun γ => pos γ < t k) = (Finset.range k).image g := by
  induction F using Finset.induction_on_max_value pos with
  | empty =>
    refine ⟨fun _ => Classical.arbitrary Γ, fun _ => 0, monotone_const, by simp, by simp, ?_⟩
    intro k hk
    have : k = 0 := by simpa using hk
    simp [this]
  | insert a s ha hmax ih =>
    obtain ⟨g, t, ht, hg, him, hf⟩ := ih
    have hlt : ∀ γ ∈ s, pos γ < pos a := fun γ hγ =>
      lt_of_le_of_ne (hmax γ hγ) fun h => ha (hpos h ▸ hγ)
    have hgs : ∀ i < s.card, g i ∈ s := fun i hi => by
      have := Finset.mem_image_of_mem g (Finset.mem_range.mpr hi)
      rwa [him] at this
    have himg : ∀ k ≤ s.card,
        (Finset.range k).image (fun i => if i < s.card then g i else a) =
          (Finset.range k).image g := fun k hk =>
      Finset.image_congr fun i hi => by
        have hi' : i < k := by simpa using hi
        exact ite_eq_left (by omega)
    have hfull : (Finset.range (s.card + 1)).image (fun i => if i < s.card then g i else a) =
        insert a s := by
      rw [Finset.range_add_one, Finset.image_insert, himg _ le_rfl, him]
      simp
    refine ⟨fun i => if i < s.card then g i else a,
      fun k => if k ≤ s.card then min (t k) (pos a) else pos a + 1, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      simp only
      split_ifs with h1 h2 h2
      · exact min_le_min (ht hij) le_rfl
      · exact (min_le_right _ _).trans (Nat.le_succ _)
      · omega
      · exact le_rfl
    · rw [Finset.card_insert_of_notMem ha]
      intro i hi j hj h
      have hi' : i < s.card + 1 := by simpa using hi
      have hj' : j < s.card + 1 := by simpa using hj
      simp only at h
      split_ifs at h with h1 h2 h2
      · exact hg (by simpa using h1) (by simpa using h2) h
      · exact absurd (h ▸ hgs i h1) ha
      · exact absurd (h ▸ hgs j h2) ha
      · omega
    · rw [Finset.card_insert_of_notMem ha, hfull]
    · intro k hk
      rw [Finset.card_insert_of_notMem ha] at hk
      by_cases hk' : k ≤ s.card
      · rw [himg k hk', ← hf k hk']
        ext γ
        simp only [hk', ite_true, Finset.mem_filter, Finset.mem_insert, lt_min_iff]
        constructor
        · rintro ⟨h1 | h1, h2, h3⟩
          · subst h1
            exact absurd h3 (lt_irrefl _)
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨.inr h1, h2, hlt γ h1⟩
      · have hk2 : k = s.card + 1 := by omega
        subst hk2
        rw [hfull]
        simp only [hk', ite_false]
        refine Finset.filter_true_of_mem fun γ hγ => ?_
        rcases Finset.mem_insert.mp hγ with h | h
        · subst h
          exact Nat.lt_succ_self _
        · exact (hlt γ h).trans (Nat.lt_succ_self _)

/-! ## Trigonometric polynomials on `G` -/

section Group

variable {G : Type u} [CommGroup G] [TopologicalSpace G]

theorem continuous_chi (γ : PontryaginDual G) : Continuous fun x => (γ x : ℂ) :=
  (GroupBasis.charG γ).continuous

/-- `∑_{γ ∈ F} c_γ γ`. -/
def poly (F : Finset (PontryaginDual G)) (c : PontryaginDual G → ℂ) (x : G) : ℂ :=
  ∑ γ ∈ F, c γ * (γ x : ℂ)

/-- The sum over those `γ ∈ F` which stand before position `N`. -/
def psum (pos : PontryaginDual G → ℕ) (F : Finset (PontryaginDual G)) (c : PontryaginDual G → ℂ)
    (N : ℕ) (x : G) : ℂ :=
  ∑ γ ∈ F.filter (fun γ => pos γ < N), c γ * (γ x : ℂ)

theorem continuous_poly (F : Finset (PontryaginDual G)) (c : PontryaginDual G → ℂ) :
    Continuous (poly F c) :=
  continuous_finsetSum _ fun γ _ => continuous_const.mul (continuous_chi γ)

theorem continuous_psum (pos : PontryaginDual G → ℕ) (F : Finset (PontryaginDual G))
    (c : PontryaginDual G → ℂ) (N : ℕ) : Continuous (psum pos F c N) :=
  continuous_poly _ c

variable [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

open Classical in
theorem integral_chi_mul_conj (γ χ : PontryaginDual G) :
    ∫ x, (γ x : ℂ) * conj (χ x : ℂ) ∂μ = if γ = χ then 1 else 0 := by
  have e : ∀ x, (γ x : ℂ) * conj (χ x : ℂ) = (((γ * χ⁻¹ : PontryaginDual G) x : Circle) : ℂ) := by
    intro x
    change _ = (((γ x) * (χ x)⁻¹ : Circle) : ℂ)
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
  simp only [e]
  split_ifs with h
  · subst h
    simp
  · exact GroupBasis.integral_char_eq_zero μ _ fun h' => h (mul_inv_eq_one.mp h')

omit [IsTopologicalGroup G] [TopologicalSpace.MetrizableSpace G] [μ.IsHaarMeasure] in
theorem memLp_poly (F : Finset (PontryaginDual G)) (c : PontryaginDual G → ℂ) (p : ℝ≥0∞) :
    MemLp (poly F c) p μ :=
  MemLp.of_bound (continuous_poly F c).aestronglyMeasurable
    ‖(⟨_, continuous_poly F c⟩ : C(G, ℂ))‖
    (.of_forall fun x => ContinuousMap.norm_coe_le_norm ⟨_, continuous_poly F c⟩ x)

open Classical in
theorem coeff_poly (F : Finset (PontryaginDual G)) (c : PontryaginDual G → ℂ)
    (χ : PontryaginDual G) : coeff μ (poly F c) χ = if χ ∈ F then c χ else 0 := by
  have e : ∀ x, poly F c x * conj (χ x : ℂ) = ∑ γ ∈ F, c γ * ((γ x : ℂ) * conj (χ x : ℂ)) := by
    intro x
    rw [poly, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ => mul_assoc _ _ _
  rw [coeff]
  simp only [e]
  have hi : ∀ γ ∈ F, Integrable (fun x => c γ * ((γ x : ℂ) * conj (χ x : ℂ))) μ := fun γ _ =>
    (continuous_const.mul ((continuous_chi γ).mul
      (Complex.continuous_conj.comp (continuous_chi χ)))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul, integral_chi_mul_conj]
  simp

theorem S_poly (e : ℕ ≃ PontryaginDual G) (F : Finset (PontryaginDual G))
    (c : PontryaginDual G → ℂ) (N : ℕ) (x : G) :
    S μ e N (poly F c) x = psum e.symm F c N x := by
  classical
  have h : S μ e N (poly F c) x =
      ∑ j ∈ (Finset.range N).filter (fun j => e j ∈ F), c (e j) * (e j x : ℂ) := by
    rw [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_poly]
    split_ifs <;> simp
  rw [h, psum]
  refine Finset.sum_nbij' e e.symm ?_ ?_ ?_ ?_ ?_ <;> simp +contextual

theorem Sfin_poly {n : ℕ} (e : Fin n ≃ PontryaginDual G) (F : Finset (PontryaginDual G))
    (c : PontryaginDual G → ℂ) (N : ℕ) (x : G) :
    Sfin μ e N (poly F c) x = psum (fun γ => (e.symm γ : ℕ)) F c N x := by
  classical
  have h : Sfin μ e N (poly F c) x =
      ∑ j ∈ (Finset.univ.filter (fun j : Fin n => (j : ℕ) < N)).filter (fun j => e j ∈ F),
        c (e j) * (e j x : ℂ) := by
    rw [Sfin, Finset.sum_filter (fun j => e j ∈ F)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_poly]
    split_ifs <;> simp
  rw [h, psum]
  refine Finset.sum_nbij' e e.symm ?_ ?_ ?_ ?_ ?_ <;> simp +contextual

/-- The estimate `(∗)` for polynomials with positions `pos`; common to infinite and finite
groups. -/
def PolyBound (pos : PontryaginDual G → ℕ) (p : ℝ≥0∞) (r C : ℝ) : Prop :=
  ∀ (F : Finset (PontryaginDual G)) (c : PontryaginDual G → ℂ),
    eLpNorm (fun x => TorusVariation.rVar r fun N : ℕ => psum pos F c N x) p μ ≤
      ENNReal.ofReal C * eLpNorm (poly F c) p μ

variable {μ}

theorem Bound.poly {e : ℕ ≃ PontryaginDual G} {p : ℝ≥0∞} {r C : ℝ} (h : Bound μ e p r C) :
    PolyBound μ e.symm p r C := by
  intro F c
  have := h _ (memLp_poly μ F c p)
  simpa only [S_poly] using this

theorem BoundFin.poly {n : ℕ} {e : Fin n ≃ PontryaginDual G} {p : ℝ≥0∞} {r C : ℝ} (hp1 : 1 < p)
    (hp : p < ∞) (hr : 0 < r) (h : BoundFin μ e p r C) :
    PolyBound μ (fun γ => (e.symm γ : ℕ)) p r C := by
  intro F c
  have h1 := h _ (memLp_poly μ F c p)
  simp only [Sfin_poly] at h1
  refine le_trans ?_ h1
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have m1 : Measurable fun x => TorusVariation.rVar r fun N : ℕ =>
      psum (fun γ => (e.symm γ : ℕ)) F c N x :=
    TorusVariation.measurable_rVar r fun N => (continuous_psum _ F c N).measurable
  have m2 : Measurable fun x => TorusVariation.rVar r fun N : Fin (n + 1) =>
      psum (fun γ => (e.symm γ : ℕ)) F c N x :=
    TorusVariation.measurable_rVar r fun N => (continuous_psum _ F c N).measurable
  rw [TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne m1.aestronglyMeasurable,
    TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne m2.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  refine TorusMaximal.nrm_mono ENNReal.toReal_nonneg (.of_forall fun x => ?_)
  let φ : ℕ → Fin (n + 1) := fun N => ⟨min N n, by omega⟩
  have hφ : Monotone φ := fun a b hab => by
    simp only [φ, Fin.mk_le_mk]
    omega
  refine le_trans (le_of_eq ?_) (TorusVariation.rVar_comp_le hr hφ fun N : Fin (n + 1) =>
    psum (fun γ => (e.symm γ : ℕ)) F c N x)
  congr 1
  funext N
  simp only [psum, φ]
  refine Finset.sum_congr (Finset.filter_congr fun γ _ => ?_) fun _ _ => rfl
  have := (e.symm γ).isLt
  omega

/-- List form: the characters from `F` in the order of their positions, arbitrary coefficients,
arbitrary exponent `s ≥ r`. -/
theorem PolyBound.list {pos : PontryaginDual G → ℕ} (hpos : Function.Injective pos) {p : ℝ≥0∞}
    {r s C : ℝ} (hp1 : 1 < p) (hp : p < ∞) (hr : 0 < r) (hrs : r ≤ s) (h : PolyBound μ pos p r C)
    (F : Finset (PontryaginDual G)) :
    ∃ g : ℕ → PontryaginDual G, Set.InjOn g (Finset.range F.card : Set ℕ) ∧
      (∀ φ : PontryaginDual G → ℂ, ∑ γ ∈ F, φ γ = ∑ j ∈ Finset.range F.card, φ (g j)) ∧
      ∀ c : ℕ → ℂ, ∫⁻ x, (TorusVariation.rVar s fun i : Fin (F.card + 1) =>
          ∑ j ∈ Finset.range i, c j * (g j x : ℂ)) ^ p.toReal ∂μ ≤
        ENNReal.ofReal C ^ p.toReal *
          ∫⁻ x, ‖∑ j ∈ Finset.range F.card, c j * (g j x : ℂ)‖ₑ ^ p.toReal ∂μ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp.ne
  obtain ⟨g, t, ht, hg, him, hf⟩ := listing pos hpos F
  have hsum : ∀ k ≤ F.card, ∀ φ : PontryaginDual G → ℂ,
      ∑ γ ∈ (Finset.range k).image g, φ γ = ∑ j ∈ Finset.range k, φ (g j) := fun k hk φ =>
    Finset.sum_image (hg.mono (by simpa using hk))
  refine ⟨g, hg, fun φ => ?_, fun c => ?_⟩
  · conv_lhs => rw [← him]
    exact hsum _ le_rfl φ
  let c' : PontryaginDual G → ℂ := fun γ =>
    c (Function.invFunOn g (Finset.range F.card : Set ℕ) γ)
  have hc' : ∀ j < F.card, c' (g j) = c j := fun j hj =>
    congrArg c (hg.leftInvOn_invFunOn (by simpa using hj))
  have e1 : ∀ x, poly F c' x = ∑ j ∈ Finset.range F.card, c j * (g j x : ℂ) := fun x => by
    rw [poly]
    conv_lhs => rw [← him]
    rw [hsum _ le_rfl fun γ => c' γ * (γ x : ℂ)]
    exact Finset.sum_congr rfl fun j hj => by rw [hc' j (Finset.mem_range.mp hj)]
  have e2 : ∀ k ≤ F.card, ∀ x, psum pos F c' (t k) x =
      ∑ j ∈ Finset.range k, c j * (g j x : ℂ) := fun k hk x => by
    rw [psum, hf k hk, hsum k hk fun γ => c' γ * (γ x : ℂ)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hc' j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)]
  have h1 := h F c'
  have m1 : Measurable fun x => TorusVariation.rVar r fun N : ℕ => psum pos F c' N x :=
    TorusVariation.measurable_rVar r fun N => (continuous_psum _ F c' N).measurable
  rw [TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne m1.aestronglyMeasurable,
    TorusMaximal.eLpNorm_eq_nrm hp0 hp.ne (memLp_poly μ F c' p).aestronglyMeasurable] at h1
  have h2 := ENNReal.rpow_le_rpow h1 hP0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hP0.le, TorusMaximal.nrm_rpow hP0, TorusMaximal.nrm_rpow hP0] at h2
  simp only [eNorm_eq_self, e1] at h2
  refine le_trans (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hP0.le) h2
  refine (TorusVariation.rVar_antitone hr hrs _).trans ?_
  refine le_trans (le_of_eq ?_) (TorusVariation.rVar_comp_le hr (φ := fun i : Fin (F.card + 1) => t i)
    (fun a b hab => ht hab) fun N : ℕ => psum pos F c' N x)
  congr 1
  funext i
  exact (e2 i (Nat.lt_succ_iff.mp i.isLt) x).symm

end Group

/-! ## `p ≥ 2`, `r = 2`: random coefficients -/

/-- For `p ≥ 2` there is `n` such that no system of `n` functions of modulus `1` satisfies the
2-variation estimate with constant `C` for all coefficients. -/
theorem random_coeff {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp : p < ∞) (C : ℝ) : ∃ n : ℕ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : ℕ → Ω → Circle), (∀ j, Measurable fun x => (v j x : ℂ)) →
      ¬ ∀ c : ℕ → ℂ, ∫⁻ x, (TorusVariation.rVar 2 fun i : Fin (n + 1) =>
          ∑ j ∈ Finset.range i, c j * (v j x : ℂ)) ^ p.toReal ∂μ ≤
        ENNReal.ofReal C ^ p.toReal *
          ∫⁻ x, ‖∑ j ∈ Finset.range n, c j * (v j x : ℂ)‖ₑ ^ p.toReal ∂μ := by
  have hp1 : 1 < p := ENNReal.one_lt_two.trans_le hp2
  have hP2 : 2 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp.ne hp2
    simpa using this
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨A, hA0, hA⟩ := TorusVariation.moment_walk hp1 hp
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = max C 0 * A ^ (1 / p.toReal) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  have hn : ∃ n : ℕ, c₀ ^ 2 * n < ∫ x, TorusVariation.qr n x ∂TorusBasis.haarInf := by
    by_contra! h
    exact TorusVariation.no_linear_bound h
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, fun Ω _ μ _ v hv H => absurd hn (not_lt.mpr ?_)⟩
  -- shift by the arguments
  have hs : ∀ x, ∃ s : ℕ → UnitAddCircle, ∀ j θ,
      TorusVariation.zz j θ * (v j x : ℂ) = TorusVariation.zz j (s + θ) := by
    intro x
    choose s hs using fun j =>
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective (v j x)
    refine ⟨s, fun j θ => ?_⟩
    have h1 := hs j
    rw [AddCircle.homeomorphCircle_apply] at h1
    simp only [TorusVariation.zz, Pi.add_apply, AddCircle.fourier_apply, one_smul, AddCircle.toCircle_add,
      Circle.coe_mul, ← h1]
    exact mul_comm _ _
  have hw : ∀ x, ∃ s : ℕ → UnitAddCircle, ∀ θ (i : ℕ),
      ∑ j ∈ Finset.range i, TorusVariation.zz j θ * (v j x : ℂ) = TorusVariation.walk (s + θ) i := by
    intro x
    obtain ⟨s, hs⟩ := hs x
    exact ⟨s, fun θ i => Finset.sum_congr rfl fun j _ => hs j θ⟩
  have hmp : ∀ s : ℕ → UnitAddCircle,
      MeasurePreserving (fun θ : ℕ → UnitAddCircle => s + θ) TorusBasis.haarInf TorusBasis.haarInf := fun s =>
    ⟨measurable_const_add s, TorusBasis.haarInf_map_add s⟩
  have hmV : Measurable fun x => TorusVariation.rVar 2 fun i : Fin (n + 1) => TorusVariation.walk x i :=
    TorusVariation.measurable_rVar 2 fun i => (TorusVariation.continuous_walk i).measurable
  -- joint measurability
  have hjs : ∀ i : ℕ, Measurable fun q : (ℕ → UnitAddCircle) × Ω =>
      ∑ j ∈ Finset.range i, TorusVariation.zz j q.1 * (v j q.2 : ℂ) := fun i =>
    Finset.measurable_fun_sum _ fun j _ =>
      ((TorusVariation.continuous_zz j).measurable.comp measurable_fst).mul ((hv j).comp measurable_snd)
  have hj1 : Measurable fun q : (ℕ → UnitAddCircle) × Ω => (TorusVariation.rVar 2 fun i : Fin (n + 1) =>
      ∑ j ∈ Finset.range i, TorusVariation.zz j q.1 * (v j q.2 : ℂ)) ^ p.toReal :=
    (TorusVariation.measurable_rVar 2 fun i : Fin (n + 1) => hjs i).pow_const _
  have hj2 : Measurable fun q : (ℕ → UnitAddCircle) × Ω =>
      ‖∑ j ∈ Finset.range n, TorusVariation.zz j q.1 * (v j q.2 : ℂ)‖ₑ ^ p.toReal :=
    (hjs n).eNorm.pow_const _
  have h1 : ∫⁻ θ, (TorusVariation.rVar 2 fun i : Fin (n + 1) => TorusVariation.walk θ i) ^ p.toReal ∂TorusBasis.haarInf ≤
      ENNReal.ofReal C ^ p.toReal * ∫⁻ θ, ‖TorusVariation.walk θ n‖ₑ ^ p.toReal ∂TorusBasis.haarInf := by
    have h2 := lintegral_mono (μ := TorusBasis.haarInf) fun θ => H fun j => TorusVariation.zz j θ
    rw [lintegral_const_mul' _ _ (by finiteness),
      lintegral_lintegral_swap (μ := TorusBasis.haarInf) (ν := μ)
        (f := fun θ x => (TorusVariation.rVar 2 fun i : Fin (n + 1) =>
          ∑ j ∈ Finset.range i, TorusVariation.zz j θ * (v j x : ℂ)) ^ p.toReal) hj1.aemeasurable,
      lintegral_lintegral_swap (μ := TorusBasis.haarInf) (ν := μ)
        (f := fun θ x => ‖∑ j ∈ Finset.range n, TorusVariation.zz j θ * (v j x : ℂ)‖ₑ ^ p.toReal)
        hj2.aemeasurable] at h2
    have h3 : ∀ x, ∫⁻ θ, (TorusVariation.rVar 2 fun i : Fin (n + 1) =>
        ∑ j ∈ Finset.range i, TorusVariation.zz j θ * (v j x : ℂ)) ^ p.toReal ∂TorusBasis.haarInf =
        ∫⁻ θ, (TorusVariation.rVar 2 fun i : Fin (n + 1) => TorusVariation.walk θ i) ^ p.toReal ∂TorusBasis.haarInf := by
      intro x
      obtain ⟨s, hs⟩ := hw x
      simp only [hs]
      exact (hmp s).lintegral_comp (f := fun θ =>
        (TorusVariation.rVar 2 fun i : Fin (n + 1) => TorusVariation.walk θ i) ^ p.toReal) (hmV.pow_const _)
    have h4 : ∀ x, ∫⁻ θ, ‖∑ j ∈ Finset.range n, TorusVariation.zz j θ * (v j x : ℂ)‖ₑ ^ p.toReal
        ∂TorusBasis.haarInf = ∫⁻ θ, ‖TorusVariation.walk θ n‖ₑ ^ p.toReal ∂TorusBasis.haarInf := by
      intro x
      obtain ⟨s, hs⟩ := hw x
      simp only [hs]
      exact (hmp s).lintegral_comp (f := fun θ => ‖TorusVariation.walk θ n‖ₑ ^ p.toReal)
        ((TorusVariation.continuous_walk n).measurable.eNorm.pow_const _)
    simp only [h3, h4, lintegral_const, measure_univ, mul_one] at h2
    exact h2
  have h3 : TorusMaximal.nrm p.toReal TorusBasis.haarInf (fun x => TorusVariation.rVar 2 fun i : Fin (n + 1) => TorusVariation.walk x i) ≤
      ENNReal.ofReal (c₀ * √(n : ℝ)) := by
    have h2 := ENNReal.rpow_le_rpow (h1.trans (mul_le_mul' le_rfl (hA n)))
      (show (0 : ℝ) ≤ 1 / p.toReal by positivity)
    rw [TorusMaximal.nrm]
    refine h2.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hP0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow hA0 (by positivity), ← Real.rpow_mul (by positivity)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C 0)) le_rfl).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (le_max_right _ _), hc₀, Real.sqrt_eq_rpow, mul_assoc]
    congr 4
    field_simp
  have h4 : ∫⁻ x, TorusVariation.QQ n x ∂TorusBasis.haarInf ≤ ENNReal.ofReal (c₀ ^ 2 * n) := by
    have h5 := eLpNorm'_le_eLpNorm'_of_exponent_le
      (f := fun x => TorusVariation.rVar 2 fun i : Fin (n + 1) => TorusVariation.walk x i) (by norm_num : (0 : ℝ) < 2) hP2
      TorusBasis.haarInf hmV.aestronglyMeasurable
    simp only [eLpNorm'_eq_lintegral_eNorm, eNorm_eq_self] at h5
    have h6 := ENNReal.rpow_le_rpow (h5.trans h3) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)] at h6
    exact h6
  have h7 : ∫ x, TorusVariation.qr n x ∂TorusBasis.haarInf = (∫⁻ x, TorusVariation.QQ n x ∂TorusBasis.haarInf).toReal :=
    integral_toReal (TorusVariation.measurable_QQ n).aemeasurable
      (.of_forall fun x => (TorusVariation.QQ_ne_top n x).lt_top)
  rw [h7]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h4

/-! ## `p < 2`, `r = p'`: energy of blocks -/

/-- The Pythagorean identity for an orthogonal system of bounded functions. -/
theorem integral_sq_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Finset ι) (v : ι → Ω → ℂ) (hm : ∀ i, Measurable (v i)) (hb : ∀ i x, ‖v i x‖ ≤ 1)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ x, v i x * conj (v j x) ∂μ = 0) :
    ∫ x, ‖∑ i ∈ s, v i x‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ x, ‖v i x‖ ^ 2 ∂μ := by
  have hi : ∀ i j, Integrable (fun x => v i x * conj (v j x)) μ := fun i j =>
    Integrable.of_bound ((hm i).mul (Complex.continuous_conj.measurable.comp
      (hm j))).aestronglyMeasurable 1 (.of_forall fun x => by
        rw [norm_mul, RCLike.norm_conj]
        exact (mul_le_mul (hb i x) (hb j x) (norm_nonneg _) zero_le_one).trans (mul_one 1).le)
  have e : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
    rw [Complex.mul_conj']
    push_cast
    rfl
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp only [← integral_complex_ofReal, e, map_sum, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i his => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_eq_single_of_mem i his fun j hj hij => ho i his j hj hij.symm

/-- Energy of the blocks of length `L`: `D⁻¹ ∑_B |W(end of B) - W(start of B)|²`. -/
def energy (D K L : ℕ) (W : ℕ → ℂ) : ℝ :=
  (D : ℝ)⁻¹ * ∑ b ∈ Finset.range (K / L + 1), ‖W (min ((b + 1) * L) K) - W (min (b * L) K)‖ ^ 2

theorem min_last {K L : ℕ} (hL : 0 < L) : min ((K / L + 1) * L) K = K := by
  have := Nat.lt_div_mul_add (a := K) hL
  rw [Nat.add_mul, one_mul]
  omega

theorem energy_le_len {D K L : ℕ} (hD : 0 < D) (hL : 0 < L) (hK : K ≤ 2 * D) (w : ℕ → ℂ)
    (hw : ∀ j, ‖w j‖ ≤ 1) :
    energy D K L (fun k => ∑ j ∈ Finset.range k, w j) ≤ 2 * L := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : ∀ b : ℕ, ‖∑ j ∈ Finset.range (min ((b + 1) * L) K), w j -
      ∑ j ∈ Finset.range (min (b * L) K), w j‖ ^ 2 ≤
      L * (((min ((b + 1) * L) K : ℕ) : ℝ) - ((min (b * L) K : ℕ) : ℝ)) := by
    intro b
    have hle : min (b * L) K ≤ min ((b + 1) * L) K := by
      rw [Nat.add_mul, one_mul]
      omega
    have hd : min ((b + 1) * L) K - min (b * L) K ≤ L := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [← Finset.sum_Ico_eq_sub _ hle]
    have h2 : ‖∑ j ∈ Finset.Ico (min (b * L) K) (min ((b + 1) * L) K), w j‖ ≤
        ((min ((b + 1) * L) K - min (b * L) K : ℕ) : ℝ) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hw j).trans (le_of_eq ?_))
      simp
    rw [← Nat.cast_sub hle, sq]
    exact mul_le_mul (h2.trans (by exact_mod_cast hd)) h2 (norm_nonneg _) (Nat.cast_nonneg _)
  rw [energy, inv_mul_le_iff₀ hD']
  refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun b => ((min (b * L) K : ℕ) : ℝ)), min_last hL]
  have : (K : ℝ) ≤ 2 * D := by exact_mod_cast hK
  have hL' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  simp only [zero_mul, Nat.zero_min, Nat.cast_zero, sub_zero]
  nlinarith

theorem energy_le_var {D K L : ℕ} (hD : 0 < D) (hL : 0 < L) (hLK : L ≤ K) (hK : K ≤ 2 * D)
    {r : ℝ} (hr : 2 < r) (W : ℕ → ℂ) (hV : TorusVariation.rVar r (fun i : Fin (K + 1) => W i) ≠ ∞) :
    energy D K L W ≤ (D : ℝ)⁻¹ * ((4 * D / L : ℝ) ^ (1 - 2 / r) *
      (TorusVariation.rVar r fun i : Fin (K + 1) => W i).toReal ^ 2) := by
  obtain ⟨V, hVdef⟩ : ∃ V, V = (TorusVariation.rVar r fun i : Fin (K + 1) => W i).toReal := ⟨_, rfl⟩
  rw [← hVdef]
  have hV0 : 0 ≤ V := hVdef ▸ ENNReal.toReal_nonneg
  have hr0 : 0 < r := by linarith
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let a : ℕ → ℝ := fun b => ‖W (min ((b + 1) * L) K) - W (min (b * L) K)‖
  have ha0 : ∀ b, 0 ≤ a b := fun b => norm_nonneg _
  let m : ℕ := K / L + 1
  -- `∑ a^r ≤ V^r`
  have h1 : ∑ b ∈ Finset.range m, a b ^ r ≤ V ^ r := by
    let φ : ℕ → Fin (K + 1) := fun b => ⟨min (b * L) K, by omega⟩
    have hφ : Monotone φ := fun x y hxy => by
      simp only [φ, Fin.mk_le_mk]
      exact min_le_min (Nat.mul_le_mul_right L hxy) le_rfl
    have h2 := TorusVariation.sum_le_rVar hr0 (fun i : Fin (K + 1) => W i) hφ m
    have h3 := ENNReal.toReal_mono hV h2
    rw [← hVdef, ← ENNReal.toReal_rpow, ENNReal.toReal_sum fun b _ => by finiteness] at h3
    simp only [← ENNReal.toReal_rpow, toReal_eNorm] at h3
    have h4 := Real.rpow_le_rpow (by positivity) h3 hr0.le
    rw [← Real.rpow_mul (Finset.sum_nonneg fun b _ => by positivity),
      one_div_mul_cancel hr0.ne', Real.rpow_one] at h4
    exact h4
  -- Hölder
  have h2 : ∑ b ∈ Finset.range m, a b ^ 2 ≤ (m : ℝ) ^ (1 - 2 / r) * V ^ 2 := by
    have h3 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.range m)
      (f := fun b => a b ^ 2) (p := r / 2) (by linarith) fun b _ => by positivity
    have e : ∀ b, (a b ^ 2) ^ (r / 2) = a b ^ r := fun b => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (ha0 b)]
      congr 1
      push_cast
      ring
    simp only [e, Finset.card_range] at h3
    have h4 := h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h5 := Real.rpow_le_rpow (by positivity) h4 (show (0 : ℝ) ≤ 2 / r by positivity)
    rw [← Real.rpow_mul (Finset.sum_nonneg fun b _ => by positivity),
      show r / 2 * (2 / r) = 1 by field_simp, Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_mul hV0, show r * (2 / r) = (2 : ℕ) by field_simp; norm_num,
      Real.rpow_natCast, show (r / 2 - 1) * (2 / r) = 1 - 2 / r by field_simp] at h5
    exact h5
  have hm : (m : ℝ) ≤ 4 * D / L := by
    rw [le_div_iff₀ hL']
    have h3 : m * L ≤ 4 * D := by
      have := Nat.div_mul_le_self K L
      simp only [m, Nat.add_mul, one_mul]
      omega
    exact_mod_cast h3
  have hexp : 0 ≤ 1 - 2 / r := by
    rw [sub_nonneg, div_le_one hr0]
    exact hr.le
  rw [energy]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hm hexp) (by positivity)

/-- Summation over dyadic lengths: `∑_j min(2^j, X^{1+a} 2^{-ja}) ≤ C_a X`. -/
theorem dyadic_sum {a : ℝ} (ha : 0 < a) : ∃ B : ℝ, 0 < B ∧ ∀ (X : ℝ), 0 ≤ X → ∀ J : ℕ,
    ∑ j ∈ Finset.range J, min ((2 : ℝ) ^ j) (X ^ (1 + a) * ((2 : ℝ) ^ j) ^ (-a)) ≤ B * X := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 ^ (-a) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ by positivity
  have hρ1 : ρ < 1 := hρ ▸ Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg : 0 < (1 - ρ)⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨2 + (1 - ρ)⁻¹, by positivity, fun X hX J => ?_⟩
  rcases hX.eq_or_lt with h0 | h0
  · subst h0
    rw [mul_zero]
    refine Finset.sum_nonpos fun j _ => (min_le_right _ _).trans ?_
    rw [Real.zero_rpow (by linarith), zero_mul]
  -- the least `k` with `2^k ≥ X`
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  obtain ⟨k, hk, hmin⟩ : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ ∀ i < k, (2 : ℝ) ^ i < X := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_le.mp (Nat.find_min hex hi)⟩
  have hnn : ∀ j : ℕ, 0 ≤ min ((2 : ℝ) ^ j) (X ^ (1 + a) * ((2 : ℝ) ^ j) ^ (-a)) := fun j =>
    le_min (by positivity) (by positivity)
  have h1 : ∑ j ∈ Finset.range k, min ((2 : ℝ) ^ j) (X ^ (1 + a) * ((2 : ℝ) ^ j) ^ (-a)) ≤
      2 * X := by
    refine (Finset.sum_le_sum fun j _ => min_le_left _ _).trans ?_
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simpa using hX
    · have h2 := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) k
      have h3 := hmin (k - 1) (by omega)
      have h4 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [h2, h4]
      linarith
  have h2 : ∑ i ∈ Finset.range J,
      min ((2 : ℝ) ^ (k + i)) (X ^ (1 + a) * ((2 : ℝ) ^ (k + i)) ^ (-a)) ≤ (1 - ρ)⁻¹ * X := by
    have h3 : ∀ i : ℕ, min ((2 : ℝ) ^ (k + i)) (X ^ (1 + a) * ((2 : ℝ) ^ (k + i)) ^ (-a)) ≤
        X * ρ ^ i := by
      intro i
      refine (min_le_right _ _).trans ?_
      have e1 : ((2 : ℝ) ^ (k + i)) ^ (-a) = ((2 : ℝ) ^ k) ^ (-a) * ρ ^ i := by
        rw [pow_add, Real.mul_rpow (by positivity) (by positivity), hρ, ← Real.rpow_natCast,
          ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (i : ℝ)]
      have e2 : ((2 : ℝ) ^ k) ^ (-a) ≤ X ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos h0 hk (by linarith)
      rw [e1, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc X ^ (1 + a) * ((2 : ℝ) ^ k) ^ (-a) ≤ X ^ (1 + a) * X ^ (-a) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = X := by
          rw [← Real.rpow_add h0, show 1 + a + -a = 1 by ring, Real.rpow_one]
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    rw [← Finset.mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hX
    rw [geom_sum_eq hρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have := pow_pos hρ0 J
    linarith
  calc _ ≤ ∑ j ∈ Finset.range (k + J),
        min ((2 : ℝ) ^ j) (X ^ (1 + a) * ((2 : ℝ) ^ j) ^ (-a)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) fun j _ _ => hnn j
    _ ≤ _ := by
        rw [Finset.sum_range_add]
        linarith

theorem rVar_ne_top {r : ℝ} (hr : 1 ≤ r) {K : ℕ} (w : ℕ → ℂ) (hw : ∀ j, ‖w j‖ ≤ 1) :
    TorusVariation.rVar r (fun i : Fin (K + 1) => ∑ j ∈ Finset.range i, w j) ≠ ∞ := by
  obtain ⟨c, hc, h⟩ := (TorusVariation.varNorm r hr).fin_le (K + 1)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (ENNReal.ofReal_ne_top (r := (K : ℝ))))
    (h (fun i : Fin (K + 1) => ∑ j ∈ Finset.range i, w j) _ fun i => ?_)
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun j _ => hw j).trans ?_))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.lt_succ_iff.mp i.isLt

/-- **Energy of blocks (O3)**: for `1 < P < 2`, `r = P'`, an orthogonal system with energy
`≥ D/2` and `K ≤ 2D` terms cannot satisfy `∫ V^P ≤ C^P D^{P-1}` when `D` is large. -/
theorem energy_contra {P : ℝ} (hP1 : 1 < P) (hP2 : P < 2) (C : ℝ) : ∃ M : ℕ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (D K : ℕ)
      (v : ℕ → Ω → ℂ), M ≤ D → D ≤ K → K ≤ 2 * D → (∀ j, Measurable (v j)) →
      (∀ j x, ‖v j x‖ ≤ 1) →
      (∀ i < K, ∀ j < K, i ≠ j → ∫ x, v i x * conj (v j x) ∂μ = 0) →
      (D : ℝ) / 2 ≤ ∑ j ∈ Finset.range K, ∫ x, ‖v j x‖ ^ 2 ∂μ →
      ¬ ∫⁻ x, (TorusVariation.rVar (P / (P - 1)) fun i : Fin (K + 1) =>
          ∑ j ∈ Finset.range i, v j x) ^ P ∂μ ≤
        ENNReal.ofReal C ^ P * ENNReal.ofReal ((D : ℝ) ^ (P - 1)) := by
  have hP0 : 0 < P := by linarith
  have hP10 : 0 < P - 1 := by linarith
  obtain ⟨r, hrdef⟩ : ∃ r, r = P / (P - 1) := ⟨_, rfl⟩
  have hr2 : 2 < r := by
    rw [hrdef, lt_div_iff₀ hP10]
    linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨a, hadef⟩ : ∃ a, a = 2 / P - 1 := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [hadef, sub_pos, lt_div_iff₀ hP0]
    linarith
  have ha1 : a ≤ 1 := by
    rw [hadef, sub_le_iff_le_add, div_le_iff₀ hP0]
    linarith
  have hra : 1 - 2 / r = a := by
    rw [hrdef, hadef]
    field_simp
    ring
  obtain ⟨B, hB0, hB⟩ := dyadic_sum ha0
  obtain ⟨T, hT⟩ : ∃ T, T = 4 * B * max C 0 ^ P := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * T)
  refine ⟨2 ^ J, fun Ω _ μ _ D K v hMD hDK hKD hm hb ho he H => ?_⟩
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hMD
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  let W : Ω → ℕ → ℂ := fun x k => ∑ j ∈ Finset.range k, v j x
  have hWm : ∀ k, Measurable fun x => W x k := fun k => Finset.measurable_fun_sum _ fun j _ => hm j
  rw [← hrdef] at H
  let V : Ω → ℝ≥0∞ := fun x => TorusVariation.rVar r fun i : Fin (K + 1) => W x i
  have hVm : Measurable V := TorusVariation.measurable_rVar r fun i => hWm i
  have hVt : ∀ x, V x ≠ ∞ := fun x =>
    rVar_ne_top (by linarith) (fun j => v j x) fun j => hb j x
  let X : Ω → ℝ := fun x => (V x).toReal ^ P / (D : ℝ) ^ (P - 1)
  have hX0 : ∀ x, 0 ≤ X x := fun x => by positivity
  -- pointwise
  have hpt : ∀ x, ∑ j ∈ Finset.range J, energy D K (2 ^ j) (W x) ≤ 4 * B * X x := by
    intro x
    have h1 : ∀ j ∈ Finset.range J, energy D K (2 ^ j) (W x) ≤
        4 * min ((2 : ℝ) ^ j) (X x ^ (1 + a) * ((2 : ℝ) ^ j) ^ (-a)) := by
      intro j hj
      have hj' : j < J := Finset.mem_range.mp hj
      have hL : 0 < 2 ^ j := by positivity
      have hLK : 2 ^ j ≤ K :=
        ((Nat.pow_le_pow_right (by norm_num) hj'.le).trans hMD).trans hDK
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
      refine le_min ?_ ?_
      · have h2 := energy_le_len hD hL hKD (fun j => v j x) fun j => hb j x
        push_cast at h2
        have : (0 : ℝ) < 2 ^ j := by positivity
        exact h2.trans (by linarith)
      · have h2 := energy_le_var hD hL hLK hKD hr2 (W x) (hVt x)
        rw [hra] at h2
        push_cast at h2
        refine h2.trans ?_
        change (D : ℝ)⁻¹ * ((4 * D / 2 ^ j : ℝ) ^ a * (V x).toReal ^ 2) ≤ _
        obtain ⟨y, hy⟩ : ∃ y, y = (V x).toReal := ⟨_, rfl⟩
        have hy0 : 0 ≤ y := hy ▸ ENNReal.toReal_nonneg
        simp only [X]
        rw [← hy]
        have e1 : (y ^ P / (D : ℝ) ^ (P - 1)) ^ (1 + a) = y ^ 2 * (D : ℝ) ^ (a - 1) := by
          rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hy0,
            ← Real.rpow_mul hD'.le, div_eq_mul_inv, ← Real.rpow_neg hD'.le,
            show P * (1 + a) = (2 : ℕ) by rw [hadef]; field_simp; norm_num, Real.rpow_natCast]
          congr 2
          rw [hadef]
          field_simp
          ring
        have e2 : (4 * D / 2 ^ j : ℝ) ^ a = 4 ^ a * (D : ℝ) ^ a * ((2 : ℝ) ^ j) ^ (-a) := by
          rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hD'.le,
            div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
        have e3 : (D : ℝ) ^ (a - 1) = (D : ℝ) ^ a * (D : ℝ)⁻¹ := by
          rw [Real.rpow_sub_one hD'.ne', div_eq_mul_inv]
        have e4 : (4 : ℝ) ^ a ≤ 4 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) ha1
          rwa [Real.rpow_one] at this
        rw [e1, e2, e3]
        have hQ : 0 ≤ (D : ℝ)⁻¹ * (D : ℝ) ^ a * ((2 : ℝ) ^ j) ^ (-a) * y ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_right e4 hQ
        linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB _ (hX0 x) J) (by norm_num)
  -- integrals of the energy
  have hWb : ∀ k x, ‖W x k‖ ≤ k := fun k x => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hb j x).trans ?_)
    simp
  have hsqi : ∀ k l, Integrable (fun x => ‖W x k - W x l‖ ^ 2) μ := fun k l =>
    Integrable.of_bound (((hWm k).sub (hWm l)).norm.pow_const 2).aestronglyMeasurable
      ((k + l : ℝ) ^ 2) (.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (hWb k x) (hWb l x))) 2)
  have hEi : ∀ L, Integrable (fun x => energy D K L (W x)) μ := fun L =>
    (integrable_finsetSum _ fun b _ => hsqi _ _).const_mul _
  have hE : ∀ L, 0 < L → 1 / 2 ≤ ∫ x, energy D K L (W x) ∂μ := by
    intro L hL
    simp only [energy]
    rw [integral_const_mul, integral_finsetSum _ fun b _ => hsqi _ _]
    have h1 : ∀ b : ℕ, ∫ x, ‖W x (min ((b + 1) * L) K) - W x (min (b * L) K)‖ ^ 2 ∂μ =
        ∑ j ∈ Finset.range (min ((b + 1) * L) K), ∫ x, ‖v j x‖ ^ 2 ∂μ -
          ∑ j ∈ Finset.range (min (b * L) K), ∫ x, ‖v j x‖ ^ 2 ∂μ := by
      intro b
      have hle : min (b * L) K ≤ min ((b + 1) * L) K :=
        min_le_min (Nat.mul_le_mul_right L (Nat.le_succ b)) le_rfl
      rw [← Finset.sum_Ico_eq_sub _ hle, ← integral_sq_sum _ v hm hb]
      · refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [W]
        rw [← Finset.sum_Ico_eq_sub _ hle]
      · intro i hi j hj hij
        rw [Finset.mem_Ico] at hi hj
        exact ho i (by omega) j (by omega) hij
    simp only [h1]
    rw [Finset.sum_range_sub (fun b => ∑ j ∈ Finset.range (min (b * L) K), ∫ x, ‖v j x‖ ^ 2 ∂μ),
      min_last hL]
    simp only [zero_mul, Nat.zero_min, Finset.range_zero, Finset.sum_empty, sub_zero]
    rw [le_inv_mul_iff₀ hD']
    linarith
  -- contradiction
  have hEn : ∀ L x, 0 ≤ energy D K L (W x) := fun L x => by
    unfold energy
    positivity
  have h1 : (J : ℝ) / 2 ≤ ∫ x, ∑ j ∈ Finset.range J, energy D K (2 ^ j) (W x) ∂μ := by
    rw [integral_finsetSum _ fun j _ => hEi _]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => hE (2 ^ j) (by positivity))
    simp
    ring
  have h2 : ENNReal.ofReal ((J : ℝ) / 2) ≤ ENNReal.ofReal T := by
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun j _ => hEi _)
      (.of_forall fun x => Finset.sum_nonneg fun j _ => hEn _ x)]
    have e : ∀ x, ENNReal.ofReal (4 * B * X x) =
        ENNReal.ofReal (4 * B / (D : ℝ) ^ (P - 1)) * V x ^ P := by
      intro x
      have h3 : V x ^ P = ENNReal.ofReal ((V x).toReal ^ P) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hP0.le,
          ENNReal.ofReal_toReal (hVt x)]
      rw [h3, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [X]
      ring
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)).trans ?_
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl H).trans ?_
    refine (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (le_max_left C 0)) hP0.le) le_rfl)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hP0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hT]
    congr 1
    field_simp
  rw [ENNReal.ofReal_le_ofReal_iff hT0] at h2
  linarith

/-! ## The Fejér kernel of a set `A` -/

section Kernel

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

open Classical in
/-- The coefficients of the kernel: `|{(a, b) ∈ A × A : a/b = γ}| / |A|`. -/
def rep (A : Finset (PontryaginDual G)) (γ : PontryaginDual G) : ℝ :=
  (((A ×ˢ A).filter fun q => q.1 / q.2 = γ).card : ℝ) / A.card

omit [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
  [MeasurableSpace G] [BorelSpace G] in
theorem rep_nonneg (A : Finset (PontryaginDual G)) (γ : PontryaginDual G) : 0 ≤ rep A γ := by
  unfold rep
  positivity

omit [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
  [MeasurableSpace G] [BorelSpace G] in
theorem rep_le_one (A : Finset (PontryaginDual G)) (γ : PontryaginDual G) : rep A γ ≤ 1 := by
  classical
  unfold rep
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have h : ((A ×ˢ A).filter fun q => q.1 / q.2 = γ).card ≤ A.card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun q hq => ?_) fun q hq q' hq' h => ?_
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
    · have h1 := (Finset.mem_filter.mp hq).2
      have h2 := (Finset.mem_filter.mp hq').2
      refine Prod.ext ?_ h
      rw [← h2, h] at h1
      exact div_left_injective h1
  exact_mod_cast h

omit [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
  [MeasurableSpace G] [BorelSpace G] in
open Classical in
/-- The kernel is `|A|⁻¹ |∑_{a ∈ A} a(x)|²`. -/
theorem sum_rep (A : Finset (PontryaginDual G)) (x : G) :
    ∑ γ ∈ A / A, (rep A γ : ℂ) * (γ x : ℂ) =
      (((A.card : ℝ)⁻¹ * ‖∑ a ∈ A, (a x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ((‖∑ a ∈ A, (a x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ q ∈ A ×ˢ A, ((q.1 / q.2 : PontryaginDual G) x : ℂ) := by
    rw [Finset.sum_product]
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change _ = (((a x) / (b x) : Circle) : ℂ)
    rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  rw [Complex.ofReal_mul, h1, ← Finset.sum_fiberwise_of_maps_to (t := A / A)
    (g := fun q : PontryaginDual G × PontryaginDual G => q.1 / q.2)
    fun q hq => Finset.div_mem_div (Finset.mem_product.mp hq).1 (Finset.mem_product.mp hq).2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2], Finset.sum_const,
    nsmul_eq_mul, rep]
  push_cast
  ring

open Classical in
theorem sum_rep_one (A : Finset (PontryaginDual G)) (hA : 0 < A.card) :
    ∑ γ ∈ A / A, rep A γ = A.card := by
  have h := sum_rep A (1 : G)
  simp only [map_one, Circle.coe_one, mul_one, Finset.sum_const, nsmul_eq_mul,
    Complex.norm_natCast] at h
  have h2 : ((∑ γ ∈ A / A, rep A γ : ℝ) : ℂ) = ((A.card : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, h]
    congr 1
    have : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
    field_simp
  exact Complex.ofReal_injective h2

open Classical in
/-- `∫ f^P ≤ |A|^{P-1}`, since `0 ≤ f ≤ |A|` and `∫ f = 1`. -/
theorem kernel_norm (A : Finset (PontryaginDual G)) (hA : 0 < A.card) {P : ℝ} (hP : 1 < P) :
    ∫⁻ x, ‖∑ γ ∈ A / A, (rep A γ : ℂ) * (γ x : ℂ)‖ₑ ^ P ∂μ ≤
      ENNReal.ofReal ((A.card : ℝ) ^ (P - 1)) := by
  have hD : (0 : ℝ) < A.card := by exact_mod_cast hA
  let f : G → ℝ := fun x => (A.card : ℝ)⁻¹ * ‖∑ a ∈ A, (a x : ℂ)‖ ^ 2
  have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
  have hfc : Continuous f :=
    continuous_const.mul ((continuous_finsetSum _ fun a _ => continuous_chi a).norm.pow 2)
  have hf1 : ∀ x, f x ≤ A.card := by
    intro x
    have h : ‖∑ a ∈ A, (a x : ℂ)‖ ≤ A.card := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    simp only [f]
    rw [inv_mul_le_iff₀ hD, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hint : ∫ x, f x ∂μ = 1 := by
    simp only [f]
    rw [integral_const_mul, integral_sq_sum A (fun a x => (a x : ℂ))
      (fun a => (continuous_chi a).measurable) (fun a x => (Circle.norm_coe _).le)
      fun a _ b _ hab => by rw [integral_chi_mul_conj, ite_eq_right hab]]
    simp only [Circle.norm_coe, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one,
      Finset.sum_const, nsmul_eq_mul]
    exact inv_mul_cancel₀ hD.ne'
  have hpt : ∀ x, ‖∑ γ ∈ A / A, (rep A γ : ℂ) * (γ x : ℂ)‖ₑ ^ P ≤
      ENNReal.ofReal ((A.card : ℝ) ^ (P - 1)) * ENNReal.ofReal (f x) := by
    intro x
    rw [sum_rep, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hf0 x),
      ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : f x ^ P = f x ^ (P - 1) * f x := by
      rcases (hf0 x).eq_or_lt with h | h
      · rw [← h, Real.zero_rpow (by linarith), mul_zero]
      · rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hf0 x) (hf1 x) (by linarith)) (hf0 x)
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
    (hfc.integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall hf0), hint,
    ENNReal.ofReal_one, mul_one]

end Kernel

/-! ## The main theorem of Part IV -/

open Classical in
/-- For `r ≤ max(2, p')` and every `C` there is `M` such that on no group whose dual has a set `A`
with `|A| ≥ M`, `|A/A| ≤ 2|A|`, does the estimate with constant `C` hold, whatever the positions of
the characters. -/
theorem key {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞) (hr1 : 1 ≤ r)
    (hr : r ≤ max 2 (TorusVariation.conjExp p)) (C : ℝ) : ∃ M : ℕ,
    ∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (pos : PontryaginDual G → ℕ),
      Function.Injective pos →
      (∃ A : Finset (PontryaginDual G), M ≤ A.card ∧ (A / A).card ≤ 2 * A.card) →
      ¬ PolyBound μ pos p r C := by
  have hr0 : 0 < r := by linarith
  have hP1 : 1 < p.toReal := TorusBasis.Burkholder.one_lt_toReal hp1 hp.ne
  rcases le_or_gt 2 p with hp2 | hp2
  · -- `p ≥ 2`, `r ≤ 2`
    have hP2 : 2 ≤ p.toReal := by
      have := ENNReal.toReal_mono hp.ne hp2
      simpa using this
    have hr2 : r ≤ 2 := by
      refine hr.trans (max_le le_rfl ?_)
      rw [TorusVariation.conjExp, div_le_iff₀ (by linarith)]
      linarith
    obtain ⟨n, hn⟩ := random_coeff.{u} hp2 hp C
    refine ⟨n, fun G _ _ _ _ _ _ _ μ _ _ pos hpos ⟨A, hA, _⟩ H => ?_⟩
    obtain ⟨F, -, hF⟩ := Finset.exists_subset_card_eq hA
    obtain ⟨g, -, -, hg⟩ := H.list hpos hp1 hp hr0 hr2 F
    rw [hF] at hg
    exact hn G μ (fun j x => g j x) (fun j => (continuous_chi (g j)).measurable) hg
  · -- `p < 2`, `r ≤ p'`
    have hP2 : p.toReal < 2 := by
      have := (ENNReal.toReal_lt_toReal hp.ne ENNReal.ofNat_ne_top).mpr hp2
      simpa using this
    have hrp : r ≤ TorusVariation.conjExp p := by
      refine hr.trans (max_le ?_ le_rfl)
      rw [TorusVariation.conjExp, le_div_iff₀ (by linarith)]
      linarith
    obtain ⟨M, hM⟩ := energy_contra.{u} hP1 hP2 C
    refine ⟨max M 1, fun G _ _ _ _ _ _ _ μ _ _ pos hpos ⟨A, hA, hAA⟩ H => ?_⟩
    have hA0 : 0 < A.card := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hA)
    have hD : (0 : ℝ) < A.card := by exact_mod_cast hA0
    obtain ⟨g, hgi, hgs, hg⟩ := H.list hpos hp1 hp hr0 hrp (A / A)
    have hb := hg fun j => (rep A (g j) : ℂ)
    have hsum : ∀ x, ∑ j ∈ Finset.range (A / A).card, (rep A (g j) : ℂ) * (g j x : ℂ) =
        ∑ γ ∈ A / A, (rep A γ : ℂ) * (γ x : ℂ) := fun x =>
      (hgs fun γ => (rep A γ : ℂ) * (γ x : ℂ)).symm
    simp only [hsum] at hb
    have hKD : A.card ≤ (A / A).card := Finset.card_le_card_div_self
    have hn : ∀ j x, ‖(rep A (g j) : ℂ) * (g j x : ℂ)‖ = rep A (g j) := fun j x => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (rep_nonneg A _)]
    refine hM G μ A.card (A / A).card (fun j x => (rep A (g j) : ℂ) * (g j x : ℂ))
      ((le_max_left _ _).trans hA) hKD hAA
      (fun j => ((continuous_chi (g j)).measurable).const_mul _)
      (fun j x => (hn j x).le.trans (rep_le_one A _)) ?_ ?_
      (hb.trans (mul_le_mul' le_rfl (kernel_norm μ A hA0 hP1)))
    · intro i hi j hj hij
      have e : ∀ x, (rep A (g i) : ℂ) * (g i x : ℂ) * conj ((rep A (g j) : ℂ) * (g j x : ℂ)) =
          (rep A (g i) : ℂ) * (rep A (g j) : ℂ) * ((g i x : ℂ) * conj (g j x : ℂ)) := fun x => by
        rw [map_mul, Complex.conj_ofReal]
        ring
      simp only [e]
      rw [integral_const_mul, integral_chi_mul_conj, ite_eq_right, mul_zero]
      exact fun h => hij (hgi (by simpa using hi) (by simpa using hj) h)
    · simp only [hn, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have h1 : ∑ j ∈ Finset.range (A / A).card, rep A (g j) ^ 2 =
          ∑ γ ∈ A / A, rep A γ ^ 2 := by
        have h := hgs fun γ => ((rep A γ ^ 2 : ℝ) : ℂ)
        simp only [← Complex.ofReal_sum] at h
        exact (Complex.ofReal_injective h).symm
      rw [h1]
      have h2 := sq_sum_le_card_mul_sum_sq (s := A / A) (f := rep A)
      rw [sum_rep_one A hA0] at h2
      have h3 : ((A / A).card : ℝ) ≤ 2 * A.card := by exact_mod_cast hAA
      have h4 : 0 ≤ ∑ γ ∈ A / A, rep A γ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h5 := h2.trans (mul_le_mul_of_nonneg_right h3 h4)
      have h6 : (A.card : ℝ) * A.card ≤ A.card * (2 * ∑ γ ∈ A / A, rep A γ ^ 2) := by nlinarith
      have h7 := le_of_mul_le_mul_left h6 hD
      linarith

/-! ## Sets with small `A/A` -/

open Classical in
/-- An infinite abelian group has arbitrarily large sets with `|A/A| ≤ 2|A|`: finite subgroups if
it is a torsion group, and progressions otherwise. -/
theorem exists_small_div {Γ : Type*} [CommGroup Γ] [Infinite Γ] (M : ℕ) :
    ∃ A : Finset Γ, M ≤ A.card ∧ (A / A).card ≤ 2 * A.card := by
  by_cases ht : IsMulTorsion Γ
  · obtain ⟨S, -, hS⟩ := (Set.infinite_univ (α := Γ)).exists_subset_card_eq M
    let H : Subgroup Γ := Subgroup.closure (S : Set Γ)
    have hfg : IsMulFG H := Subgroup.isMulFG_iff.mpr ⟨S, rfl⟩
    have hfin : Finite H := CommGroup.finite_of_fg_isMulTorsion _ (ht.subgroup H)
    have hfs : (H : Set Γ).Finite := Set.toFinite _
    refine ⟨hfs.toFinset, ?_, ?_⟩
    · rw [← hS]
      refine Finset.card_le_card fun x hx => ?_
      rw [Set.Finite.mem_toFinset]
      exact Subgroup.subset_closure hx
    · have h : hfs.toFinset / hfs.toFinset ⊆ hfs.toFinset := by
        intro x hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_div.mp hx
        rw [Set.Finite.mem_toFinset] at ha hb ⊢
        exact H.div_mem ha hb
      have := Finset.card_le_card h
      omega
  · obtain ⟨γ, hγ⟩ : ∃ γ : Γ, ¬ IsOfFinOrder γ := by
      by_contra! h
      exact ht h
    have hinj : Function.Injective fun n : ℤ => γ ^ n :=
      injective_zpow_iff_not_isOfFinOrder.mpr hγ
    let A : Finset Γ := (Finset.Ico (0 : ℤ) M).image fun n : ℤ => γ ^ n
    have hA : A.card = M := by
      rw [Finset.card_image_of_injective _ hinj]
      simp
    refine ⟨A, hA.ge, ?_⟩
    have h : A / A ⊆ (Finset.Ico (-(M : ℤ)) M).image fun n : ℤ => γ ^ n := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_div.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      rw [Finset.mem_Ico] at hi hj
      refine Finset.mem_image.mpr ⟨i - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      exact (zpow_sub γ i j).trans (div_eq_mul_inv _ _).symm
    refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
    rw [hA, Int.card_Ico]
    omega

/-- The dual of a finite group has at least as many elements as the group. -/
theorem card_le_card_dual (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G] [Finite G] :
    Nat.card G ≤ Nat.card (PontryaginDual G) := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have h : Nat.card (G →* ℂˣ) = Nat.card G := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
  rw [← h]
  have hn : ∀ (ψ : G →* ℂˣ) (x : G), ‖((ψ x : ℂˣ) : ℂ)‖ = 1 := fun ψ x => by
    refine Complex.norm_eq_one_of_pow_eq_one (n := Nat.card G) ?_ Nat.card_pos.ne'
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  let F : (G →* ℂˣ) → PontryaginDual G := fun ψ =>
    ({ toFun := fun x => ⟨((ψ x : ℂˣ) : ℂ), mem_sphere_zero_iff_norm.mpr (hn ψ x)⟩
       map_one' := by
        ext
        simp
       map_mul' := fun x y => by
        ext
        simp only [map_mul, Units.val_mul]
        rfl
       continuous_toFun := continuous_of_discreteTopology } : G →ₜ* Circle)
  refine Nat.card_le_card_of_injective F fun ψ φ hψ => ?_
  ext x
  exact congrArg (fun χ : PontryaginDual G => ((χ x : Circle) : ℂ)) hψ

/-! ## Theorems A(ii) and B(ii) -/

/-- **Theorem A(ii)** (paper: "Proof of Theorems A(ii) and B(ii)"). UNCONDITIONAL. -/
theorem theorem_A_ii : Theorem_A_ii.{u} := by
  classical
  intro G _ _ _ _ _ _ _ _ μ _ _ e p r hp1 hp hr1 hr C h
  obtain ⟨M, hM⟩ := key.{u} hp1 hp hr1 hr C
  have : Infinite (PontryaginDual G) := Infinite.of_injective e e.injective
  exact hM G μ e.symm e.symm.injective (exists_small_div M) h.poly

/-- **Theorem B(ii)** (paper: "Proof of Theorems A(ii) and B(ii)"). UNCONDITIONAL. -/
theorem theorem_B_ii : Theorem_B_ii.{u} := by
  classical
  intro G _ _ _ _ _ _ _ _ μ _ _ n e p r hcard hp1 hp hr1 hr C
  obtain ⟨M, hM⟩ := key.{u} hp1 hp hr1 hr C
  filter_upwards [hcard.eventually_ge_atTop M] with k hk h
  have : Fintype (PontryaginDual (G k)) := Fintype.ofEquiv _ (e k)
  refine hM (G k) (μ k) (fun γ => ((e k).symm γ : ℕ))
    (fun a b hab => (e k).symm.injective (Fin.ext hab)) ⟨Finset.univ, ?_, ?_⟩
    (h.poly hp1 hp (by linarith))
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hk.trans (card_le_card_dual (G k))
  · have := Finset.card_le_univ ((Finset.univ : Finset (PontryaginDual (G k))) / Finset.univ)
    rw [Finset.card_univ]
    omega

end CompactVariation

#print axioms CompactVariation.theorem_A_ii
#print axioms CompactVariation.theorem_B_ii
