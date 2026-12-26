import VariationCompactGroups.TorusMaximal.Symbols
import VariationCompactGroups.TorusMaximal.Cylinders

/-!
# Block ends and signed block sums (Sections 6 and 7 of `maximal-inequality`)

Also used by `variation-bounds`. We fix `d ≥ 1`, `L = off d` and a polynomial `f` on `𝕋^d`. For
`k < d`:
* `AA k f = T_{F_{k+1}} f` (in the paper `A_{k+1} f`), `BB k f = U_{off k} f` (in the paper
  `B_{k+1} f`);
* `sign_bound`: Proposition 6.1 (`prop:sign`), `‖∑_k s_k (AA k - BB k) f‖_p ≤ Λ_p ‖f‖_p`;
* `blocks_signed`: `‖∑_k s_k f_k‖_p ≤ C_p ‖f‖_p`, `f_k = AA k f - AA (k-1) f`, for `|s_k| ≤ 1`;
* `norm_le_avg_signs`: `|z_k| ≤ E_ε |∑_j ε_j z_j|`.
The constants depend only on `p`. Unconditional.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace TorusMaximal

open TorusBasis

open private mult_sum mult_eq_sum mult_congr_ae norm_charN_apply exists_conj
  fhat_sum from VariationCompactGroups.TorusBasis.CharacterBasis

/-! ## The cylinders `H_m` have the form (4.1) in `ℤ^d` -/

/-- The centre `ĉ_m ∈ ℤ^d`. -/
def cen {d : ℕ} (m : ℕ) (i : Fin d) : ℤ :=
  if h : (i : ℕ) < tr m + 1 then (D (tr m)).cHat (loc m) ⟨i, h⟩ else 0

/-- The sets `J^m_i`, `i < d`. -/
def JJ {d : ℕ} (m : ℕ) (i : Fin d) : Set ℤ :=
  if h : (i : ℕ) < tr m + 1 then (D (tr m)).JSet (loc m) ⟨i, h⟩ else {a | a ≠ 0}

theorem isWall_JJ {d : ℕ} (m : ℕ) (i : Fin d) : IsWall (JJ m i) := by
  unfold JJ
  split_ifs with h
  · unfold Construction.JSet
    split_ifs
    · exact .inl ⟨_, rfl⟩
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inr rfl)
  · exact .inr (.inr rfl)

theorem mem_HH_iff {d m : ℕ} (h1 : 1 ≤ m) (hd : tr m + 1 ≤ d) (y : Fin d → ℤ) :
    y + cen m ∈ HH m ↔ y ∈ Hcen (JJ m) := by
  obtain ⟨hl1, hl2, -⟩ := loc_spec h1
  have e : res (tr m + 1) (y + cen m) = res (tr m + 1) y + (D (tr m)).cHat (loc m) := by
    funext i
    have hi : (i : ℕ) < d := i.isLt.trans_le hd
    simp only [res, hi, dite_true, Pi.add_apply, cen, i.isLt, Fin.eta]
  have hr : ∀ (i : Fin d) (h : (i : ℕ) < tr m + 1), res (tr m + 1) y ⟨i, h⟩ = y i := by
    intro i h
    simp only [res, i.isLt, dite_true, Fin.eta]
  have hr' : ∀ i : Fin (tr m + 1), res (tr m + 1) y i = y ⟨i, i.isLt.trans_le hd⟩ := by
    intro i
    simp only [res, i.isLt.trans_le hd, dite_true]
  have h0 : y + cen m ∈ HH m ↔ res (tr m + 1) y ∈ (D (tr m)).Hc (loc m) := by
    change res (tr m + 1) (y + cen m) ∈ (D (tr m)).H (loc m) ↔
      res (tr m + 1) y ∈ (D (tr m)).Hc (loc m)
    rw [e]
    exact Iff.rfl
  rw [h0, (D (tr m)).Hc_eq (Nat.succ_pos _) hl1 hl2]
  constructor
  · rintro (hz | ⟨i, hi, hJ⟩)
    · have hz : res (tr m + 1) y = 0 := hz
      by_cases hy : y = 0
      · exact .inl hy
      · obtain ⟨i, hi, -⟩ := existsUnique_firstAt hy
        refine .inr ⟨i, hi, ?_⟩
        rw [JJ, dite_eq_right fun h => hi.2 (by rw [← hr i h, hz]; rfl)]
        exact hi.2
    · refine .inr ⟨⟨i, i.isLt.trans_le hd⟩, ⟨fun l hl => ?_, ?_⟩, ?_⟩
      · have hl' : (l : ℕ) < tr m + 1 := (Fin.lt_def.mp hl).trans i.isLt
        rw [← hr l hl']
        exact hi.1 ⟨l, hl'⟩ hl
      · rw [← hr']
        exact hi.2
      · rw [JJ, dite_eq_left i.isLt, ← hr']
        exact hJ
  · rintro (hz | ⟨i, hi, hJ⟩)
    · have hz : y = 0 := hz
      left
      funext i
      rw [hr', hz]
      rfl
    · by_cases h : (i : ℕ) < tr m + 1
      · refine .inr ⟨⟨i, h⟩, ⟨fun l hl => ?_, ?_⟩, ?_⟩
        · rw [hr']
          exact hi.1 _ hl
        · rw [hr]
          exact hi.2
        · rw [JJ, dite_eq_left h] at hJ
          rw [hr]
          exact hJ
      · left
        funext l
        rw [hr']
        exact hi.1 _ (Fin.lt_def.mpr (l.isLt.trans_le (not_lt.mp h)))

/-! ## Decomposition and remainder -/

/-- Explicit formula for `mult σ f` for a polynomial `f`, common to all symbols `σ`. -/
theorem trig_formula {d : ℕ} {f : C(Fin d → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) :
    ∃ (S : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ), ∀ (σ : (Fin d → ℤ) → ℝ) θ,
      mult σ f θ = ∑ y ∈ S, (σ y : ℂ) * a y * charN y θ := by
  obtain ⟨S, a, rfl⟩ := hf
  refine ⟨S, a, fun σ θ => ?_⟩
  rw [mult_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

section Fixed

variable {d : ℕ}

/-- `T_{F_{k+1}} f`. -/
def AA (k : ℕ) (f : C(Fin d → UnitAddCircle, ℂ)) : C(Fin d → UnitAddCircle, ℂ) :=
  mult (ind (FF k)) f

/-- `U_{off k} f`, in the paper `B_{k+1} f`. -/
def BB (k : ℕ) (f : C(Fin d → UnitAddCircle, ℂ)) : C(Fin d → UnitAddCircle, ℂ) :=
  mult (symU phi (off d) (off k)) f

/-- Decomposition (6.1) (`eq:decomp`):
`Δ_{k+1} f = ∑_{m ∈ I_{k+1}} D̃_m T_{H_m} D_m f + ℰ_{k+1} f`. -/
theorem AA_sub_BB {f : C(Fin d → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) (k : ℕ)
    (θ : Fin d → UnitAddCircle) : AA k f θ - BB k f θ =
      ∑ m ∈ Ik k, mult (symDt phi (off d) m) (mult (ind (HH m)) (mult (symD phi (off d) m) f)) θ +
        mult (symE k) f θ := by
  simp only [AA, BB, mult_mult hf]
  obtain ⟨S, a, h⟩ := trig_formula hf
  simp only [h]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [symE]
  push_cast
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have e : ∀ m ∈ Ik k, (symDt phi (off d) m y : ℂ) * ((ind (HH m) y : ℂ) *
      (symD phi (off d) m y : ℂ)) =
      (symDt phi (off d) m y : ℂ) * (ind (HH m) y : ℂ) * (symD phi (off d) m y : ℂ) :=
    fun m _ => by ring
  rw [Finset.sum_congr rfl e]
  ring

/-- `|\hat f(y)| ≤ ‖f‖_P`. -/
theorem enorm_fhat_le {P : ℝ} (hP : 1 ≤ P) (f : C(Fin d → UnitAddCircle, ℂ)) (y : Fin d → ℤ) :
    ‖fhat f y‖ₑ ≤ nrm P (haarN d) fun θ => ‖f θ‖ₑ := by
  have h1 : ‖fhat f y‖ₑ ≤ ∫⁻ θ, ‖f θ‖ₑ ∂haarN d := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun θ => ?_))
    rw [eNorm_mul, ← ofReal_norm (conj (charN y θ)), RCLike.norm_conj, norm_charN_apply,
      ENNReal.ofReal_one, mul_one]
  refine h1.trans ?_
  have h2 := eLpNorm'_le_eLpNorm'_of_exponent_le (f := f) one_pos hP (haarN d)
    f.continuous.aestronglyMeasurable
  simpa only [eLpNorm'_eq_lintegral_eNorm, ENNReal.rpow_one, one_div, inv_one, nrm] using h2

/-- A multiplier with symbol `E` such that `∑_x |E(x)| ≤ 1` is a contraction on `L^P`. -/
theorem nrm_mult_le_of_sum_le_one {P : ℝ} (hP : 1 ≤ P) {E : (Fin d → ℤ) → ℝ}
    (hE : ∀ S : Finset (Fin d → ℤ), ∑ x ∈ S, |E x| ≤ 1) {f : C(Fin d → UnitAddCircle, ℂ)}
    (hf : IsTrigPoly f) :
    nrm P (haarN d) (fun θ => ‖mult E f θ‖ₑ) ≤ nrm P (haarN d) fun θ => ‖f θ‖ₑ := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  obtain ⟨S, a, rfl⟩ := hf
  obtain ⟨N, hN⟩ : ∃ N, N = nrm P (haarN d) fun θ =>
    ‖(∑ y ∈ S, a y • charN y : C(Fin d → UnitAddCircle, ℂ)) θ‖ₑ := ⟨_, rfl⟩
  have ha : ∀ y ∈ S, ‖a y‖ₑ ≤ N := fun y hy => by
    have h := enorm_fhat_le hP (∑ y ∈ S, a y • charN y) y
    rwa [fhat_sum, ite_eq_left hy, ← hN] at h
  have hpt : ∀ θ, ‖mult E (∑ y ∈ S, a y • charN y : C(Fin d → UnitAddCircle, ℂ)) θ‖ₑ ≤ N := by
    intro θ
    rw [mult_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine (eNorm_sum_le _ _).trans ?_
    calc ∑ y ∈ S, ‖(E y : ℂ) * a y * charN y θ‖ₑ ≤ ∑ y ∈ S, ENNReal.ofReal |E y| * N := by
          refine Finset.sum_le_sum fun y hy => ?_
          rw [eNorm_mul, eNorm_mul, ← ofReal_norm (charN y θ), norm_charN_apply, ENNReal.ofReal_one,
            mul_one, ← ofReal_norm (E y : ℂ), Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul' le_rfl (ha y hy)
      _ = ENNReal.ofReal (∑ y ∈ S, |E y|) * N := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun y _ => abs_nonneg _]
      _ ≤ 1 * N := mul_le_mul' (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hE S)) le_rfl
      _ = N := one_mul N
  rw [← hN]
  refine (nrm_mono hP0.le (.of_forall hpt)).trans (le_of_eq ?_)
  rw [nrm, lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne',
    ENNReal.rpow_one]

end Fixed

/-! ## Proposition 6.1 -/

/-- **Proposition 6.1** (`prop:sign`): `‖∑_k s_k Δ_k f‖_p ≤ Λ_p ‖f‖_p` for constants `|s_k| ≤ 1`,
with a constant depending only on `p` (independent of `d`). -/
theorem sign_bound {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ Λ : ℝ≥0∞, Λ ≠ ∞ ∧
    ∀ {d : ℕ}, 1 ≤ d → ∀ f : C(Fin d → UnitAddCircle, ℂ), IsTrigPoly f → ∀ s : ℕ → ℝ,
      (∀ k, |s k| ≤ 1) → nrm p.toReal (haarN d)
        (fun θ => ‖∑ k ∈ Finset.range d, (s k : ℂ) * (AA k f θ - BB k f θ)‖ₑ) ≤
          Λ * nrm p.toReal (haarN d) fun θ => ‖f θ‖ₑ := by
  have hfact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨p', hpp, hp1', hp'⟩ := exists_conj hp1 hp
  obtain ⟨v, hv0, hv⟩ := exists_cylinders hp1 hp
  obtain ⟨b, hb1, hb⟩ := exists_sqBound hp1 hp
  obtain ⟨b', hb1', hb'⟩ := exists_sqBound hp1' hp'
  refine ⟨ENNReal.ofReal (3 * b') * (ENNReal.ofReal v * ENNReal.ofReal b) + 1,
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ENNReal.one_ne_top⟩,
    fun {d} hd f hf s hs => ?_⟩
  have hS := scales_phi (d := d)
  -- `u_m = s_{n_m} D_m f`, `G_m = T_{H_m} u_m`
  let u : ℕ → C(Fin d → UnitAddCircle, ℂ) := fun m =>
    mult (fun y => s (tr m) * symD phi (off d) m y) f
  have hu : ∀ m, IsTrigPoly (u m) := fun m => hf.mult _
  let G : ℕ → C(Fin d → UnitAddCircle, ℂ) := fun m => mult (ind (HH m)) (u m)
  let g : ℕ → Lp ℂ p (haarN d) := fun m => ContinuousMap.toLp p (haarN d) ℂ (G m)
  have hgG : ∀ m, g m =ᵐ[haarN d] G m := fun m => ContinuousMap.coeFn_toLp (haarN d) (G m)
  let E : (Fin d → ℤ) → ℝ := fun x => ∑ k ∈ Finset.range d, s k * symE k x
  -- identity
  have hsplit : ∀ θ, ∑ k ∈ Finset.range d, (s k : ℂ) * (AA k f θ - BB k f θ) =
      ∑ m ∈ Finset.Icc 1 (off d), mult (symDt phi (off d) m) (g m) θ + mult E f θ := by
    intro θ
    have e1 : ∀ m, mult (symDt phi (off d) m) (g m) θ = (s (tr m) : ℂ) *
        mult (symDt phi (off d) m) (mult (ind (HH m)) (mult (symD phi (off d) m) f)) θ := by
      intro m
      rw [mult_congr_ae _ (hgG m)]
      simp only [G, u, mult_mult hf]
      obtain ⟨S, a, h⟩ := trig_formula hf
      simp only [h]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast
      ring
    have e2 : mult E f θ = ∑ k ∈ Finset.range d, (s k : ℂ) * mult (symE k) f θ := by
      obtain ⟨S, a, h⟩ := trig_formula hf
      simp only [h, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [E]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e2, ← sum_Ik, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [AA_sub_BB hf, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m hm => by rw [e1, tr_of_mem hm]
  -- main part
  have hmain : nrm p.toReal (haarN d)
      (fun θ => ‖∑ m ∈ Finset.Icc 1 (off d), mult (symDt phi (off d) m) (g m) θ‖ₑ) ≤
      ENNReal.ofReal (3 * b') * (ENNReal.ofReal v * ENNReal.ofReal b) *
        nrm p.toReal (haarN d) fun θ => ‖f θ‖ₑ := by
    have hc : Continuous fun θ =>
        ∑ m ∈ Finset.Icc 1 (off d), mult (symDt phi (off d) m) (g m) θ :=
      continuous_finsetSum _ fun m _ => (mult (symDt phi (off d) m) (g m)).continuous
    rw [← eLpNorm_eq_nrm hp0 hp.ne hc.aestronglyMeasurable,
      ← eLpNorm_eq_nrm hp0 hp.ne f.continuous.aestronglyMeasurable]
    let κ : Type := {m // m ∈ Finset.Icc 1 (off d)}
    let _ : Fintype κ := inferInstanceAs (Fintype {m // m ∈ Finset.Icc 1 (off d)})
    have hκ : ∀ a : κ, 1 ≤ (a : ℕ) ∧ (a : ℕ) ≤ off d := fun a => Finset.mem_Icc.mp a.property
    have s1 := hS.norm_sum_Dt_le hp1 hp hb' g
    have s2 := hv (fun a : κ => HH (d := d) a) (fun a => cen a) (fun a => JJ a)
      (fun a i => isWall_JJ a i) (fun a y => mem_HH_iff (hκ a).1 (tr_lt (hκ a).1 (hκ a).2) y)
      (fun a => u a) fun a => hu a
    have e2 : eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 (off d), ‖g m θ‖ ^ 2)) p (haarN d) =
        eLpNorm (fun θ => √(∑ a : κ, ‖mult (ind (HH (a : ℕ))) (u a) θ‖ ^ 2)) p (haarN d) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [(Finset.eventually_all (Finset.Icc 1 (off d))).mpr fun m _ => hgG m]
        with θ hθ
      rw [← Finset.sum_coe_sort (Finset.Icc 1 (off d)) fun m => ‖g m θ‖ ^ 2]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => by rw [hθ a a.property])
    have s3 : eLpNorm (fun θ => √(∑ a : κ, ‖u a θ‖ ^ 2)) p (haarN d) ≤
        ENNReal.ofReal b * eLpNorm f p (haarN d) := by
      refine le_trans ?_ (hS.square_function_D_trig hp1 hp hb hf)
      have hcu : Continuous fun θ => √(∑ a : κ, ‖u a θ‖ ^ 2) :=
        Real.continuous_sqrt.comp (continuous_finsetSum _ fun a _ => (u a).continuous.norm.pow 2)
      refine eLpNorm_mono_real hcu.aestronglyMeasurable fun θ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        ← Finset.sum_coe_sort (Finset.Icc 1 (off d)) fun m => ‖mult (symD phi (off d) m) f θ‖ ^ 2]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
      have e3 : u a θ = (s (tr a) : ℂ) * mult (symD phi (off d) a) f θ := by
        simp only [u]
        obtain ⟨S, a', h⟩ := trig_formula hf
        simp only [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        push_cast
        ring
      rw [e3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hs _)) 2
    rw [e2] at s1
    refine (s1.trans (mul_le_mul' le_rfl (s2.trans (mul_le_mul' le_rfl s3)))).trans (le_of_eq ?_)
    ring
  -- remainder
  have hrem : nrm p.toReal (haarN d) (fun θ => ‖mult E f θ‖ₑ) ≤
      nrm p.toReal (haarN d) fun θ => ‖f θ‖ₑ := by
    refine nrm_mult_le_of_sum_le_one hP1 (fun S => ?_) hf
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (sum_abs_symE_le hd S)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hs k)
  have hm1 : Measurable fun θ =>
      ‖∑ m ∈ Finset.Icc 1 (off d), mult (symDt phi (off d) m) (g m) θ‖ₑ :=
    (continuous_finsetSum _ fun m _ =>
      (mult (symDt phi (off d) m) (g m)).continuous).measurable.eNorm
  have hm2 : Measurable fun θ => ‖mult E f θ‖ₑ := (mult E f).continuous.measurable.eNorm
  calc nrm p.toReal (haarN d)
        (fun θ => ‖∑ k ∈ Finset.range d, (s k : ℂ) * (AA k f θ - BB k f θ)‖ₑ)
      ≤ nrm p.toReal (haarN d) (fun θ =>
          ‖∑ m ∈ Finset.Icc 1 (off d), mult (symDt phi (off d) m) (g m) θ‖ₑ + ‖mult E f θ‖ₑ) :=
        nrm_mono hP0.le (.of_forall fun θ => by rw [hsplit]; exact eNorm_add_le _ _)
    _ ≤ _ := nrm_add_le hP1 hm1.aemeasurable hm2.aemeasurable
    _ ≤ _ := add_le_add hmain hrem
    _ = _ := by rw [add_mul, one_mul]

/-! ## Averaging over signs -/

/-- The sign `±1` corresponding to a Boolean value. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

/-- `2^d |z_k| ≤ ∑_{ε ∈ {±1}^d} |∑_j ε_j z_j|`. Proof: reflect all signs except the `k`-th one. -/
theorem norm_le_avg_signs {d : ℕ} (z : Fin d → ℂ) (k : Fin d) :
    (2 : ℝ≥0∞) ^ d * ‖z k‖ₑ ≤ ∑ ε : Fin d → Bool, ‖∑ j, (sg (ε j) : ℂ) * z j‖ₑ := by
  classical
  let σ : (Fin d → Bool) → Fin d → Bool := fun ε j => if j = k then ε j else !ε j
  have hσ : Function.Involutive σ := fun ε => by
    funext j
    simp only [σ]
    split_ifs <;> simp
  have hpair : ∀ ε, 2 * ‖z k‖ₑ ≤ ‖∑ j, (sg (ε j) : ℂ) * z j‖ₑ + ‖∑ j, (sg (σ ε j) : ℂ) * z j‖ₑ := by
    intro ε
    have h1 : ∑ j, (sg (ε j) : ℂ) * z j + ∑ j, (sg (σ ε j) : ℂ) * z j =
        2 * ((sg (ε k) : ℂ) * z k) := by
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single k]
      · simp only [σ, ite_true]
        ring
      · intro j _ hj
        simp only [σ, hj, ite_false]
        cases ε j <;> simp [sg]
      · exact fun h => absurd (Finset.mem_univ k) h
    refine le_trans (le_of_eq ?_) (eNorm_add_le _ _)
    rw [h1, eNorm_mul, eNorm_mul, ← ofReal_norm (sg (ε k) : ℂ), Complex.norm_real,
      Real.norm_eq_abs, abs_sg, ENNReal.ofReal_one, one_mul, ← ofReal_norm (2 : ℂ)]
    norm_num
  have h2 := Finset.sum_le_sum fun ε (_ : ε ∈ (Finset.univ : Finset (Fin d → Bool))) => hpair ε
  have h3 : ∑ ε, ‖∑ j, (sg (σ ε j) : ℂ) * z j‖ₑ = ∑ ε : Fin d → Bool, ‖∑ j, (sg (ε j) : ℂ) * z j‖ₑ :=
    Equiv.sum_comp hσ.toPerm fun ε : Fin d → Bool => ‖∑ j, (sg (ε j) : ℂ) * z j‖ₑ
  rw [Finset.sum_add_distrib, h3, ← two_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_left_comm] at h2
  have h4 := (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2
  exact_mod_cast h4

/-- Minkowski's inequality for the average over signs. -/
theorem nrm_le_of_avg_signs {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : ℝ} (hP : 1 ≤ P)
    {d : ℕ} {W : α → ℝ≥0∞} (hW : Measurable W) {G : (Fin d → Bool) → α → ℝ≥0∞}
    (hG : ∀ ε, Measurable (G ε)) (h : ∀ x, (2 : ℝ≥0∞) ^ d * W x ≤ ∑ ε, G ε x) {C : ℝ≥0∞}
    (hC : ∀ ε, nrm P μ (G ε) ≤ C) : nrm P μ W ≤ C := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have h1 : (2 : ℝ≥0∞) ^ d * nrm P μ W ≤ (2 : ℝ≥0∞) ^ d * C := by
    rw [← nrm_const_mul hP0 _ hW.aemeasurable]
    refine (nrm_mono hP0.le (.of_forall h)).trans
      ((nrm_sum_le hP _ fun ε _ => (hG ε).aemeasurable).trans ?_)
    refine (Finset.sum_le_sum fun ε _ => hC ε).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    norm_cast
  exact (ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)).mp h1

/-! ## Block sums -/

/-- Abel summation. -/
theorem abel_sum (s : ℕ → ℂ) (z : ℕ → ℂ) (q : ℕ) :
    ∑ k ∈ Finset.range (q + 1), s k * mdiff (fun k (_ : Unit) => z k) k () =
      ∑ k ∈ Finset.range (q + 1), (s k - if k < q then s (k + 1) else 0) * z k := by
  induction q with
  | zero => simp [mdiff]
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (q + 1), Finset.sum_range_succ _ q,
      Finset.sum_range_succ _ q]
    have e : ∀ k ∈ Finset.range q, (s k - if k < q then s (k + 1) else 0) * z k =
        (s k - if k < q + 1 then s (k + 1) else 0) * z k := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ite_eq_left hk, ite_eq_left (by omega)]
    rw [Finset.sum_congr rfl e]
    simp only [mdiff, lt_irrefl, ite_false, Nat.lt_succ_self, ite_true]
    ring

/-- The `B` part: `∑_k s_k (U_{off k} - U_{off (k-1)}) f = ∑_m t_m D_m f`, `t_m = s_{tr m + 1}`. -/
theorem sum_mdiff_BB {d : ℕ} (hd : 1 ≤ d) {f : C(Fin d → UnitAddCircle, ℂ)} (hf : IsTrigPoly f)
    (s : ℕ → ℝ) (θ : Fin d → UnitAddCircle) :
    ∑ k ∈ Finset.range d, (s k : ℂ) * mdiff (fun k (_ : Unit) => BB k f θ) k () =
      ∑ m ∈ Finset.Icc 1 (off d), ((if tr m + 1 < d then s (tr m + 1) else 0 : ℝ) : ℂ) *
        mult (symD phi (off d) m) f θ := by
  obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 := ⟨d - 1, by omega⟩
  have h0 : BB 0 f θ = 0 := by
    obtain ⟨S, a, h⟩ := trig_formula hf
    simp only [BB, off_zero, h, symU_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
  have hstep : ∀ k < q, BB (k + 1) f θ - BB k f θ =
      ∑ m ∈ Ik k, mult (symD phi (off (q + 1)) m) f θ := by
    intro k hk
    obtain ⟨S, a, hform⟩ := trig_formula hf
    simp only [BB, hform]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h := sum_symD_Ik (d := q + 1) (Nat.lt_succ_of_lt hk) y
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, h]
    push_cast
    ring
  rw [Finset.sum_range_succ', ← sum_Ik, Finset.sum_range_succ]
  simp only [mdiff, h0, mul_zero, add_zero]
  have hlast : ∑ m ∈ Ik q, ((if tr m + 1 < q + 1 then s (tr m + 1) else 0 : ℝ) : ℂ) *
      mult (symD phi (off (q + 1)) m) f θ = 0 :=
    Finset.sum_eq_zero fun m hm => by
      rw [tr_of_mem hm, ite_eq_right (lt_irrefl _), Complex.ofReal_zero, zero_mul]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [hstep k hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [tr_of_mem hm, ite_eq_left (by omega)]

/-- **Signed block sums**: `‖∑_k s_k f_k‖_p ≤ C_p ‖f‖_p` for `|s_k| ≤ 1`, where
`f_k = AA k f - AA (k-1) f`, `f_0 = AA 0 f`. -/
theorem blocks_signed {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {d : ℕ}, 1 ≤ d → ∀ f : C(Fin d → UnitAddCircle, ℂ), IsTrigPoly f → ∀ s : ℕ → ℝ,
      (∀ k, |s k| ≤ 1) → nrm p.toReal (haarN d)
        (fun θ => ‖∑ k ∈ Finset.range d, (s k : ℂ) *
          mdiff (fun k (_ : Unit) => AA k f θ) k ()‖ₑ) ≤
            C * nrm p.toReal (haarN d) fun θ => ‖f θ‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨Λ, hΛ, hsign⟩ := sign_bound hp1 hp
  obtain ⟨b, hb1, hb⟩ := exists_sqBound hp1 hp
  refine ⟨2 * Λ + ENNReal.ofReal b * ENNReal.ofReal b, by finiteness, fun {d} hd f hf s hs => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 := ⟨d - 1, by omega⟩
  -- coefficients after Abel summation, divided by 2
  let s' : ℕ → ℝ := fun k => (s k - if k < q then s (k + 1) else 0) / 2
  have hs' : ∀ k, |s' k| ≤ 1 := by
    intro k
    have h1 := abs_le.mp (hs k)
    have h2 := abs_le.mp (hs (k + 1))
    simp only [s']
    rw [abs_le]
    split_ifs <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  let t : ℕ → ℝ := fun m => if tr m + 1 < q + 1 then s (tr m + 1) else 0
  have ht : ∀ m, |t m| ≤ 1 := by
    intro m
    simp only [t]
    split_ifs
    · exact hs _
    · rw [abs_zero]
      exact zero_le_one
  have hid : ∀ θ, ∑ k ∈ Finset.range (q + 1), (s k : ℂ) *
      mdiff (fun k (_ : Unit) => AA k f θ) k () =
      2 * ∑ k ∈ Finset.range (q + 1), (s' k : ℂ) * (AA k f θ - BB k f θ) +
        ∑ m ∈ Finset.Icc 1 (off (q + 1)), (t m : ℂ) * mult (symD phi (off (q + 1)) m) f θ := by
    intro θ
    have e : ∀ k, (s k : ℂ) - (if k < q then (s (k + 1) : ℂ) else 0) = 2 * (s' k : ℂ) := by
      intro k
      simp only [s']
      split_ifs <;> push_cast <;> ring
    rw [← sum_mdiff_BB hd hf s θ, abel_sum (fun k => (s k : ℂ)), abel_sum (fun k => (s k : ℂ)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e]
    ring
  have hB := (scales_phi (d := q + 1)).signed_D_le hp1 hp hb hf t ht
  have hc : Continuous fun θ =>
      ∑ m ∈ Finset.Icc 1 (off (q + 1)), (t m : ℂ) * mult (symD phi (off (q + 1)) m) f θ :=
    continuous_finsetSum _ fun m _ => continuous_const.mul (mult _ f).continuous
  have hc' : Continuous fun θ =>
      ∑ k ∈ Finset.range (q + 1), (s' k : ℂ) * (AA k f θ - BB k f θ) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul
      ((AA k f).continuous.sub (BB k f).continuous)
  rw [eLpNorm_eq_nrm hp0 hp.ne hc.aestronglyMeasurable,
    eLpNorm_eq_nrm hp0 hp.ne f.continuous.aestronglyMeasurable] at hB
  have h2 : ‖(2 : ℂ)‖ₑ = 2 := by
    rw [← ofReal_norm]
    norm_num
  calc _ ≤ nrm p.toReal (haarN (q + 1)) (fun θ =>
        2 * ‖∑ k ∈ Finset.range (q + 1), (s' k : ℂ) * (AA k f θ - BB k f θ)‖ₑ +
          ‖∑ m ∈ Finset.Icc 1 (off (q + 1)), (t m : ℂ) *
            mult (symD phi (off (q + 1)) m) f θ‖ₑ) :=
        nrm_mono hP0.le (.of_forall fun θ => by
          rw [hid]
          refine (eNorm_add_le _ _).trans ?_
          rw [eNorm_mul, h2])
    _ ≤ _ := nrm_add_le hP1 (hc'.measurable.eNorm.const_mul _).aemeasurable
        hc.measurable.eNorm.aemeasurable
    _ ≤ 2 * (Λ * nrm p.toReal (haarN (q + 1)) fun θ => ‖f θ‖ₑ) + ENNReal.ofReal b *
          (ENNReal.ofReal b * nrm p.toReal (haarN (q + 1)) fun θ => ‖f θ‖ₑ) := by
        rw [nrm_const_mul hP0 _ hc'.measurable.eNorm.aemeasurable]
        exact add_le_add (mul_le_mul' le_rfl (hsign hd f hf s' hs')) hB
    _ = _ := by ring

/-- **Block ends** (7.1): `‖max_{k<d} |T_{F_{k+1}} f|‖_p ≤ C_p ‖f‖_p`. -/
theorem endpoints_max {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p < ∞) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {d : ℕ}, 1 ≤ d → ∀ f : C(Fin d → UnitAddCircle, ℂ), IsTrigPoly f →
      nrm p.toReal (haarN d) (fun θ => ⨆ k : Fin d, ‖AA k f θ‖ₑ) ≤
        C * nrm p.toReal (haarN d) fun θ => ‖f θ‖ₑ := by
  have hP1 : 1 ≤ p.toReal := (Burkholder.one_lt_toReal hp1 hp.ne).le
  have hP0 : 0 < p.toReal := by linarith
  obtain ⟨Λ, hΛ, hsign⟩ := sign_bound hp1 hp
  refine ⟨Λ + ENNReal.ofReal (p.toReal / (p.toReal - 1)), by finiteness, fun {d} hd f hf => ?_⟩
  have hDc : ∀ k, Continuous fun θ => AA k f θ - BB k f θ := fun k =>
    (AA k f).continuous.sub (BB k f).continuous
  have h1 : nrm p.toReal (haarN d) (fun θ => ⨆ k : Fin d, ‖AA k f θ - BB k f θ‖ₑ) ≤
      Λ * nrm p.toReal (haarN d) fun θ => ‖f θ‖ₑ := by
    have hWm : Measurable fun θ => ⨆ k : Fin d, ‖AA k f θ - BB k f θ‖ₑ :=
      .iSup fun k => (hDc k).measurable.eNorm
    let G : (Fin d → Bool) → (Fin d → UnitAddCircle) → ℝ≥0∞ := fun ε θ =>
      ‖∑ j : Fin d, (sg (ε j) : ℂ) * (AA j f θ - BB j f θ)‖ₑ
    have hGm : ∀ ε, Measurable (G ε) := fun ε => by
      have hc : Continuous fun θ => ∑ j : Fin d, (sg (ε j) : ℂ) * (AA j f θ - BB j f θ) :=
        continuous_finsetSum _ fun j _ => continuous_const.mul (hDc j)
      exact hc.measurable.eNorm
    refine nrm_le_of_avg_signs hP1 hWm (G := G) hGm (fun θ => ?_) fun ε => ?_
    · rw [ENNReal.mul_iSup]
      exact iSup_le fun k => norm_le_avg_signs (fun j : Fin d => AA j f θ - BB j f θ) k
    · let s : ℕ → ℝ := fun k => if h : k < d then sg (ε ⟨k, h⟩) else 0
      have hs : ∀ k, |s k| ≤ 1 := fun k => by
        simp only [s]
        split_ifs
        · rw [abs_sg]
        · rw [abs_zero]
          exact zero_le_one
      have h2 := hsign hd f hf s hs
      simp only [← Fin.sum_univ_eq_sum_range fun k => (s k : ℂ) * (AA k f _ - BB k f _)] at h2
      simpa only [s, Fin.is_lt, dite_true, Fin.eta] using h2
  have h2 := (scales_phi (d := d)).max_U_le hp1 hp hf
  have hm1 : Measurable fun θ => ⨆ k : Fin d, ‖AA k f θ - BB k f θ‖ₑ :=
    .iSup fun k => (hDc k).measurable.eNorm
  have hm2 : Measurable fun θ => ⨆ m : Fin (off d + 1), ‖mult (symU phi (off d) m) f θ‖ₑ :=
    .iSup fun m => (mult (symU phi (off d) m) f).continuous.measurable.eNorm
  calc _ ≤ nrm p.toReal (haarN d) (fun θ => (⨆ k : Fin d, ‖AA k f θ - BB k f θ‖ₑ) +
        ⨆ m : Fin (off d + 1), ‖mult (symU phi (off d) m) f θ‖ₑ) := by
        refine nrm_mono hP0.le (.of_forall fun θ => iSup_le fun k => ?_)
        have e : AA k f θ = (AA k f θ - BB k f θ) + BB k f θ := by ring
        rw [e]
        refine (eNorm_add_le _ _).trans (add_le_add
          (le_iSup (fun k : Fin d => ‖AA k f θ - BB k f θ‖ₑ) k) ?_)
        exact le_iSup (fun m : Fin (off d + 1) => ‖mult (symU phi (off d) m) f θ‖ₑ)
          ⟨off k, Nat.lt_succ_of_le (off_strictMono.monotone k.isLt.le)⟩
    _ ≤ _ := nrm_add_le hP1 hm1.aemeasurable hm2.aemeasurable
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by rw [add_mul]

end TorusMaximal
