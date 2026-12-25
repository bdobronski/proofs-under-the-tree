import CharacterBasis.Shells
import CharacterBasis.MarcinkiewiczZygmund
import CharacterBasis.AssumptionsAtTwo

/-!
# The main estimate

Proposition 5.1 of the paper: statement `Proposition_5_1`, proof `proposition_5_1`. The classical
inequalities enter through their constants `ρ`, `c`, `A`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-! ## Proposition 5.1 (`prop:main`): the statement and steps 1–3 without norm estimates

In this section Proposition 5.1 is STATED (`Proposition_5_1`); the proof is in the
section `MainProof`. Proved here are the parts that do not need the three classical inequalities:
* step 1: recentring and formula (5.1) for `H_m - ĉ_m`;
* step 2: a single filtration `σ(θ_i, …, θ_n)` for all `m`, conditional expectations
  and martingale differences as multipliers;
* step 3 without estimates: each wall is a modulation of the single operator `P_0`, i.e. the
  decomposition into four terms `P_w`.

Coordinates are numbered from `0`, so `i` of the paper is `i + 1` here. -/

section MainEstimate

/-- The constant `v_p = 4 ρ_p b_p²` of Proposition 5.1, where `b_p = bBG p c A`. -/
def vMain (p : ℝ≥0∞) (ρ c A : ℝ) : ℝ := 4 * ρ * bBG p c A ^ 2

/-- **Proposition 5.1** (`prop:main`), the STATEMENT only. The constants `ρ`, `c`, `A` are those
of the three classical inequalities. For trigonometric polynomials `g_1, …, g_L` on `𝕋^n`
`‖(∑_m |T_{H_m} g_m|²)^{1/2}‖_p ≤ v_p ‖(∑_m |g_m|²)^{1/2}‖_p`, `v_p = 4 ρ b²`.
`T_{H_m}` is `mult (ind (D.H m))`, acting on trigonometric polynomials. -/
def Proposition_5_1 : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ → ∀ ρ c A : ℝ,
    RieszBound p ρ → BurkholderBound.{0} p c → KhintchineBound.{0} p A →
    ∀ (n N : ℕ), 1 ≤ n → 1 ≤ N → ∀ (D : Construction n N)
      (g : ℕ → C(Fin n → UnitAddCircle, ℂ)), (∀ m ∈ Finset.Icc 1 D.L, IsTrigPoly (g m)) →
      eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (ind (D.H m)) (g m) θ‖ ^ 2)) p
          (haarN n) ≤
        ENNReal.ofReal (vMain p ρ c A) *
          eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) p (haarN n)

/-! ### Calculus of multipliers on trigonometric polynomials -/

theorem IsTrigPoly.mult {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f)
    (σ : (Fin n → ℤ) → ℝ) : IsTrigPoly (mult σ f) := by
  obtain ⟨S, a, rfl⟩ := hf
  exact ⟨S, fun y => (σ y : ℂ) * a y, mult_sum σ S a⟩

theorem IsTrigPoly.charN_mul {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f)
    (w : Fin n → ℤ) : IsTrigPoly (charN (-w) * f) := by
  obtain ⟨S, a, rfl⟩ := hf
  exact ⟨_, _, charN_mul_sum w S a⟩

/-- The composition of multipliers has as its symbol the product of the symbols. -/
theorem mult_mult {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f)
    (σ τ : (Fin n → ℤ) → ℝ) : mult σ (mult τ f) = mult (fun y => σ y * τ y) f := by
  obtain ⟨S, a, rfl⟩ := hf
  rw [mult_sum τ S a, mult_sum σ S fun y => (τ y : ℂ) * a y, mult_sum _ S a]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  rw [mul_assoc]

/-- `mult σ f` depends only on the values of `σ` on the spectrum of `f`. -/
theorem mult_congr {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} {σ τ : (Fin n → ℤ) → ℝ}
    (h : ∀ y, fhat f y ≠ 0 → σ y = τ y) : mult σ f = mult τ f := by
  refine finsum_congr fun y => ?_
  by_cases hy : fhat f y = 0
  · have hy' : ∫ x, f x * conj (charN y x) ∂haarN n = 0 := hy
    rw [hy', mul_zero, mul_zero]
  · rw [h y hy]

/-- The spectrum of `mult σ f`. -/
theorem fhat_mult {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f)
    (σ : (Fin n → ℤ) → ℝ) (y : Fin n → ℤ) : fhat (mult σ f) y = (σ y : ℂ) * fhat f y := by
  obtain ⟨S, a, rfl⟩ := hf
  rw [mult_sum σ S a, fhat_sum S (fun y => (σ y : ℂ) * a y), fhat_sum]
  split_ifs
  · rfl
  · rw [mul_zero]

/-- The multiplier with symbol `1` is the identity. -/
theorem mult_one {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) :
    mult (fun _ => 1) f = f := by
  obtain ⟨S, a, rfl⟩ := hf
  rw [mult_sum _ S a]
  simp only [Complex.ofReal_one, one_mul]

/-- `P_w` of Lemma 2.3 as a `mult`. -/
theorem lexProj_eq_mult {n : ℕ} (w : Fin n → ℤ) (f : C(Fin n → UnitAddCircle, ℂ)) :
    lexProj w f = mult (fun y => if toLex y ≥ toLex w then 1 else 0) f := by
  refine finsum_congr fun y => ?_
  by_cases h : toLex y ≥ toLex w
  · simp only [h, ite_true, Complex.ofReal_one, one_mul]
    rfl
  · simp only [h, ite_false, Complex.ofReal_zero, zero_mul]

/-- Shift of the symbol: `T_σ g = χ_w T_{σ(· + w)} (χ_{-w} g)`. -/
theorem mult_eq_charN_mul {n : ℕ} (w : Fin n → ℤ) (σ : (Fin n → ℤ) → ℝ)
    {g : C(Fin n → UnitAddCircle, ℂ)} (hg : IsTrigPoly g) :
    mult σ g =
      charN w * mult (fun y => σ (y + w)) (charN (-w) * g : C(Fin n → UnitAddCircle, ℂ)) := by
  obtain ⟨S, a, rfl⟩ := hg
  rw [charN_mul_sum, mult_sum, mult_sum, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_add_cancel]
  rw [mul_smul_comm, ← charN_add, add_sub_cancel]

/-! ### Step 1: recentring -/

/-- The set `{y ≠ 0 : i(y) = i}`: the first nonzero coordinate of `y` is `y_i`. -/
def firstAt {n : ℕ} (i : Fin n) : Set (Fin n → ℤ) := {y | (∀ l < i, y l = 0) ∧ y i ≠ 0}

/-- Every `y ≠ 0` belongs to exactly one `firstAt i`. -/
theorem existsUnique_firstAt {n : ℕ} {y : Fin n → ℤ} (hy : y ≠ 0) : ∃! i, y ∈ firstAt i := by
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | y i ≠ 0} (Function.ne_iff.mp hy)
  refine ⟨i, ⟨fun j hj => not_not.mp fun h => hmin j h hj, hi⟩, fun j hj => ?_⟩
  rcases lt_trichotomy j i with h | h | h
  · exact absurd (not_not.mp fun h' => hmin j h' h) hj.2
  · exact h
  · exact absurd (hj.1 i h) hi

namespace Construction

variable {n N : ℕ} (D : Construction n N)

/-- `ĉ_m ∈ ℤ^n`: the sequence `c_m` padded with zeros. -/
def cHat (m : ℕ) : Fin n → ℤ := fun l => ((D.c m)[(l : ℕ)]?).getD 0

/-- The set `H_m - ĉ_m`. -/
def Hc (m : ℕ) : Set (Fin n → ℤ) := {y | y + D.cHat m ∈ D.H m}

/-- The sets `J^m_i` from the formula after (5.1); `c = c_m` has length `k`:
`[-M_{c_{<i}} - c_i, -1]` for `i ≤ k`, `[-r_m, r_m] \ {0}` for `i = k + 1`, `ℤ \ {0}` for
`i > k + 1` (here `i` is numbered from `0`). -/
def JSet (m : ℕ) (i : Fin n) : Set ℤ :=
  if h : (i : ℕ) < (D.c m).length then
    Set.Icc (-(D.M ((D.c m).take i) : ℤ) - (D.c m)[(i : ℕ)]) (-1)
  else if (i : ℕ) = (D.c m).length then {a | |a| ≤ D.r m ∧ a ≠ 0} else {a | a ≠ 0}

/-- `|h_m| = |g_m|` for `h_m = χ_{-ĉ_m} g_m`. -/
theorem norm_recenter (m : ℕ) (g : C(Fin n → UnitAddCircle, ℂ)) (θ : Fin n → UnitAddCircle) :
    ‖(charN (-D.cHat m) * g) θ‖ = ‖g θ‖ := by
  rw [mul_apply, norm_mul, norm_charN_apply, one_mul]

/-- `|T_{H_m} g_m| = |T_{H_m - ĉ_m} h_m|` for `h_m = χ_{-ĉ_m} g_m`. -/
theorem norm_mult_H_eq (m : ℕ) {g : C(Fin n → UnitAddCircle, ℂ)} (hg : IsTrigPoly g)
    (θ : Fin n → UnitAddCircle) :
    ‖mult (ind (D.H m)) g θ‖ =
      ‖mult (ind (D.Hc m)) (charN (-D.cHat m) * g : C(Fin n → UnitAddCircle, ℂ)) θ‖ := by
  rw [mult_eq_charN_mul (D.cHat m) (ind (D.H m)) hg, mul_apply, norm_mul, norm_charN_apply, one_mul]
  rfl

private lemma pre_eq_take_iff (m : ℕ) (y : Fin n → ℤ) {i : ℕ} (hi : i ≤ (D.c m).length)
    (hin : i ≤ n) :
    pre (y + D.cHat m) i = (D.c m).take i ↔ ∀ l : Fin n, (l : ℕ) < i → y l = 0 := by
  constructor
  · intro h l hl
    have h2 := congrArg (fun t : List ℤ => t[(l : ℕ)]?) h
    have hlk : (l : ℕ) < (D.c m).length := hl.trans_le hi
    simp only [Construction.getElem?_pre _ hl l.isLt, List.getElem?_take, hl, ite_true,
      List.getElem?_eq_getElem hlk, Option.some_inj, Pi.add_apply, cHat, Option.getD_some] at h2
    linarith
  · intro h
    refine List.ext_getElem? fun l => ?_
    rcases Nat.lt_or_ge l i with hl | hl
    · have hlk : l < (D.c m).length := hl.trans_le hi
      have h0 := h ⟨l, hl.trans_le hin⟩ hl
      simp only [Construction.getElem?_pre _ hl (hl.trans_le hin), List.getElem?_take, hl, ite_true,
        List.getElem?_eq_getElem hlk, Pi.add_apply, cHat, Option.getD_some, h0, zero_add]
    · rw [List.getElem?_eq_none (by rw [Construction.length_pre _ hin]; exact hl),
        List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-- **Formula (5.1)**: `H_m - ĉ_m = {0} ∪ {y ≠ 0 : y_{i(y)} ∈ J^m_{i(y)}}` for `1 ≤ m ≤ L`. -/
theorem Hc_eq (hn : 1 ≤ n) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L) :
    D.Hc m = {0} ∪ {y | ∃ i, y ∈ firstAt i ∧ y i ∈ D.JSet m i} := by
  have hk : (D.c m).length < n := (Construction.isNode_spec hn (D.enum.mapsTo ⟨h1, hL⟩)).1
  have hr : D.r m = D.M (D.c m) := by simp [r, Nat.one_le_iff_ne_zero.mp h1]
  have hck : ∀ h : (D.c m).length < n, D.cHat m ⟨(D.c m).length, h⟩ = 0 := by
    intro h
    simp only [cHat, List.getElem?_eq_none le_rfl, Option.getD_none]
  have hci : ∀ (i : ℕ) (hi : i < (D.c m).length) (hin : i < n),
      D.cHat m ⟨i, hin⟩ = (D.c m)[i] := by
    intro i hi hin
    simp only [cHat, List.getElem?_eq_getElem hi, Option.getD_some]
  have hfull : pre (0 : Fin n → ℤ) 0 = [] := by simp [pre]
  ext y
  constructor
  · rintro (⟨i, hi, hin, hpre, hlow, hup⟩ | ⟨hpre, hk', hle⟩)
    · right
      have h0 := (D.pre_eq_take_iff m y hi.le hin.le).mp hpre
      rw [Pi.add_apply, hci i hi hin] at hlow hup
      refine ⟨⟨i, hin⟩, ⟨fun l hl => h0 l hl, by omega⟩, ?_⟩
      rw [JSet, dite_eq_left hi]
      exact ⟨by linarith, by omega⟩
    · have hpre' : pre (y + D.cHat m) (D.c m).length = (D.c m).take (D.c m).length := by
        rw [hpre, List.take_length]
      have h0 := (D.pre_eq_take_iff m y le_rfl hk.le).mp hpre'
      rw [Pi.add_apply, hck hk', add_zero] at hle
      by_cases hy : y = 0
      · exact .inl hy
      right
      obtain ⟨i, hi, -⟩ := existsUnique_firstAt hy
      have hik : ¬ (i : ℕ) < (D.c m).length := fun h => hi.2 (h0 i h)
      refine ⟨i, hi, ?_⟩
      rw [JSet, dite_eq_right hik]
      split_ifs with h
      · have hi' : i = ⟨(D.c m).length, hk'⟩ := Fin.ext h
        exact ⟨by rw [hi']; exact hle, hi.2⟩
      · exact hi.2
  · rintro (hy | ⟨i, hi, hJ⟩)
    · have hy : y = 0 := hy
      refine .inr ⟨?_, hk, ?_⟩
      · have h := (D.pre_eq_take_iff m y le_rfl hk.le).mpr fun l _ => by rw [hy]; rfl
        rwa [List.take_length] at h
      · rw [Pi.add_apply, hck hk, hy, hr]
        simp
    · rw [JSet] at hJ
      split_ifs at hJ with h1' h2'
      · refine .inl ⟨i, h1', i.isLt, ?_, ?_, ?_⟩
        · exact (D.pre_eq_take_iff m y h1'.le i.isLt.le).mpr fun l hl => hi.1 l hl
        · rw [Pi.add_apply, hci i h1' i.isLt]
          have := hJ.1
          simp only [Fin.eta]
          linarith
        · rw [Pi.add_apply, hci i h1' i.isLt]
          have := hJ.2
          simp only [Fin.eta]
          linarith
      all_goals
        refine .inr ⟨?_, hk, ?_⟩
        · have h := (D.pre_eq_take_iff m y le_rfl hk.le).mpr fun l hl =>
            hi.1 l (Fin.lt_def.mpr (by omega))
          rwa [List.take_length] at h
        · rw [Pi.add_apply, hck hk, add_zero]
          first
          | (have hi' : i = ⟨(D.c m).length, hk⟩ := Fin.ext h2'
             rw [← hi']; exact hJ.1)
          | (rw [hi.1 ⟨(D.c m).length, hk⟩ (Fin.lt_def.mpr (by simp only; omega)), hr]
             simp)

end Construction

/-! ### Step 2: a single filtration for all `m` -/

/-- The projection `θ ↦ (θ_l)_l` onto the coordinates `l` (from `0`) with `n ≤ l + j`, i.e. onto
the last `j` coordinates. -/
def tailMap (n j : ℕ) (θ : Fin n → UnitAddCircle) :
    {l : Fin n // n ≤ (l : ℕ) + j} → UnitAddCircle :=
  fun l => θ l

private lemma measurable_tailMap (n j : ℕ) : Measurable (tailMap n j) :=
  Measurable.of_eval fun l => measurable_pi_apply (l : Fin n)

/-- The filtration of step 2: `ℱ_j = σ(last j coordinates of θ)`. In the notation of the paper
`ℱ_{n-i+1} = σ(θ_i, …, θ_n)`; it increases with `j`, i.e. as `i` decreases. `ℱ_0` is trivial and
`ℱ_n` consists of all coordinates. The filtration does not depend on `m`. -/
def tailFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin n → UnitAddCircle)) where
  seq j := MeasurableSpace.comap (tailMap n j) inferInstance
  mono' := by
    rintro i j hij _ ⟨B, hB, rfl⟩
    have hr : Measurable fun (u : {l : Fin n // n ≤ (l : ℕ) + j} → UnitAddCircle)
        (l : {l : Fin n // n ≤ (l : ℕ) + i}) => u ⟨l, l.property.trans (by omega)⟩ :=
      Measurable.of_eval fun l => measurable_pi_apply _
    exact ⟨_, hr hB, rfl⟩
  le' j := (measurable_tailMap n j).comap_le

/-- The symbol of the conditional expectation with respect to `ℱ_j`:
`𝟏{y_l = 0 for l < n - j}`. -/
def tailSym (n j : ℕ) : (Fin n → ℤ) → ℝ := ind {y | ∀ l : Fin n, (l : ℕ) + j < n → y l = 0}

section CondExp

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma tailSym_of (j : ℕ) {y : Fin n → ℤ} (h : ∀ l : Fin n, (l : ℕ) + j < n → y l = 0) :
    tailSym n j y = 1 := by
  simp only [tailSym, ind, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  exact ite_eq_left h

private lemma tailSym_of_not (j : ℕ) {y : Fin n → ℤ}
    (h : ¬ ∀ l : Fin n, (l : ℕ) + j < n → y l = 0) : tailSym n j y = 0 := by
  simp only [tailSym, ind, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  exact ite_eq_right h

private lemma continuous_charN_smul (y : Fin n → ℤ) (a : E) :
    Continuous fun θ => charN y θ • a := (charN y).continuous.smul continuous_const

omit [NormedSpace ℂ E] in
lemma integrable_of_continuous {f : (Fin n → UnitAddCircle) → E} (hf : Continuous f) :
    Integrable f (haarN n) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- If `y_l ≠ 0` for some coordinate outside the last `j`, then `E[χ_y | ℱ_j] = 0`: a translation
in this coordinate preserves the measure and the sets of `ℱ_j`, and changes the sign of `χ_y`. -/
private lemma condExp_charN_zero [CompleteSpace E] {y : Fin n → ℤ} {j : ℕ} {l : Fin n}
    (hl : (l : ℕ) + j < n) (hy : y l ≠ 0) (a : E) :
    (haarN n)[fun θ => charN y θ • a | tailFiltration n j] =ᵐ[haarN n] 0 := by
  have hinv : (haarN n).IsAddRightInvariant := by unfold haarN; infer_instance
  have hf : Integrable (fun θ => charN y θ • a) (haarN n) :=
    integrable_of_continuous (continuous_charN_smul y a)
  -- translation by `t` in the `l`-th coordinate, `e^{2πi y_l t} = -1`
  obtain ⟨t, ht⟩ : ∃ t : UnitAddCircle, AddCircle.fourier (y l) t = -1 := by
    refine ⟨((1 / 2 / (y l) : ℝ) : UnitAddCircle), ?_⟩
    have h := AddCircle.fourier_add_half_inv_index (T := 1) hy one_pos 0
    rwa [zero_add, AddCircle.fourier_eval_zero] at h
  obtain ⟨g, hg⟩ : ∃ g : Fin n → UnitAddCircle,
      g = fun l' => (Pi.single l 1 : Fin n → ℤ) l' • t := ⟨_, rfl⟩
  have hshift : ∀ θ, charN y (θ + g) = -charN y θ := by
    intro θ
    have h := charN_line y (Pi.single l 1) θ t
    have e : ∑ l', y l' * (Pi.single l 1 : Fin n → ℤ) l' = y l := by
      simp [Pi.single_apply]
    rw [e, ht, mul_neg, mul_one] at h
    rw [hg]
    exact h
  have hzero : ∀ s, MeasurableSet[tailFiltration n j] s →
      ∫ θ in s, charN y θ • a ∂haarN n = 0 := by
    rintro _ ⟨B, hB, rfl⟩
    have hs : MeasurableSet (tailMap n j ⁻¹' B) := measurable_tailMap n j hB
    have hmem : ∀ θ, θ + g ∈ tailMap n j ⁻¹' B ↔ θ ∈ tailMap n j ⁻¹' B := by
      intro θ
      have e : tailMap n j (θ + g) = tailMap n j θ := by
        funext l'
        have hne : (l' : Fin n) ≠ l := by
          intro h
          have := l'.property
          rw [h] at this
          omega
        simp only [tailMap, Pi.add_apply, hg, Pi.single_eq_of_ne hne, zero_smul, add_zero]
      rw [Set.mem_preimage, Set.mem_preimage, e]
    rw [← integral_indicator hs]
    have h1 := integral_add_right_eq_self (μ := haarN n)
      ((tailMap n j ⁻¹' B).indicator fun θ => charN y θ • a) g
    have h2 : ∀ θ, (tailMap n j ⁻¹' B).indicator (fun θ => charN y θ • a) (θ + g) =
        -(tailMap n j ⁻¹' B).indicator (fun θ => charN y θ • a) θ := by
      intro θ
      by_cases h : θ ∈ tailMap n j ⁻¹' B
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem θ).mpr h), hshift, neg_smul]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((hmem θ).mp h'),
          neg_zero]
    simp only [h2, integral_neg] at h1
    have h3 := neg_eq_iff_add_eq_zero.mp h1
    rw [← two_smul ℂ] at h3
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((tailFiltration n).le j) hf
    (fun s _ _ => (integrable_zero _ _ _).integrableOn) (fun s hs _ => ?_)
    aestronglyMeasurable_zero).symm
  rw [hzero s hs]
  simp

/-- If `y` lives on the last `j` coordinates, then `χ_y` is `ℱ_j`-measurable. -/
private lemma stronglyMeasurable_charN_smul {y : Fin n → ℤ} {j : ℕ}
    (h : ∀ l : Fin n, (l : ℕ) + j < n → y l = 0) (a : E) :
    StronglyMeasurable[tailFiltration n j] fun θ => charN y θ • a := by
  classical
  have hc : Continuous fun u : {l : Fin n // n ≤ (l : ℕ) + j} → UnitAddCircle =>
      (∏ l : {l : Fin n // n ≤ (l : ℕ) + j}, AddCircle.fourier (y l) (u l)) • a := by fun_prop
  have e : (fun θ => charN y θ • a) =
      (fun u : {l : Fin n // n ≤ (l : ℕ) + j} → UnitAddCircle =>
        (∏ l : {l : Fin n // n ≤ (l : ℕ) + j}, AddCircle.fourier (y l) (u l)) • a) ∘
        tailMap n j := by
    funext θ
    simp only [Function.comp, tailMap, charN, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    congr 1
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun l : Fin n => n ≤ (l : ℕ) + j)
      fun l => AddCircle.fourier (y l) (θ l)]
    have h1 : ∏ l : {l : Fin n // ¬ n ≤ (l : ℕ) + j}, AddCircle.fourier (y l) (θ l) = 1 :=
      Finset.prod_eq_one fun l _ => by rw [h l (not_le.mp l.property), AddCircle.fourier_zero]
    rw [h1, mul_one]
  rw [e]
  exact hc.stronglyMeasurable.comp_measurable (comap_measurable _)

/-- `E[χ_y a | ℱ_j] = 𝟏{y_l = 0 for l < n - j} χ_y a`. -/
private lemma condExp_charN_smul [CompleteSpace E] (y : Fin n → ℤ) (j : ℕ) (a : E) :
    (haarN n)[fun θ => charN y θ • a | tailFiltration n j] =ᵐ[haarN n]
      fun θ => (tailSym n j y : ℂ) • charN y θ • a := by
  by_cases h : ∀ l : Fin n, (l : ℕ) + j < n → y l = 0
  · rw [tailSym_of j h, condExp_of_stronglyMeasurable ((tailFiltration n).le j)
      (stronglyMeasurable_charN_smul h a) (integrable_of_continuous (continuous_charN_smul y a))]
    exact .of_forall fun θ => by simp only [Complex.ofReal_one, one_smul]
  · have h0 := tailSym_of_not j h
    push Not at h
    obtain ⟨l, hl, hy⟩ := h
    filter_upwards [condExp_charN_zero hl hy a] with θ hθ
    rw [hθ, h0, Complex.ofReal_zero, zero_smul, Pi.zero_apply]

private lemma tailSym_mul {i j : ℕ} (hij : i ≤ j) (y : Fin n → ℤ) :
    tailSym n i y * tailSym n j y = tailSym n i y := by
  by_cases h : ∀ l : Fin n, (l : ℕ) + i < n → y l = 0
  · rw [tailSym_of i h, tailSym_of j fun l hl => h l (by omega), one_mul]
  · rw [tailSym_of_not i h, zero_mul]

/-- The sum `∑_{y ∈ S} 𝟏{…} χ_y A_y` with vector coefficients: a term of the martingale. -/
private def vproc (S : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → E) (j : ℕ) :
    (Fin n → UnitAddCircle) → E := fun θ => ∑ y ∈ S, (tailSym n j y : ℂ) • charN y θ • A y

private lemma continuous_vproc (S : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → E) (j : ℕ) :
    Continuous (vproc S A j) :=
  continuous_finsetSum _ fun y _ => (continuous_charN_smul y (A y)).const_smul _

private lemma stronglyMeasurable_vproc (S : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → E) (j : ℕ) :
    StronglyMeasurable[tailFiltration n j] (vproc S A j) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun y _ => ?_
  by_cases h : ∀ l : Fin n, (l : ℕ) + j < n → y l = 0
  · exact (stronglyMeasurable_charN_smul h (A y)).const_smul _
  · simp only [tailSym_of_not j h, Complex.ofReal_zero, zero_smul]
    exact stronglyMeasurable_const

private lemma condExp_vproc [CompleteSpace E] (S : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → E)
    {i j : ℕ} (hij : i ≤ j) :
    (haarN n)[vproc S A j | tailFiltration n i] =ᵐ[haarN n] vproc S A i := by
  have e : vproc S A j = ∑ y ∈ S, fun θ => charN y θ • ((tailSym n j y : ℂ) • A y) := by
    funext θ
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun y _ => smul_comm _ _ _
  rw [e]
  refine (condExp_finsetSum (fun y _ => integrable_of_continuous (continuous_charN_smul y _))
    _).trans ?_
  have h : ∀ y ∈ S, (haarN n)[fun θ => charN y θ • ((tailSym n j y : ℂ) • A y) |
      tailFiltration n i] =ᵐ[haarN n] fun θ => (tailSym n i y : ℂ) • charN y θ • A y := by
    intro y _
    filter_upwards [condExp_charN_smul y i ((tailSym n j y : ℂ) • A y)] with θ hθ
    rw [hθ, smul_comm (charN y θ), smul_smul, ← Complex.ofReal_mul, tailSym_mul hij]
  filter_upwards [(Finset.eventually_all S).mpr h] with θ hθ
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl hθ

end CondExp

private lemma ind_apply {n : ℕ} (B : Set (Fin n → ℤ)) [DecidablePred (· ∈ B)] (y : Fin n → ℤ) :
    ind B y = if y ∈ B then 1 else 0 := by
  simp only [ind, Set.indicator_apply, Pi.one_apply]

/-- A trigonometric polynomial is a sum over any finite set containing its spectrum. -/
lemma IsTrigPoly.eq_sum {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f)
    {S : Finset (Fin n → ℤ)} (hS : ∀ y ∉ S, fhat f y = 0) : f = ∑ y ∈ S, fhat f y • charN y := by
  have h1 := mult_one hf
  have h2 : CharacterBasis.mult (fun _ => 1) f = ∑ y ∈ S, fhat f y • charN y := by
    rw [CharacterBasis.mult, finsum_eq_sum_of_support_subset (s := S)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.ofReal_one, one_mul]
      rfl
    · intro y hy
      by_contra hyS
      refine hy ?_
      have h3 : ∫ x, f x * conj (charN y x) ∂haarN n = 0 := hS y hyS
      simp only [h3, mul_zero]
      exact zero_smul ℂ _
  exact h1.symm.trans h2

/-- The spectrum of a trigonometric polynomial is finite. -/
theorem IsTrigPoly.exists_finset {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) :
    ∃ S : Finset (Fin n → ℤ), ∀ y ∉ S, fhat f y = 0 := by
  obtain ⟨S, a, rfl⟩ := hf
  exact ⟨S, fun y hy => by rw [fhat_sum, ite_eq_right hy]⟩

/-- **Step 2**: on trigonometric polynomials `E[· | ℱ_j]` is the multiplier with symbol
`𝟏{y_l = 0 for l < n - j}`. -/
theorem condExp_trigPoly {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) (j : ℕ) :
    (haarN n)[f | tailFiltration n j] =ᵐ[haarN n] mult (tailSym n j) f := by
  obtain ⟨S, hS⟩ := hf.exists_finset
  have hfS := hf.eq_sum hS
  have e : ∀ j, vproc S (fun y => fhat f y) j = mult (tailSym n j) f := by
    intro j
    conv_rhs => rw [hfS, mult_sum]
    funext θ
    simp only [vproc, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hn : mult (tailSym n (max n j)) f = f := by
    have h : tailSym n (max n j) = fun _ => 1 :=
      funext fun y => tailSym_of _ fun l hl => absurd hl (by omega)
    rw [h, mult_one hf]
  have h := condExp_vproc S (fun y => fhat f y) (le_max_right n j)
  rwa [e, e, hn] at h

/-- `d_∞` is integration over `𝕋^n`. -/
theorem mult_ind_zero {n : ℕ} (f : C(Fin n → UnitAddCircle, ℂ)) (θ : Fin n → UnitAddCircle) :
    mult (ind {0}) f θ = ∫ x, f x ∂haarN n := by
  classical
  have h0 : charN (0 : Fin n → ℤ) = 1 := UnitAddTorus.mFourier_zero
  rw [mult_eq_sum (S := {0}) fun y hy => by
    rw [ind_apply, ite_eq_right (by simpa using hy)]]
  rw [Finset.sum_singleton, ind_apply, ite_eq_left (Set.mem_singleton _), h0]
  simp

/-- The symbol of `d_i`: the difference of the symbols of conditional expectations, that is (in the
notation of the paper) `d_i = E[· | θ_i, …, θ_n] - E[· | θ_{i+1}, …, θ_n]`. -/
theorem tailSym_sub {n : ℕ} (i : Fin n) (y : Fin n → ℤ) :
    tailSym n (n - i) y - tailSym n (n - i - 1) y = ind (firstAt i) y := by
  classical
  have hi := i.isLt
  rw [ind_apply]
  by_cases h1 : ∀ l < i, y l = 0
  · rw [tailSym_of (n - i) fun l hl => h1 l (Fin.lt_def.mpr (by omega))]
    by_cases h2 : y i = 0
    · rw [tailSym_of (n - i - 1) fun l hl => ?_, ite_eq_right fun h => h.2 h2, sub_self]
      rcases lt_or_eq_of_le (show l ≤ i from Fin.le_def.mpr (by omega)) with h | h
      · exact h1 l h
      · rw [h, h2]
    · rw [tailSym_of_not (n - i - 1) fun h => h2 (h i (by omega)), ite_eq_left ⟨h1, h2⟩, sub_zero]
  · rw [tailSym_of_not (n - i) fun h => h1 fun l hl => h l (by have := Fin.lt_def.mp hl; omega),
      tailSym_of_not (n - i - 1) fun h => h1 fun l hl =>
        h l (by have := Fin.lt_def.mp hl; omega),
      ite_eq_right fun h => h1 h.1, sub_self]

/-- `d_∞ + d_n + … + d_1` is the identity (on trigonometric polynomials). -/
theorem sum_d_eq {n : ℕ} {f : C(Fin n → UnitAddCircle, ℂ)} (hf : IsTrigPoly f) :
    mult (ind {0}) f + ∑ i : Fin n, mult (ind (firstAt i)) f = f := by
  classical
  have hsym : ∀ y : Fin n → ℤ, ind {0} y + ∑ i : Fin n, ind (firstAt i) y = 1 := by
    intro y
    simp only [ind_apply]
    by_cases hy : y = 0
    · have h0 : ∀ i : Fin n, y ∉ firstAt i := fun i h => h.2 (by rw [hy]; rfl)
      simp only [h0, ite_false, Finset.sum_const_zero, add_zero]
      exact ite_eq_left hy
    · obtain ⟨i, hi, huniq⟩ := existsUnique_firstAt hy
      rw [ite_eq_right (show y ∉ ({0} : Set (Fin n → ℤ)) from hy), zero_add,
        Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (huniq j h))
          (fun h => absurd (Finset.mem_univ i) h), ite_eq_left hi]
  obtain ⟨S, a, rfl⟩ := hf
  rw [mult_sum]
  simp only [mult_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul]
  refine (add_smul _ _ (charN y)).symm.trans ?_
  rw [← Finset.sum_mul, ← add_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add, hsym,
    Complex.ofReal_one, one_mul]

section Process

variable {n : ℕ} {κ : Type*} [Fintype κ] (F : κ → C(Fin n → UnitAddCircle, ℂ))

/-- The martingale from step 2 generated by `F = (F_m)_m` with values in `ℓ²(κ)`: the `j`-th term is
`(E[F_m | ℱ_j])_m`, written via multipliers. -/
def tailProc (j : ℕ) : (Fin n → UnitAddCircle) → EuclideanSpace ℂ κ :=
  fun θ => WithLp.toLp 2 fun m => mult (tailSym n j) (F m) θ

variable {F}

private lemma exists_vproc (hF : ∀ m, IsTrigPoly (F m)) :
    ∃ (S : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → EuclideanSpace ℂ κ),
      ∀ j, tailProc F j = vproc S A j := by
  classical
  choose S hS using fun m => (hF m).exists_finset
  refine ⟨Finset.univ.biUnion S, fun y => WithLp.toLp 2 fun m => fhat (F m) y, fun j => ?_⟩
  have h : ∀ m, F m = ∑ y ∈ Finset.univ.biUnion S, fhat (F m) y • charN y := fun m =>
    (hF m).eq_sum fun y hy => hS m y fun h => hy (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, h⟩)
  funext θ
  ext m
  have h1 : mult (tailSym n j) (F m) =
      ∑ y ∈ Finset.univ.biUnion S, ((tailSym n j y : ℂ) * fhat (F m) y) • charN y := by
    conv_lhs => rw [h m, mult_sum]
  simp only [tailProc, vproc, h1, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The martingale conditions in the form needed in `square_function_finite`: measurability. -/
theorem stronglyMeasurable_tailProc (hF : ∀ m, IsTrigPoly (F m)) (j : ℕ) :
    StronglyMeasurable[tailFiltration n j] (tailProc F j) := by
  obtain ⟨S, A, h⟩ := exists_vproc hF
  rw [h]
  exact stronglyMeasurable_vproc S A j

/-- The martingale conditions in the form needed in `square_function_finite`: conditional
expectation. -/
theorem condExp_tailProc (hF : ∀ m, IsTrigPoly (F m)) {i j : ℕ} (hij : i ≤ j) :
    (haarN n)[tailProc F j | tailFiltration n i] =ᵐ[haarN n] tailProc F i := by
  obtain ⟨S, A, h⟩ := exists_vproc hF
  rw [h, h]
  exact condExp_vproc S A hij

/-- The martingale conditions in the form needed in `square_function_finite`: integrability. -/
theorem memLp_tailProc (hF : ∀ m, IsTrigPoly (F m)) (p : ℝ≥0∞) (j : ℕ) :
    MemLp (tailProc F j) p (haarN n) := by
  obtain ⟨S, A, h⟩ := exists_vproc hF
  rw [h]
  have hc := continuous_vproc S A j
  exact MemLp.of_bound hc.aestronglyMeasurable ‖(⟨_, hc⟩ : C(Fin n → UnitAddCircle, _))‖
    (.of_forall fun θ => ContinuousMap.norm_coe_le_norm ⟨_, hc⟩ θ)

omit [Fintype κ] in
/-- The last term of the martingale (index `n`) is `F`. -/
theorem tailProc_last (hF : ∀ m, IsTrigPoly (F m)) (θ : Fin n → UnitAddCircle) :
    tailProc F n θ = WithLp.toLp 2 fun m => F m θ := by
  have h : tailSym n n = fun _ => 1 :=
    funext fun y => tailSym_of _ fun l hl => absurd hl (by omega)
  simp only [tailProc, h, mult_one (hF _)]

omit [Fintype κ] in
/-- The sum of the martingale differences is `F`. -/
theorem sum_mdiff_tailProc (hF : ∀ m, IsTrigPoly (F m)) (θ : Fin n → UnitAddCircle) :
    ∑ j ∈ Finset.range (n + 1), mdiff (tailProc F) j θ = WithLp.toLp 2 fun m => F m θ := by
  rw [sum_mdiff, tailProc_last hF]

omit [Fintype κ] in
/-- The initial term of the martingale is `d_∞ F`. -/
theorem mdiff_tailProc_zero (θ : Fin n → UnitAddCircle) (m : κ) :
    mdiff (tailProc F) 0 θ m = mult (ind {0}) (F m) θ := by
  have h : tailSym n 0 = ind {0} := by
    refine congrArg ind (Set.ext fun y => ⟨fun h => funext fun l => h l (by omega), ?_⟩)
    rintro rfl l _
    rfl
  simp only [mdiff, tailProc, h]

omit [Fintype κ] in
/-- The martingale difference with index `n - i` (`i` from `0`) is `d_i F`. As `i` runs through
`0, …, n-1`, the index `n - i` runs through `n, …, 1`. -/
theorem mdiff_tailProc (hF : ∀ m, IsTrigPoly (F m)) (i : Fin n) (θ : Fin n → UnitAddCircle)
    (m : κ) : mdiff (tailProc F) (n - i) θ m = mult (ind (firstAt i)) (F m) θ := by
  obtain ⟨j, hj⟩ : ∃ j, n - (i : ℕ) = j + 1 := ⟨n - i - 1, by omega⟩
  have hsym := tailSym_sub i
  rw [hj, Nat.add_sub_cancel] at hsym
  rw [hj]
  obtain ⟨S, a, h⟩ := hF m
  simp only [mdiff, tailProc, PiLp.sub_apply]
  rw [h, mult_sum, mult_sum, mult_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, ← hsym, Complex.ofReal_sub]
  exact Finset.sum_congr rfl fun y _ => by ring

end Process

namespace Construction

variable {n N : ℕ} (D : Construction n N)

/-- `d_i F_m = Q^m_i d_i h_m` for `F_m = T_{H_m - ĉ_m} h_m`; `Q^m_i` has symbol
`𝟏{y_i ∈ J^m_i}`. -/
theorem d_mult_Hc (hn : 1 ≤ n) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L) (i : Fin n)
    {h : C(Fin n → UnitAddCircle, ℂ)} (hh : IsTrigPoly h) :
    mult (ind (firstAt i)) (mult (ind (D.Hc m)) h) =
      mult (ind {y | y i ∈ D.JSet m i}) (mult (ind (firstAt i)) h) := by
  classical
  rw [mult_mult hh, mult_mult hh]
  congr 1
  funext y
  simp only [ind_apply]
  by_cases hy : y ∈ firstAt i
  · have hy0 : y ≠ 0 := fun h0 => hy.2 (by rw [h0]; rfl)
    have hiff : y ∈ D.Hc m ↔ y ∈ {y : Fin n → ℤ | y i ∈ D.JSet m i} := by
      rw [D.Hc_eq hn h1 hL]
      constructor
      · rintro (h0 | ⟨j, hj, hJ⟩)
        · exact absurd h0 hy0
        · rwa [(existsUnique_firstAt hy0).unique hj hy] at hJ
      · exact fun hJ => .inr ⟨i, hy, hJ⟩
    simp only [hy, ite_true, one_mul, mul_one, hiff]
  · simp only [hy, ite_false, zero_mul, mul_zero]

/-- `d_∞ F_m = d_∞ h_m`, because `0 ∈ H_m - ĉ_m`. -/
theorem dInf_mult_Hc (hn : 1 ≤ n) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L)
    {h : C(Fin n → UnitAddCircle, ℂ)} (hh : IsTrigPoly h) :
    mult (ind {0}) (mult (ind (D.Hc m)) h) = mult (ind {0}) h := by
  classical
  rw [mult_mult hh]
  congr 1
  funext y
  simp only [ind_apply]
  by_cases hy : y ∈ ({0} : Set (Fin n → ℤ))
  · have : y ∈ D.Hc m := by rw [D.Hc_eq hn h1 hL]; exact .inl hy
    simp only [hy, this, ite_true, one_mul]
  · simp only [hy, ite_false, zero_mul]

end Construction

/-! ### Step 3 (without estimates): each wall is a modulation of a single operator -/

/-- `w(i, α) = (0, …, 0, α, -K, …, -K)`, with `α` in position `i`. -/
def wallVec {n : ℕ} (K : ℕ) (i : Fin n) (α : ℤ) : Fin n → ℤ :=
  fun l => if l < i then 0 else if l = i then α else -(K : ℤ)

/-- `w_* = (-K, …, -K)`. -/
def wStar (n K : ℕ) : Fin n → ℤ := fun _ => -(K : ℤ)

/-- **Formula (5.3)**: if `|y| < K` and `y_l = 0` for `l < i`, then
`y_i ≥ α ⟺ y ≥_lex w(i, α)`. -/
theorem wall_iff {n K : ℕ} {y : Fin n → ℤ} (hK : ∀ l, |y l| < (K : ℤ)) {i : Fin n}
    (h0 : ∀ l < i, y l = 0) (α : ℤ) : y i ≥ α ↔ toLex y ≥ toLex (wallVec K i α) := by
  have hlt : ∀ l < i, wallVec K i α l = 0 := fun l hl => ite_eq_left hl
  have heq : wallVec K i α i = α := by
    rw [wallVec, ite_eq_right (lt_irrefl i), ite_eq_left rfl]
  have hgt : ∀ l, i < l → wallVec K i α l = -(K : ℤ) := fun l hl => by
    rw [wallVec, ite_eq_right (not_lt_of_gt hl), ite_eq_right hl.ne']
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · have : toLex (wallVec K i α) < toLex y :=
        ⟨i, fun j hj => (hlt j hj).trans (h0 j hj).symm, by rw [Pi.toLex_apply, heq]; exact h⟩
      exact this.le
    · by_cases hi : (i : ℕ) + 1 < n
      · have hil : i < ⟨(i : ℕ) + 1, hi⟩ := Fin.lt_def.mpr (Nat.lt_succ_self _)
        have : toLex (wallVec K i α) < toLex y := by
          refine ⟨⟨(i : ℕ) + 1, hi⟩, fun j hj => ?_, ?_⟩
          · rcases lt_or_eq_of_le (show j ≤ i from
              Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hj))) with h' | h'
            · exact (hlt j h').trans (h0 j h').symm
            · rw [h']; exact heq.trans h
          · have h3 := (abs_lt.mp (hK ⟨(i : ℕ) + 1, hi⟩)).1
            rw [Pi.toLex_apply, hgt _ hil]
            exact h3
        exact this.le
      · have : wallVec K i α = y := by
          funext l
          have hli : l ≤ i := Fin.le_def.mpr (by have := l.isLt; omega)
          rcases lt_or_eq_of_le hli with h' | h'
          · rw [hlt l h', h0 l h']
          · rw [h', heq, h]
        rw [this]
  · intro h
    by_contra hlt'
    push Not at hlt'
    have : toLex y < toLex (wallVec K i α) :=
      ⟨i, fun j hj => (h0 j hj).trans (hlt j hj).symm, by
        rw [Pi.toLex_apply, Pi.toLex_apply, heq]; exact hlt'⟩
    exact absurd h (not_le_of_gt this)

/-- `y ≥_lex w_*` for `|y| < K`. -/
theorem ge_wStar {n K : ℕ} {y : Fin n → ℤ} (hK : ∀ l, |y l| < (K : ℤ)) :
    toLex y ≥ toLex (wStar n K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (wStar 0 K) y]
  · have : toLex (wStar n K) < toLex y :=
      ⟨⟨0, hn⟩, fun j hj => absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero _),
        (abs_lt.mp (hK ⟨0, hn⟩)).1⟩
    exact this.le

/-- A common `K ≥ 1` larger than all coordinates of all spectrum points of a finite family of
polynomials. -/
theorem exists_spec_bound {n : ℕ} {κ : Type*} (s : Finset κ)
    {h : κ → C(Fin n → UnitAddCircle, ℂ)} (hh : ∀ m ∈ s, IsTrigPoly (h m)) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m ∈ s, ∀ y, fhat (h m) y ≠ 0 → ∀ l, |y l| < (K : ℤ) := by
  classical
  have h1 : ∀ m : κ, ∃ S : Finset (Fin n → ℤ), m ∈ s → ∀ y ∉ S, fhat (h m) y = 0 := by
    intro m
    by_cases hm : m ∈ s
    · obtain ⟨S, hS⟩ := (hh m hm).exists_finset
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h' => absurd h' hm⟩
  choose S hS using h1
  refine ⟨(s.biUnion S).sup absMax + 1, by omega, fun m hm y hy l => ?_⟩
  have hyS : y ∈ s.biUnion S := Finset.mem_biUnion.mpr ⟨m, hm, by
    by_contra h'; exact hy (hS m hm y h')⟩
  have h2 : absMax y ≤ (s.biUnion S).sup absMax := Finset.le_sup (f := absMax) hyS
  have h3 := Construction.abs_le_absMax y l
  push_cast
  omega

/-- A combination of the operators `P_w` with a given symbol on the spectrum of `u`. -/
private lemma mult_eq_sum_lexProj {n : ℕ} {u : C(Fin n → UnitAddCircle, ℂ)} (hu : IsTrigPoly u)
    {σ : (Fin n → ℤ) → ℝ} (τ : Fin 4 → ℤ) (w : Fin 4 → Fin n → ℤ)
    (h : ∀ y, fhat u y ≠ 0 →
      σ y = ∑ s, (τ s : ℝ) * (if toLex y ≥ toLex (w s) then 1 else 0)) :
    mult σ u = ∑ s, (τ s : ℂ) • lexProj (w s) u := by
  rw [mult_congr h]
  simp only [lexProj_eq_mult]
  obtain ⟨S, a, rfl⟩ := hu
  simp only [mult_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- `d_∞ h = P_{w_*} d_∞ h`. -/
theorem dInf_eq_lexProj {n K : ℕ} (hK : 1 ≤ K) {h : C(Fin n → UnitAddCircle, ℂ)}
    (hh : IsTrigPoly h) : mult (ind {0}) h = lexProj (wStar n K) (mult (ind {0}) h) := by
  classical
  rw [lexProj_eq_mult, mult_mult hh]
  congr 1
  funext y
  simp only [ind_apply]
  by_cases hy : y ∈ ({0} : Set (Fin n → ℤ))
  · have hy' : y = 0 := hy
    have : toLex y ≥ toLex (wStar n K) := ge_wStar fun l => by
      rw [hy', Pi.zero_apply, abs_zero]
      exact_mod_cast hK
    simp only [hy, this, ite_true, one_mul]
  · simp only [hy, ite_false, mul_zero]

/-- **Step 3, decomposition of the walls**: `Q^m_i d_i h = ∑_{s=1}^4 τ^s P_{w^s} d_i h`,
`τ^s ∈ {-1, 0, 1}`. The numbers `τ^s` and the vectors `w^s` depend on `(i, m)` and on `K`, but not
on `h`; `K` is larger than the coordinates of the spectrum points of `h`. -/
theorem Construction.exists_wall_decomposition {n N : ℕ} (D : Construction n N) (K m : ℕ)
    (i : Fin n) : ∃ (τ : Fin 4 → ℤ) (w : Fin 4 → Fin n → ℤ),
      (∀ s, τ s = -1 ∨ τ s = 0 ∨ τ s = 1) ∧
      ∀ h : C(Fin n → UnitAddCircle, ℂ), IsTrigPoly h →
        (∀ y, fhat h y ≠ 0 → ∀ l, |y l| < (K : ℤ)) →
        mult (ind {y | y i ∈ D.JSet m i}) (mult (ind (firstAt i)) h) =
          ∑ s, (τ s : ℂ) • lexProj (w s) (mult (ind (firstAt i)) h) := by
  classical
  -- it suffices that the symbols agree at the points `y` with `i(y) = i`, `|y| < K`
  suffices hsuff : ∃ (τ : Fin 4 → ℤ) (w : Fin 4 → Fin n → ℤ),
      (∀ s, τ s = -1 ∨ τ s = 0 ∨ τ s = 1) ∧ ∀ y ∈ firstAt i, (∀ l, |y l| < (K : ℤ)) →
        (if y i ∈ D.JSet m i then (1 : ℝ) else 0) =
          ∑ s, (τ s : ℝ) * (if toLex y ≥ toLex (w s) then 1 else 0) by
    obtain ⟨τ, w, hτ, hw⟩ := hsuff
    refine ⟨τ, w, hτ, fun h hh hK => mult_eq_sum_lexProj (hh.mult _) τ w fun y hy => ?_⟩
    rw [fhat_mult hh, ind_apply] at hy
    have hyi : y ∈ firstAt i := by
      by_contra h'
      rw [ite_eq_right h', Complex.ofReal_zero, zero_mul] at hy
      exact hy rfl
    rw [ind_apply]
    exact hw y hyi (hK y fun h' => hy (by rw [h', mul_zero]))
  -- two walls: `𝟏{α ≤ y_i ≤ β} = 𝟏{y_i ≥ α} - 𝟏{y_i ≥ β + 1}`
  have hz : ∀ s : Fin 4, (![0, 0, 0, 0] : Fin 4 → ℤ) s = -1 ∨ (![0, 0, 0, 0] : Fin 4 → ℤ) s = 0 ∨
      (![0, 0, 0, 0] : Fin 4 → ℤ) s = 1 := by decide
  by_cases h1 : (i : ℕ) < (D.c m).length
  · obtain ⟨α, hα⟩ : ∃ α : ℤ, α = -(D.M ((D.c m).take i) : ℤ) - (D.c m)[(i : ℕ)] := ⟨_, rfl⟩
    have hJ : D.JSet m i = Set.Icc α (-1) := by rw [JSet, dite_eq_left h1, hα]
    by_cases hα0 : α ≤ 0
    · refine ⟨![1, -1, 0, 0], ![wallVec K i α, wallVec K i 0, 0, 0], by decide,
        fun y hy hK => ?_⟩
      rw [hJ, Fin.sum_univ_four]
      simp only [Matrix.cons_val, ← wall_iff hK hy.1, Set.mem_Icc]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · refine ⟨![0, 0, 0, 0], fun _ => 0, hz, fun y hy hK => ?_⟩
      rw [hJ, Fin.sum_univ_four]
      simp only [Matrix.cons_val, Set.mem_Icc]
      rw [ite_eq_right (by omega)]
      norm_num
  · by_cases h2 : (i : ℕ) = (D.c m).length
    · obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ, ρ = D.r m := ⟨_, rfl⟩
      have hJ : D.JSet m i = {a | |a| ≤ ρ ∧ a ≠ 0} := by
        rw [JSet, dite_eq_right h1, ite_eq_left h2, hρ]
      by_cases hρ0 : 0 ≤ ρ
      · refine ⟨![1, -1, 1, -1],
          ![wallVec K i (-ρ), wallVec K i 0, wallVec K i 1, wallVec K i (ρ + 1)], by decide,
          fun y hy hK => ?_⟩
        rw [hJ, Fin.sum_univ_four]
        simp only [Matrix.cons_val, ← wall_iff hK hy.1, Set.mem_ofPred_eq, abs_le]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · refine ⟨![0, 0, 0, 0], fun _ => 0, hz, fun y hy hK => ?_⟩
        rw [hJ, Fin.sum_univ_four]
        simp only [Matrix.cons_val, Set.mem_ofPred_eq, abs_le]
        rw [ite_eq_right (by omega)]
        norm_num
    · have hJ : D.JSet m i = {a | a ≠ 0} := by rw [JSet, dite_eq_right h1, ite_eq_right h2]
      refine ⟨![1, 0, 0, 0], fun _ => wStar n K, by decide, fun y hy hK => ?_⟩
      rw [hJ, Fin.sum_univ_four]
      simp only [Matrix.cons_val, ge_wStar hK, ite_true, Set.mem_ofPred_eq]
      rw [ite_eq_left hy.2]
      norm_num

end MainEstimate

/-! ## Proposition 5.1 (`prop:main`): proof

The hypotheses are `RieszBound p ρ`, `BurkholderBound p c` and `KhintchineBound p A`. The proof is
as in the paper: Lemma 2.2 is used once for `F` and once for `h`, and between them Lemma 2.1 for a
single operator `P_0`, separately for each of the four summands of the decomposition of the walls.
-/

section MainProof

private lemma eLpNorm_sqrt_congr {n : ℕ} {p : ℝ≥0∞} {α : Type*} (S : Finset α)
    {u v : α → (Fin n → UnitAddCircle) → ℂ}
    (h : ∀ a ∈ S, ∀ᵐ θ ∂haarN n, ‖u a θ‖ = ‖v a θ‖) :
    eLpNorm (fun θ => √(∑ a ∈ S, ‖u a θ‖ ^ 2)) p (haarN n) =
      eLpNorm (fun θ => √(∑ a ∈ S, ‖v a θ‖ ^ 2)) p (haarN n) := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [(Finset.eventually_all S).mpr h] with θ hθ
  exact congrArg _ (Finset.sum_congr rfl fun a ha => by rw [hθ a ha])

/-- Step 3, the estimate of one summand: Lemma 2.1 for the operator `P_0` and the family
`(χ_{-w_a} u_a)_a`, since `|P_w u| = |P_0(χ_{-w} u)|`. -/
theorem eLpNorm_lexProj_family_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {ρ : ℝ}
    (hR : RieszBound p ρ) {α : Type*} (S : Finset α) (w : α → Fin n → ℤ)
    {u : α → C(Fin n → UnitAddCircle, ℂ)} (hu : ∀ a, IsTrigPoly (u a)) :
    eLpNorm (fun θ => √(∑ a ∈ S, ‖lexProj (w a) (u a) θ‖ ^ 2)) p (haarN n) ≤
      ENNReal.ofReal ρ * eLpNorm (fun θ => √(∑ a ∈ S, ‖u a θ‖ ^ 2)) p (haarN n) := by
  obtain ⟨Q, -, hQ, hQn⟩ := exists_lexProjLp hp hR (0 : Fin n → ℤ)
  have h := marcinkiewicz_zygmund hp Q S fun a =>
    ContinuousMap.toLp p (haarN n) ℂ (charN (-w a) * u a)
  have e1 : ∀ a ∈ S, ∀ᵐ θ ∂haarN n,
      ‖Q (ContinuousMap.toLp p (haarN n) ℂ (charN (-w a) * u a)) θ‖ =
        ‖lexProj (w a) (u a) θ‖ := by
    intro a _
    rw [hQ _ ((hu a).charN_mul (w a))]
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n)
      (lexProj 0 (charN (-w a) * u a))] with θ hθ
    rw [hθ, lexProj_eq_mul_lexProj_zero (w a) (hu a), mul_apply, norm_mul, norm_charN_apply,
      one_mul]
  have e2 : ∀ a ∈ S, ∀ᵐ θ ∂haarN n,
      ‖ContinuousMap.toLp p (haarN n) ℂ (charN (-w a) * u a) θ‖ = ‖u a θ‖ := by
    intro a _
    filter_upwards [ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (haarN n)
      (charN (-w a) * u a)] with θ hθ
    rw [hθ, mul_apply, norm_mul, norm_charN_apply, one_mul]
  rw [eLpNorm_sqrt_congr S e1, eLpNorm_sqrt_congr S e2] at h
  refine h.trans (mul_le_mul' ?_ le_rfl)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hQn

private lemma isTrigPoly_zero {n : ℕ} : IsTrigPoly (0 : C(Fin n → UnitAddCircle, ℂ)) :=
  ⟨∅, 0, by simp⟩

/-- The triangle inequality in `ℓ²`: `(∑_a |∑_s z_{s,a}|²)^{1/2} ≤ ∑_s (∑_a |z_{s,a}|²)^{1/2}`. -/
private lemma sqrt_sum_norm_sum_le {α σ : Type*} (S : Finset α) (T : Finset σ) (z : σ → α → ℂ) :
    √(∑ a ∈ S, ‖∑ s ∈ T, z s a‖ ^ 2) ≤ ∑ s ∈ T, √(∑ a ∈ S, ‖z s a‖ ^ 2) := by
  have h := norm_sum_le T fun s => (WithLp.toLp 2 fun a : S => z s a : EuclideanSpace ℂ S)
  simp only [EuclideanSpace.norm_eq, WithLp.ofLp_sum, Finset.sum_apply] at h
  rw [Finset.sum_coe_sort S fun a => ‖∑ s ∈ T, z s a‖ ^ 2] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [Finset.sum_coe_sort S fun a => ‖z s a‖ ^ 2]

namespace Construction

variable {n N : ℕ} (D : Construction n N)

/-- Steps 2 and 3 together, for one index `m` and one index `j` of the martingale difference
(`j = 0` corresponds to `d_∞`, and `j = n - i` corresponds to `d_i`): the `j`-th difference of `h`
is a polynomial `u`, and the `j`-th difference of `F_m = T_{H_m - ĉ_m} h` is
`∑_{s=1}^4 τ^s P_{w^s} u`. -/
private lemma exists_step (hn : 1 ≤ n) {κ : Type*} {h : κ → C(Fin n → UnitAddCircle, ℂ)}
    (hh : ∀ a, IsTrigPoly (h a)) (μ : κ → ℕ) (hμ : ∀ a, 1 ≤ μ a ∧ μ a ≤ D.L) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ a y, fhat (h a) y ≠ 0 → ∀ l, |y l| < (K : ℤ)) (q : ℕ × κ) :
    ∃ (u : C(Fin n → UnitAddCircle, ℂ)) (τ : Fin 4 → ℤ) (w : Fin 4 → Fin n → ℤ),
      IsTrigPoly u ∧ (∀ s, τ s = -1 ∨ τ s = 0 ∨ τ s = 1) ∧ (q.1 ≤ n →
        (∀ θ, mdiff (tailProc h) q.1 θ q.2 = u θ) ∧
        ∀ θ, mdiff (tailProc fun a => mult (ind (D.Hc (μ a))) (h a)) q.1 θ q.2 =
          ∑ s, (τ s : ℂ) * lexProj (w s) u θ) := by
  obtain ⟨j, a⟩ := q
  have hF : ∀ a, IsTrigPoly (mult (ind (D.Hc (μ a))) (h a)) := fun a => (hh a).mult _
  by_cases hj : j ≤ n
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨mult (ind {0}) (h a), ![1, 0, 0, 0], fun _ => wStar n K, (hh a).mult _, by decide,
        fun _ => ⟨fun θ => mdiff_tailProc_zero θ a, fun θ => ?_⟩⟩
      rw [mdiff_tailProc_zero, D.dInf_mult_Hc hn (hμ a).1 (hμ a).2 (hh a), Fin.sum_univ_four,
        ← dInf_eq_lexProj hK1 (hh a)]
      simp
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, j = n - i := ⟨⟨n - j, by omega⟩, by simp only; omega⟩
      obtain ⟨τ, w, hτ, hw⟩ := D.exists_wall_decomposition K (μ a) i
      refine ⟨mult (ind (firstAt i)) (h a), τ, w, (hh a).mult _, hτ,
        fun _ => ⟨fun θ => ?_, fun θ => ?_⟩⟩
      · simp only [hi]
        exact mdiff_tailProc hh i θ a
      · simp only [hi]
        rw [mdiff_tailProc hF i θ a, D.d_mult_Hc hn (hμ a).1 (hμ a).2 i (hh a),
          hw (h a) (hh a) (hK a)]
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  · exact ⟨0, 0, 0, isTrigPoly_zero, fun _ => .inr (.inl rfl), fun h' => absurd h' hj⟩

end Construction

private lemma norm_sq_eq_sum {κ : Type*} [Fintype κ] (v : EuclideanSpace ℂ κ) :
    ‖v‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- **Proposition 5.1** (`prop:main`): the hypotheses are `RieszBound p ρ`,
`BurkholderBound p c` and `KhintchineBound p A` (inside `Proposition_5_1`). The constant is
`v_p = 4 ρ b²`, `b = bBG p c A`. -/
theorem proposition_5_1 : Proposition_5_1 := by
  intro p _ hp1 hp ρ c A hR hB hK n N hn hN D g hg
  have hp' : p ≠ ∞ := hp.ne
  have hρ : 0 ≤ ρ := RieszBound.nonneg hp' hR
  let κ : Type := {m // m ∈ Finset.Icc 1 D.L}
  let _ : Fintype κ := inferInstanceAs (Fintype {m // m ∈ Finset.Icc 1 D.L})
  have hμ : ∀ a : κ, 1 ≤ (a : ℕ) ∧ (a : ℕ) ≤ D.L := fun a => Finset.mem_Icc.mp a.property
  -- step 1: `h_m = χ_{-ĉ_m} g_m`, `F_m = T_{H_m - ĉ_m} h_m`
  let h : κ → C(Fin n → UnitAddCircle, ℂ) := fun a => charN (-D.cHat a) * g a
  let F : κ → C(Fin n → UnitAddCircle, ℂ) := fun a => mult (ind (D.Hc a)) (h a)
  have hh : ∀ a, IsTrigPoly (h a) := fun a => (hg a a.property).charN_mul (D.cHat a)
  have hF : ∀ a, IsTrigPoly (F a) := fun a => (hh a).mult _
  have hLHS : (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (ind (D.H m)) (g m) θ‖ ^ 2)) =
      fun θ => √(∑ a : κ, ‖F a θ‖ ^ 2) := by
    funext θ
    rw [← Finset.sum_coe_sort (Finset.Icc 1 D.L) fun m => ‖mult (ind (D.H m)) (g m) θ‖ ^ 2]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by
      rw [D.norm_mult_H_eq a (hg a a.property) θ])
  have hRHS : (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) =
      fun θ => √(∑ a : κ, ‖h a θ‖ ^ 2) := by
    funext θ
    rw [← Finset.sum_coe_sort (Finset.Icc 1 D.L) fun m => ‖g m θ‖ ^ 2]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by rw [D.norm_recenter a (g a) θ])
  rw [hLHS, hRHS]
  obtain ⟨b, hb⟩ : ∃ b, b = bBG p c A := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := hb ▸ (square_function hp1 hp' hB hK).1
  -- step 2: Lemma 2.2 for the martingale generated by the family `G`
  have hsq : ∀ G : κ → C(Fin n → UnitAddCircle, ℂ), (∀ a, IsTrigPoly (G a)) →
      eLpNorm (fun θ => √(∑ a, ‖G a θ‖ ^ 2)) p (haarN n) ≤ ENNReal.ofReal b *
          eLpNorm (fun θ => √(∑ q ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset κ),
            ‖mdiff (tailProc G) q.1 θ q.2‖ ^ 2)) p (haarN n) ∧
        eLpNorm (fun θ => √(∑ q ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset κ),
            ‖mdiff (tailProc G) q.1 θ q.2‖ ^ 2)) p (haarN n) ≤
          ENNReal.ofReal b * eLpNorm (fun θ => √(∑ a, ‖G a θ‖ ^ 2)) p (haarN n) := by
    intro G hG
    have h1 := square_function_finite hp1 hp' hB hK κ (Fin n → UnitAddCircle) (haarN n) n
      (tailFiltration n) (tailProc G) (fun j _ => stronglyMeasurable_tailProc hG j)
      (fun i j hij _ => condExp_tailProc hG hij) (fun j _ => memLp_tailProc hG p j)
    have e1 : (fun θ => √(∑ j ∈ Finset.range (n + 1), ‖mdiff (tailProc G) j θ‖ ^ 2)) =
        fun θ => √(∑ q ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset κ),
          ‖mdiff (tailProc G) q.1 θ q.2‖ ^ 2) := by
      funext θ
      rw [Finset.sum_product]
      simp only [norm_sq_eq_sum]
    have e2 : eLpNorm (fun θ => ∑ j ∈ Finset.range (n + 1), mdiff (tailProc G) j θ) p (haarN n) =
        eLpNorm (fun θ => √(∑ a, ‖G a θ‖ ^ 2)) p (haarN n) := by
      have e3 : (fun θ => ∑ j ∈ Finset.range (n + 1), mdiff (tailProc G) j θ) =
          fun θ => (WithLp.toLp 2 fun a => G a θ : EuclideanSpace ℂ κ) :=
        funext fun θ => sum_mdiff_tailProc hG θ
      have hm : AEStronglyMeasurable
          (fun θ => (WithLp.toLp 2 fun a => G a θ : EuclideanSpace ℂ κ)) (haarN n) := by
        have h2 := (memLp_tailProc hG p n).aestronglyMeasurable
        rwa [show tailProc G n = fun θ => WithLp.toLp 2 fun a => G a θ from
          funext fun θ => tailProc_last hG θ] at h2
      rw [e3, ← eLpNorm_norm]
      · simp only [EuclideanSpace.norm_eq]
      · exact hm
    rw [e1, e2, ← hb] at h1
    refine ⟨?_, h1.2⟩
    have hb0 : ENNReal.ofReal b ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]
      exact zero_lt_one.trans_le hb1
    have h2 := mul_le_mul' (le_refl (ENNReal.ofReal b)) h1.1
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hb0 ENNReal.ofReal_ne_top, one_mul] at h2
  -- step 3
  obtain ⟨K, hK1, hKs⟩ := exists_spec_bound Finset.univ fun a _ => hh a
  choose u τ w hu hτ hstep using
    D.exists_step hn hh (fun a : κ => (a : ℕ)) hμ hK1 fun a => hKs a (Finset.mem_univ a)
  obtain ⟨S, hS⟩ : ∃ S, S = Finset.range (n + 1) ×ˢ (Finset.univ : Finset κ) := ⟨_, rfl⟩
  have hSn : ∀ q ∈ S, q.1 ≤ n := fun q hq => by
    rw [hS, Finset.mem_product, Finset.mem_range] at hq
    omega
  have hmid : eLpNorm (fun θ => √(∑ q ∈ S, ‖mdiff (tailProc F) q.1 θ q.2‖ ^ 2)) p (haarN n) ≤
      ENNReal.ofReal (4 * ρ) *
        eLpNorm (fun θ => √(∑ q ∈ S, ‖mdiff (tailProc h) q.1 θ q.2‖ ^ 2)) p (haarN n) := by
    have e1 : (fun θ => √(∑ q ∈ S, ‖mdiff (tailProc h) q.1 θ q.2‖ ^ 2)) =
        fun θ => √(∑ q ∈ S, ‖u q θ‖ ^ 2) :=
      funext fun θ => congrArg _ (Finset.sum_congr rfl fun q hq => by
        rw [(hstep q (hSn q hq)).1 θ])
    have e2 : (fun θ => √(∑ q ∈ S, ‖mdiff (tailProc F) q.1 θ q.2‖ ^ 2)) =
        fun θ => √(∑ q ∈ S, ‖∑ s : Fin 4, (τ q s : ℂ) * lexProj (w q s) (u q) θ‖ ^ 2) :=
      funext fun θ => congrArg _ (Finset.sum_congr rfl fun q hq => by
        rw [(hstep q (hSn q hq)).2 θ])
    rw [e1, e2]
    have hcontF : Continuous fun θ =>
        √(∑ q ∈ S, ‖∑ s : Fin 4, (τ q s : ℂ) * lexProj (w q s) (u q) θ‖ ^ 2) :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun q _ =>
        (continuous_finsetSum _ fun s _ =>
          continuous_const.mul (lexProj (w q s) (u q)).continuous).norm.pow 2)
    have hpt : ∀ θ,
        ‖√(∑ q ∈ S, ‖∑ s : Fin 4, (τ q s : ℂ) * lexProj (w q s) (u q) θ‖ ^ 2)‖ ≤
        ∑ s : Fin 4, √(∑ q ∈ S, ‖lexProj (w q s) (u q) θ‖ ^ 2) := by
      intro θ
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (sqrt_sum_norm_sum_le S Finset.univ _).trans (Finset.sum_le_sum fun s _ => ?_)
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun q _ => ?_)
      have hτ1 : ‖(τ q s : ℂ)‖ ≤ 1 := by
        rcases hτ q s with h' | h' | h' <;> rw [h'] <;> norm_num
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hτ1) 2
    calc eLpNorm (fun θ =>
          √(∑ q ∈ S, ‖∑ s : Fin 4, (τ q s : ℂ) * lexProj (w q s) (u q) θ‖ ^ 2)) p (haarN n)
        ≤ eLpNorm (fun θ => ∑ s : Fin 4, √(∑ q ∈ S, ‖lexProj (w q s) (u q) θ‖ ^ 2)) p
            (haarN n) := eLpNorm_mono_real hcontF.aestronglyMeasurable hpt
      _ ≤ ∑ s : Fin 4, eLpNorm (fun θ => √(∑ q ∈ S, ‖lexProj (w q s) (u q) θ‖ ^ 2)) p
            (haarN n) := by
          have h3 := eLpNorm_sum_le (μ := haarN n) (p := p) (s := (Finset.univ : Finset (Fin 4)))
            (f := fun s θ => √(∑ q ∈ S, ‖lexProj (w q s) (u q) θ‖ ^ 2)) hp1.le
          refine le_trans (le_of_eq (congrArg (fun f => eLpNorm f p (haarN n)) ?_)) h3
          funext θ
          rw [Finset.sum_apply]
      _ ≤ ∑ _s : Fin 4, ENNReal.ofReal ρ *
            eLpNorm (fun θ => √(∑ q ∈ S, ‖u q θ‖ ^ 2)) p (haarN n) :=
          Finset.sum_le_sum fun s _ => eLpNorm_lexProj_family_le hp' hR S (fun q => w q s) hu
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (by norm_num)]
          norm_num
  -- composition: `b · 4ρ · b`
  rw [hS] at hmid
  calc eLpNorm (fun θ => √(∑ a : κ, ‖F a θ‖ ^ 2)) p (haarN n)
      ≤ _ := (hsq F hF).1
    _ ≤ _ := mul_le_mul' le_rfl (hmid.trans (mul_le_mul' le_rfl (hsq h hh).2))
    _ = _ := by
        have hb0 : 0 ≤ b := zero_le_one.trans hb1
        have e : vMain p ρ c A = b * (4 * ρ * b) := by rw [vMain, ← hb]; ring
        rw [e, ENNReal.ofReal_mul hb0, ENNReal.ofReal_mul (show 0 ≤ 4 * ρ by positivity),
          mul_assoc, mul_assoc]

/-- Sanity check: for `p = 2` all three hypotheses hold simultaneously (`rieszBound_two`,
`burkholderBound_two`, `khintchineBound_two`), so the inequality of Proposition 5.1 holds without
hypotheses, with the constant `vMain 2 1 1 1 = 4`. (For `p = 2` the optimal constant is `1`; the
only point here is to check that the hypotheses do not contradict one another.) -/
theorem proposition_5_1_two {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (D : Construction n N)
    (g : ℕ → C(Fin n → UnitAddCircle, ℂ)) (hg : ∀ m ∈ Finset.Icc 1 D.L, IsTrigPoly (g m)) :
    eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖mult (ind (D.H m)) (g m) θ‖ ^ 2)) 2 (haarN n) ≤
      4 * eLpNorm (fun θ => √(∑ m ∈ Finset.Icc 1 D.L, ‖g m θ‖ ^ 2)) 2 (haarN n) := by
  have h := proposition_5_1 2 ENNReal.one_lt_two ENNReal.ofNat_lt_top 1 1 1 rieszBound_two
    burkholderBound_two khintchineBound_two n N hn hN D g hg
  have hv : vMain 2 1 1 1 = 4 := by
    simp [vMain, bBG]
  rwa [hv, ENNReal.ofReal_ofNat] at h

end MainProof

end CharacterBasis
