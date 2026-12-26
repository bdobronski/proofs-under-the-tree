import VariationCompactGroups.CompactVariation.Interface

/-!
# Passage from the grid to `𝕋^n × (ℤ/b)^c`

Paper: `variation-compact-groups.tex`, Part III, Lemma T, inequality (T.1) for a single polynomial
(`CompactVariation.LexModel`), derived from Theorem 1 of Part I for `(ℤ/M)^{n+c}`
(`CompactVariation.CzescI`). The blocks `g_1, …, g_d` of (T.1) are handled in
`CompactVariation.Assembly`.

Difference from the paper: there is no limit `N → ∞` and no `M = N!`. One takes a single `M = b·K`
larger than the spread of the spectrum, applies the inequality on the grid to the shift by
`θ ∈ 𝕋^n` and integrates in `θ`; invariance of Haar measure gives an exact equality of norms.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace CompactVariation

/-! ## Invariant measures -/

private instance unif_isAddLeftInvariant (m : ℕ) : (GroupBasis.unif m).IsAddLeftInvariant := by
  unfold GroupBasis.unif
  infer_instance

private instance unifPi_isAddLeftInvariant {d : ℕ} (m : Fin d → ℕ) [∀ j, NeZero (m j)] :
    (GroupBasis.unifPi m).IsAddLeftInvariant := by
  unfold GroupBasis.unifPi
  infer_instance

private instance haarN_isAddLeftInvariant (n : ℕ) : (TorusBasis.haarN n).IsAddLeftInvariant := by
  unfold TorusBasis.haarN
  infer_instance

/-- A finite group carries only one invariant probability measure, so a surjective homomorphism
maps such a measure to such a measure. -/
private theorem map_eq_of_invariant {H K : Type*} [AddCommGroup H] [AddCommGroup K] [Finite K]
    [MeasurableSpace H] [MeasurableSpace K] [DiscreteMeasurableSpace H] [DiscreteMeasurableSpace K]
    (π : H →+ K) (hπ : Function.Surjective π) (μ : Measure H) [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant] (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant] :
    μ.map π = ν := by
  classical
  have := Fintype.ofFinite K
  have key : ∀ (lam : Measure K) [IsProbabilityMeasure lam] [lam.IsAddLeftInvariant],
      (∀ k, lam {k} = lam {0}) ∧ (Fintype.card K : ℝ≥0∞) * lam {0} = 1 := by
    intro lam _ _
    have h1 : ∀ k, lam {k} = lam {0} := by
      intro k
      have h := measure_preimage_add lam k {k}
      have e : (fun x => k + x) ⁻¹' ({k} : Set K) = {0} := by
        ext x
        simp
      rw [e] at h
      exact h.symm
    refine ⟨h1, ?_⟩
    have h2 : ∑ k : K, lam {k} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← h2, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have : IsProbabilityMeasure (μ.map π) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
  have : (μ.map π).IsAddLeftInvariant :=
    isAddLeftInvariant_map (μ := μ) (π : AddHom H K) Measurable.of_discrete hπ
  obtain ⟨h1, h2⟩ := key (μ.map π)
  obtain ⟨h3, h4⟩ := key ν
  have h0 : (μ.map π) {0} = ν {0} :=
    (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)).1 (h2.trans h4.symm)
  refine Measure.ext_of_singleton fun k => ?_
  rw [h1, h3, h0]

/-! ## Characters -/

private theorem charN_prod {n : ℕ} (y : Fin n → ℤ) (θ : Fin n → UnitAddCircle) :
    TorusBasis.charN y θ = ∏ i, AddCircle.fourier (y i) (θ i) := rfl

private theorem norm_charN {n : ℕ} (y : Fin n → ℤ) (θ : Fin n → UnitAddCircle) :
    ‖TorusBasis.charN y θ‖ = 1 := by
  rw [charN_prod, norm_prod]
  exact Finset.prod_eq_one fun i _ => by rw [AddCircle.fourier_apply, Circle.norm_coe]

private theorem charN_add_arg {n : ℕ} (y : Fin n → ℤ) (θ η : Fin n → UnitAddCircle) :
    TorusBasis.charN y (θ + η) = TorusBasis.charN y θ * TorusBasis.charN y η := by
  simp only [charN_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add,
    Circle.coe_mul]

/-- The character of `ℤ/M` with an integer frequency is the function `fourier` at the point
`x/M`. -/
private theorem charZ_intCast (M : ℕ) [NeZero M] (j : ℤ) (x : ZMod M) :
    GroupBasis.charZ M (j : ZMod M) x = AddCircle.fourier j (ZMod.toAddCircle x) := by
  have e : (j : ZMod M) * x = j • x := (zsmul_eq_mul x j).symm
  rw [GroupBasis.charZ, e, AddCircle.fourier_apply, ← map_zsmul]
  rfl

/-- The frequency `K v` on `ℤ/(bK)` is the frequency `v` on `ℤ/b` after reducing the point. -/
private theorem charZ_mul_castHom (b K : ℕ) [NeZero b] [NeZero (b * K)] (hK : K ≠ 0) (v : ZMod b)
    (x : ZMod (b * K)) :
    GroupBasis.charZ (b * K) ((K * v.val : ℕ) : ZMod (b * K)) x =
      GroupBasis.charZ b v (ZMod.castHom (Nat.dvd_mul_right b K) (ZMod b) x) := by
  have e1 : ((K * v.val : ℕ) : ZMod (b * K)) * x = ((K * v.val * x.val : ℕ) : ZMod (b * K)) := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  have e2 : v * ZMod.castHom (Nat.dvd_mul_right b K) (ZMod b) x =
      ((v.val * x.val : ℕ) : ZMod b) := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [ZMod.castHom_apply, ← ZMod.natCast_val]
  rw [GroupBasis.charZ, GroupBasis.charZ, e1, e2, ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  congr 1
  have h1 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK
  have h2 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne b)
  push_cast
  field_simp

/-! ## Lexicographic order -/

/-- A strictly increasing map applied to each coordinate preserves the lexicographic order. -/
private theorem toLex_le_iff_of_strictMono {k : ℕ} (f : Fin k → ℤ → ℤ) (hf : ∀ i, StrictMono (f i))
    (a b : Fin k → ℤ) :
    toLex (fun i => f i (a i)) ≤ toLex (fun i => f i (b i)) ↔ toLex a ≤ toLex b := by
  have hlt : ∀ a b : Fin k → ℤ, toLex a < toLex b →
      toLex (fun i => f i (a i)) < toLex (fun i => f i (b i)) := by
    rintro a b ⟨i, h1, h2⟩
    exact ⟨i, fun j hj => congrArg (f j) (h1 j hj), hf i h2⟩
  refine ⟨fun h => le_of_not_gt fun h' => not_lt_of_ge h (hlt _ _ h'), fun h => ?_⟩
  rcases h.eq_or_lt with e | h'
  · rw [toLex.injective e]
  · exact (hlt _ _ h').le

/-- Multiplication by a constant of modulus `1` does not change the variation. -/
private theorem rVar_unimod {I : Type*} [LinearOrder I] {r : ℝ} {c : ℂ} (hc : ‖c‖ = 1) (z : I → ℂ) :
    TorusVariation.rVar r (fun i => c * z i) = TorusVariation.rVar r z := by
  have h : ∀ i j, ‖c * z i - c * z j‖ₑ = ‖z i - z j‖ₑ := fun i j => by
    rw [← mul_sub, eNorm_mul, ← ofReal_norm c, hc, ENNReal.ofReal_one, one_mul]
  simp only [TorusVariation.rVar, h]

/-! ## Lemma T on the grid -/

/-- **Lemma T (T.1), one polynomial**: Part I implies the inequality on `𝕋^n × (ℤ/b)^c`. -/
theorem lexModel : CzescI → LexModel := by
  intro hI p r hpr
  obtain ⟨C, hC, h⟩ := hI p r hpr
  refine ⟨C, hC, fun n c b _ hn T a => ?_⟩
  classical
  have hp1 := hpr.1
  have hp := hpr.2.1
  have hr2 : 2 < r := (max_lt_iff.1 hpr.2.2).1
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp.ne
  -- size of the grid
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ y ∈ T, ∀ i, (y.1 i).natAbs ≤ B := by
    refine ⟨∑ y ∈ T, ∑ i, (y.1 i).natAbs, fun y hy i => le_trans ?_
      (Finset.single_le_sum (f := fun z : (Fin n → ℤ) × (Fin c → ZMod b) => ∑ i, (z.1 i).natAbs)
        (fun _ _ => Nat.zero_le _) hy)⟩
    exact Finset.single_le_sum (f := fun i => (y.1 i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * B + 2 := ⟨_, rfl⟩
  have hK0 : K ≠ 0 := by omega
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hNZ : NeZero (b * K) := ⟨Nat.mul_ne_zero (NeZero.ne b) hK0⟩
  have hKM : K ≤ b * K := Nat.le_mul_of_pos_left _ hb0
  have hm2 : 2 ≤ b * K := le_trans (by omega) hKM
  -- frequency code, shift, projection and phase factor
  obtain ⟨γ, hγ⟩ : ∃ γ : (Fin n → ℤ) × (Fin c → ZMod b) → Fin (n + c) → ZMod (b * K),
      γ = fun y => Fin.append (fun i => ((y.1 i + (B : ℤ) : ℤ) : ZMod (b * K)))
        (fun j => ((K * (y.2 j).val : ℕ) : ZMod (b * K))) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : (Fin (n + c) → ZMod (b * K)) → Fin n → UnitAddCircle,
      τ = fun x i => ZMod.toAddCircle (x (Fin.castAdd c i)) := ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π : (Fin (n + c) → ZMod (b * K)) →+ (Fin c → ZMod b),
      ∀ x j, π x j = ZMod.castHom (Nat.dvd_mul_right b K) (ZMod b) (x (Fin.natAdd n j)) :=
    ⟨AddMonoidHom.mk' (fun x j => ZMod.castHom (Nat.dvd_mul_right b K) (ZMod b)
        (x (Fin.natAdd n j))) fun x x' => funext fun j => by
        simp only [Pi.add_apply, map_add], fun _ _ => rfl⟩
  have hπs : Function.Surjective π := by
    intro z
    refine ⟨Fin.append 0 fun j => ((z j).val : ZMod (b * K)), funext fun j => ?_⟩
    rw [hπ, Fin.append_right, map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨e, he⟩ : ∃ e : (Fin (n + c) → ZMod (b * K)) → ℂ,
      e = fun x => TorusBasis.charN (fun _ : Fin n => (B : ℤ)) (τ x) := ⟨_, rfl⟩
  have hen : ∀ x, ‖e x‖ = 1 := fun x => by rw [he]; exact norm_charN _ _
  -- keys
  have hcode : ∀ y ∈ T, codeF (γ y) = toLex fun i =>
      Fin.append (α := ℤ → ℤ) (fun (_ : Fin n) t => t + (B : ℤ))
        (fun (_ : Fin c) t => (K : ℤ) * t) i (Fin.append y.1 (fun j => ((y.2 j).val : ℤ)) i) := by
    intro y hy
    refine congrArg toLex (funext fun i => ?_)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · have h1 := hB y hy i
      rw [hγ]
      simp only [Fin.append_left]
      rw [ZMod.val_intCast]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [hγ]
      simp only [Fin.append_right]
      have h1 : K * (y.2 j).val < b * K := by
        rw [mul_comm b K]
        exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (Nat.pos_of_ne_zero hK0)
      rw [ZMod.val_natCast_of_lt h1]
      push_cast
      rfl
  have horder : ∀ y ∈ T, ∀ z ∈ T, (codeZ y ≤ codeZ z ↔ codeF (γ y) ≤ codeF (γ z)) := by
    intro y hy z hz
    rw [hcode y hy, hcode z hz]
    refine (toLex_le_iff_of_strictMono _ (fun i => ?_) _ _).symm
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact fun s t hst => by simpa using hst
    · rw [Fin.append_right]
      exact fun s t hst => Int.mul_lt_mul_of_pos_left hst (by omega)
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Lex (Fin (n + c) → ℤ), w₀ = toLex fun _ => -1 := ⟨_, rfl⟩
  have h₀ : ∀ y ∈ T, w₀ < codeF (γ y) := by
    intro y _
    rw [hw₀]
    refine ⟨⟨0, by omega⟩, fun j hj => absurd (Fin.lt_def.1 hj) (Nat.not_lt_zero _), ?_⟩
    change (-1 : ℤ) < ((γ y ⟨0, by omega⟩).val : ℤ)
    omega
  -- characters
  have hkey : ∀ (θ : Fin n → UnitAddCircle) (x : Fin (n + c) → ZMod (b * K))
      (y : (Fin n → ℤ) × (Fin c → ZMod b)),
      e x * GroupBasis.charM n (fun _ : Fin c => b) y (θ + τ x, π x) =
        TorusBasis.charN y.1 θ * chF (n + c) (b * K) (γ y) x := by
    intro θ x y
    have h1 : chF (n + c) (b * K) (γ y) x =
        (TorusBasis.charN y.1 (τ x) * e x) * GroupBasis.charF (fun _ : Fin c => b) y.2 (π x) := by
      rw [he]
      simp only [chF, GroupBasis.charF, charN_prod]
      rw [Fin.prod_univ_add, ← Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [hγ, hτ]
        simp only [Fin.append_left]
        rw [charZ_intCast, AddCircle.fourier_add]
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [hγ, hπ]
        simp only [Fin.append_right]
        exact charZ_mul_castHom b K hK0 _ _
    rw [h1, GroupBasis.charM]
    simp only [charN_add_arg]
    ring
  -- the polynomial on the grid
  obtain ⟨aθ, haθ⟩ : ∃ aθ : (Fin n → UnitAddCircle) → (Fin (n + c) → ZMod (b * K)) → ℂ,
      aθ = fun θ g => ∑ y ∈ T with γ y = g, a y * TorusBasis.charN y.1 θ := ⟨_, rfl⟩
  have hpol : ∀ (θ : Fin n → UnitAddCircle) (x : Fin (n + c) → ZMod (b * K))
      (E : Set (Fin (n + c) → ZMod (b * K))),
      pol (chF (n + c) (b * K)) Finset.univ (aθ θ) E x =
        e x * pol (GroupBasis.charM n fun _ : Fin c => b) T a (γ ⁻¹' E) (θ + τ x, π x) := by
    intro θ x E
    unfold pol
    rw [Finset.mul_sum, ← Finset.sum_fiberwise T γ]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g ∈ E
    · rw [Set.indicator_of_mem hg, haθ]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : γ y = g := (Finset.mem_filter.1 hy).2
      have hyE : y ∈ γ ⁻¹' E := by
        rw [Set.mem_preimage, hy']
        exact hg
      rw [Set.indicator_of_mem hyE, ← hy', mul_assoc, ← hkey θ x y]
      ring
    · rw [Set.indicator_of_notMem hg, zero_mul]
      refine (Finset.sum_eq_zero fun y hy => ?_).symm
      have hy' : γ y = g := (Finset.mem_filter.1 hy).2
      have hyE : y ∉ γ ⁻¹' E := by
        rw [Set.mem_preimage, hy']
        exact hg
      rw [Set.indicator_of_notMem hyE, zero_mul, mul_zero]
  have hval : ∀ θ x,
      TorusVariation.rVar r (fun W : Lex (Fin (n + c) → ℤ) =>
          pol (GroupBasis.charM n fun _ : Fin c => b) T a {y | codeZ y ≤ W} (θ + τ x, π x)) ≤
        TorusVariation.rVar r fun W : Lex (Fin (n + c) → ℤ) =>
          pol (chF (n + c) (b * K)) Finset.univ (aθ θ) {g | codeF g ≤ W} x := by
    intro θ x
    refine (rVar_key_le hr0 (GroupBasis.charM n fun _ : Fin c => b) T a codeZ (fun y => codeF (γ y))
      horder w₀ h₀ _).trans (le_of_eq ?_)
    have e1 : (fun W : Lex (Fin (n + c) → ℤ) =>
          pol (chF (n + c) (b * K)) Finset.univ (aθ θ) {g | codeF g ≤ W} x) =
        fun W => e x * pol (GroupBasis.charM n fun _ : Fin c => b) T a {y | codeF (γ y) ≤ W}
          (θ + τ x, π x) := funext fun W => hpol θ x _
    rw [e1]
    exact (rVar_unimod (hen x) fun W : Lex (Fin (n + c) → ℤ) =>
      pol (GroupBasis.charM n fun _ : Fin c => b) T a {y | codeF (γ y) ≤ W} (θ + τ x, π x)).symm
  have hnorm : ∀ θ x, ‖pol (chF (n + c) (b * K)) Finset.univ (aθ θ) Set.univ x‖ₑ =
      ‖pol (GroupBasis.charM n fun _ : Fin c => b) T a Set.univ (θ + τ x, π x)‖ₑ := by
    intro θ x
    rw [hpol, Set.preimage_univ, eNorm_mul, ← ofReal_norm (e x), hen, ENNReal.ofReal_one, one_mul]
  -- measurability
  have hchar : ∀ y, Measurable (GroupBasis.charM n (fun _ : Fin c => b) y) := fun y =>
    ((TorusBasis.charN y.1).continuous.measurable.comp measurable_fst).mul
      ((Measurable.of_discrete (f := GroupBasis.charF (fun _ : Fin c => b) y.2)).comp measurable_snd)
  have hpolm : ∀ E, Measurable (pol (GroupBasis.charM n fun _ : Fin c => b) T a E) := fun E =>
    Finset.measurable_fun_sum _ fun y _ => (hchar y).const_mul _
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → UnitAddCircle) × (Fin c → ZMod b) → ℝ≥0∞,
      F = fun z => TorusVariation.rVar r fun W : Lex (Fin (n + c) → ℤ) =>
        pol (GroupBasis.charM n fun _ : Fin c => b) T a {y | codeZ y ≤ W} z := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : (Fin n → UnitAddCircle) × (Fin c → ZMod b) → ℝ≥0∞,
      U = fun z => ‖pol (GroupBasis.charM n fun _ : Fin c => b) T a Set.univ z‖ₑ := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    exact TorusVariation.measurable_rVar r fun W => hpolm _
  have hUm : Measurable U := by
    rw [hU]
    exact (hpolm _).eNorm
  -- measure: the grid shifted by `θ` recovers Haar measure
  have hmap : (unF (n + c) (b * K)).map π = GroupBasis.unifPi (fun _ : Fin c => b) :=
    map_eq_of_invariant π hπs _ _
  have hφm : Measurable fun q : (Fin (n + c) → ZMod (b * K)) × (Fin n → UnitAddCircle) =>
      (q.2 + τ q.1, π q.1) :=
    (measurable_snd.add ((Measurable.of_discrete (f := τ)).comp measurable_fst)).prodMk
      ((Measurable.of_discrete (f := π)).comp measurable_fst)
  have hfub : ∀ G : (Fin n → UnitAddCircle) × (Fin c → ZMod b) → ℝ≥0∞, Measurable G →
      ∫⁻ z, G z ∂GroupBasis.muM n (fun _ : Fin c => b) =
        ∫⁻ θ, ∫⁻ x, G (θ + τ x, π x) ∂unF (n + c) (b * K) ∂TorusBasis.haarN n := by
    intro G hG
    have h1 : ∫⁻ x, ∫⁻ θ, G (θ + τ x, π x) ∂TorusBasis.haarN n ∂unF (n + c) (b * K) =
        ∫⁻ x, ∫⁻ θ, G (θ, π x) ∂TorusBasis.haarN n ∂unF (n + c) (b * K) :=
      lintegral_congr fun x => lintegral_add_right_eq_self (fun θ => G (θ, π x)) (τ x)
    have h2 : ∫⁻ x, ∫⁻ θ, G (θ, π x) ∂TorusBasis.haarN n ∂unF (n + c) (b * K) =
        ∫⁻ z, ∫⁻ θ, G (θ, z) ∂TorusBasis.haarN n ∂GroupBasis.unifPi (fun _ : Fin c => b) := by
      rw [← hmap, lintegral_map (hG.lintegral_prod_left') Measurable.of_discrete]
    rw [← lintegral_lintegral_swap (f := fun x θ => G (θ + τ x, π x))
      (hG.comp hφm).aemeasurable, h1, h2]
    exact lintegral_prod_symm G hG.aemeasurable
  -- the inequality
  have hmain : ∫⁻ z, F z ^ p.toReal ∂GroupBasis.muM n (fun _ : Fin c => b) ≤
      C ^ p.toReal * ∫⁻ z, U z ^ p.toReal ∂GroupBasis.muM n (fun _ : Fin c => b) := by
    rw [hfub _ (hFm.pow_const _), hfub _ (hUm.pow_const _),
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hP.le hC)]
    refine lintegral_mono fun θ => ?_
    have h1 := h (n + c) (b * K) (by omega) hm2 (aθ θ)
    have h2 := ENNReal.rpow_le_rpow h1 hP.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le, TorusMaximal.nrm_rpow hP, TorusMaximal.nrm_rpow hP] at h2
    refine (lintegral_mono fun x => ?_).trans (h2.trans (le_of_eq ?_))
    · rw [hF]
      exact ENNReal.rpow_le_rpow (hval θ x) hP.le
    · rw [hU]
      simp only [hnorm]
  have hfin : TorusMaximal.nrm p.toReal (GroupBasis.muM n fun _ : Fin c => b) F ≤
      C * TorusMaximal.nrm p.toReal (GroupBasis.muM n fun _ : Fin c => b) U := by
    refine (ENNReal.rpow_le_rpow hmain (by positivity : (0 : ℝ) ≤ 1 / p.toReal)).trans
      (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hP.ne', ENNReal.rpow_one]
    rfl
  rw [hF, hU] at hfin
  exact hfin

end CompactVariation

#print axioms CompactVariation.lexModel
