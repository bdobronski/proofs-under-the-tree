import VariationCompactGroups.CompactVariation.TreeSum
import VariationCompactGroups.CompactVariation.Interpolation
import VariationCompactGroups.CompactVariation.SquareFunctions
import VariationCompactGroups.CompactVariation.Maximal
import VariationCompactGroups.CompactVariation.Majorant
import VariationCompactGroups.TorusMaximal.Martingales
import VariationCompactGroups.CompactVariation.TreeBound

/-!
# Positive part: weak type

Paper: `variation-compact-groups.tex`, Part I, §6,
Lemma 6.1, Propositions 6.2 and 6.3.

CONDITIONAL on `TorusVariation.VariationalCarleson` (through `majoranta` and `drzewo_VC`,
Lemma 4.1).

* `SlabyTyp.bad_card`: Lemma 6.1 (in the form of sets on which the average over `S*` is large);
* `SlabyTyp.kwad_mart`: (Z3), the square function in `L^q`;
* `SlabyTyp.rozmiar_glob`, `SlabyTyp.rozmiar`: (6.3) and the size estimates;
* `slaby_gt`: Proposition 6.2; `slaby_lt`: Proposition 6.3.

Differences from the paper: (6.3) is applied also at `q = 2` (instead of Bessel in 6.2); instead of
`log_2` iteration steps there is an induction with a power; in 6.3 a large finite `r` is used
instead of `r = ∞`.
-/

open scoped ENNReal ComplexConjugate
open Function MeasureTheory

noncomputable section

namespace CompactVariation

namespace SlabyTyp

variable {d m J : ℕ} [NeZero m] {s : ℝ}

/-! ## Linearity and splitting of the form -/

theorem SumN_add (f g : (Fin d → ZMod m) → ℂ) (N : ℕ) (x : Fin d → ZMod m) :
    SumN (fun y => f y + g y) N x = SumN f N x + SumN g N x := by
  unfold SumN hatF
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [add_mul, Finset.sum_add_distrib, mul_add]

theorem form_add (L : Lin d m J s) (f g : (Fin d → ZMod m) → ℂ) :
    form L .univ (fun y => f y + g y) = form L .univ f + form L .univ g := by
  rw [form_univ, form_univ, form_univ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [SumN_add, SumN_add]
  ring

/-- The same linearisation data with another set `E`. -/
def restr (L : Lin d m J s) (E : Finset (Fin d → ZMod m)) : Lin d m J s := { L with E := E }

theorem restr_self (L : Lin d m J s) : restr L L.E = L := rfl

theorem form_sdiff_restr (L : Lin d m J s) (P : Finset (Kafel d m)) (f : (Fin d → ZMod m) → ℂ)
    {H H' : Finset (Fin d → ZMod m)} (h : H' ⊆ H) :
    form (restr L H) P f = form (restr L H') P f + form (restr L (H \ H')) P f := by
  unfold form restr
  dsimp only
  rw [add_comm]
  exact (Finset.sum_sdiff h).symm

theorem form_zero_of (L : Lin d m J s) (f : (Fin d → ZMod m) → ℂ) (Q : Finset (Kafel d m))
    (h : ∀ p ∈ Q, ∀ (M : ℕ), ∀ x ∈ L.E, Tp f p M x = 0) : form L Q f = 0 := by
  unfold form
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun l _ => ?_
  have h0 : ∀ N, CP Q f N x = 0 := fun N =>
    Finset.sum_eq_zero fun p hp => h p (Finset.mem_filter.1 hp).1 _ x hx
  rw [h0, h0, sub_zero, mul_zero]

theorem form_ogr (L : Lin d m J s) (f : (Fin d → ZMod m) → ℂ) (Q : Finset (Kafel d m))
    (h : ∀ p, p ∉ Q → ∀ (M : ℕ), ∀ x ∈ L.E, Tp f p M x = 0) :
    form L .univ f = form L Q f := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ Q)]
  rw [form_union L f Finset.disjoint_sdiff,
    form_zero_of L f (Finset.univ \ Q) (fun p hp => h p (Finset.mem_sdiff.1 hp).2), add_zero]

theorem Tp_zero (p : Kafel d m) (M : ℕ) (x : Fin d → ZMod m) :
    Tp (fun _ => 0) p M x = 0 := by
  have h : af (fun _ : Fin d → ZMod m => (0 : ℂ)) p = fun _ => 0 := by
    funext u
    simp [af, locf, hatF]
  unfold Tp
  rw [h]
  simp [opD, opE]

theorem Tp_eq_zero (f : (Fin d → ZMod m) → ℂ) (p : Kafel d m)
    (h : ∀ x ∈ p.Sst, locf f p x = 0) (M : ℕ) (x : Fin d → ZMod m) : Tp f p M x = 0 := by
  rw [T_congr (g := fun _ => 0) p (fun y hy => ?_) M x, Tp_zero]
  rw [h y hy]
  simp [locf, hatF]

/-! ## Averages over cells and local functions -/

/-- The density of the set `F` in the cell of the point `x`. -/
def av (t : ℕ) (F : Finset (Fin d → ZMod m)) (x : Fin d → ZMod m) : ℝ :=
  ((Wybor.kom t x ∩ F).card : ℝ) / (Wybor.kom t x).card

theorem av_le_one (t : ℕ) (F : Finset (Fin d → ZMod m)) (x : Fin d → ZMod m) : av t F x ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_left))
    (Nat.cast_nonneg _)

theorem sr_ind (t : ℕ) (F : Finset (Fin d → ZMod m)) (x : Fin d → ZMod m) :
    Wybor.sr t (fun y => if y ∈ F then (1 : ℂ) else 0) x = (av t F x : ℂ) := by
  unfold Wybor.sr av
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  push_cast
  ring

theorem sum_av (t : ℕ) (F A : Finset (Fin d → ZMod m)) (hA : ∀ x ∈ A, Wybor.kom t x ⊆ A) :
    ∑ x ∈ A, av t F x = ((F ∩ A).card : ℝ) := by
  have hmz : Wybor.Mierz t (fun x : Fin d → ZMod m => if x ∈ A then (1 : ℂ) else 0) := by
    intro x y hy
    have : y ∈ A ↔ x ∈ A :=
      ⟨fun h => hA y h (Wybor.mem_kom_comm.1 hy), fun h => hA x h hy⟩
    simp only [this]
  have h := Wybor.sum_mul_sr hmz (fun y => if y ∈ F then (1 : ℂ) else 0)
  apply Complex.ofReal_injective
  push_cast
  simp only [sr_ind, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]

theorem kom_sub_Sst (p : Kafel d m) {x : Fin d → ZMod m} (hx : x ∈ p.Sst) :
    Wybor.kom ((p.j : ℕ) + 1) x ⊆ p.Sst := by
  intro y hy
  rw [Wybor.mem_kom] at hy
  rw [Kafel.mem_Sst] at hx ⊢
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hy k (Nat.lt_succ_of_lt (Fin.lt_def.1 hk))]
    exact hx.1 k hk
  · rw [hy p.j (Nat.lt_succ_self _)]
    exact hx.2

theorem locf_eq_sr (f : (Fin d → ZMod m) → ℂ) (p : Kafel d m) (x : Fin d → ZMod m) :
    locf f p x = if x ∈ p.K then
      chF d m p.n x * Wybor.sr ((p.j : ℕ) + 1) (fun y => f y * conj (chF d m p.n y)) x
    else 0 := by
  unfold locf
  split_ifs with hx
  · rw [← Wybor.suma_om]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Kafel.mem_om]
    exact forall_congr' fun k => imp_congr_left (by rw [Fin.lt_def, Nat.succ_le_iff])
  · rfl

theorem norm_locf_le (f : (Fin d → ZMod m) → ℂ) (F : Finset (Fin d → ZMod m))
    (hf : ∀ x, ‖f x‖ ≤ if x ∈ F then 1 else 0) (p : Kafel d m) (x : Fin d → ZMod m) :
    ‖locf f p x‖ ≤ if x ∈ p.K then av ((p.j : ℕ) + 1) F x else 0 := by
  rw [locf_eq_sr]
  split_ifs
  · rw [norm_mul, Wybor.norm_chF, one_mul]
    unfold Wybor.sr av
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun y => if y ∈ F then (1 : ℝ) else 0) fun y _ => ?_).trans (le_of_eq ?_))
    · rw [norm_mul, RCLike.norm_conj, Wybor.norm_chF, mul_one]
      exact hf y
    · rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [norm_zero]

theorem locf_zero (f : (Fin d → ZMod m) → ℂ) (F : Finset (Fin d → ZMod m))
    (hf : ∀ x, ‖f x‖ ≤ if x ∈ F then 1 else 0) (p : Kafel d m) (h : p.Sst ∩ F = ∅) :
    ∀ x ∈ p.Sst, locf f p x = 0 := by
  intro x hx
  have h1 := norm_locf_le f F hf p x
  rw [ite_eq_left (p.Sst_subset_K hx)] at h1
  have h2 : Wybor.kom ((p.j : ℕ) + 1) x ∩ F = ∅ := by
    refine Finset.subset_empty.1 (h ▸ ?_)
    exact Finset.inter_subset_inter (kom_sub_Sst p hx) subset_rfl
  have h3 : av ((p.j : ℕ) + 1) F x = 0 := by
    unfold av
    rw [h2, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [h3] at h1
  exact norm_le_zero_iff.1 h1

/-- `∫_{S*} |f_p|^q ≤ |F ∩ S*|`. -/
theorem s1_ogr (f : (Fin d → ZMod m) → ℂ) (F : Finset (Fin d → ZMod m))
    (hf : ∀ x, ‖f x‖ ≤ if x ∈ F then 1 else 0) (p : Kafel d m) {q : ℝ} (hq : 1 ≤ q) :
    ∑ x ∈ p.Sst, ‖locf f p x‖ ^ q ≤ ((F ∩ p.Sst).card : ℝ) := by
  rw [← sum_av ((p.j : ℕ) + 1) F p.Sst fun x hx => kom_sub_Sst p hx]
  refine Finset.sum_le_sum fun x hx => ?_
  have h := norm_locf_le f F hf p x
  rw [ite_eq_left (p.Sst_subset_K hx)] at h
  exact (Real.rpow_le_self_of_le_one (norm_nonneg _) (h.trans (av_le_one _ _ _)) hq).trans h

/-! ## (Z3): the square function of the digit martingale -/

theorem sr_top (h : (Fin d → ZMod m) → ℂ) (x : Fin d → ZMod m) : Wybor.sr d h x = h x := by
  have e : Wybor.kom d x = {x} := by
    ext y
    rw [Wybor.mem_kom, Finset.mem_singleton]
    exact ⟨fun hy => funext fun k => hy k k.isLt, fun hy k _ => by rw [hy]⟩
  unfold Wybor.sr
  rw [e, Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]

theorem kwad_mart {q : ℝ} (hq1 : 1 < q) : ∃ b : ℝ, 0 ≤ b ∧ ∀ (d m : ℕ) [NeZero m]
    (h : (Fin d → ZMod m) → ℂ),
    ∑ x, (∑ j : Fin d, ‖Wybor.sr ((j : ℕ) + 1) h x - Wybor.sr (j : ℕ) h x‖ ^ 2) ^ (q / 2) ≤
      b * ∑ x, ‖h x‖ ^ q := by
  have hq0 : 0 < q := by linarith
  have hp1 : 1 < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hq0).2 hq1
  obtain ⟨b, hb1, hb⟩ := TorusMaximal.exists_sqBound hp1 ENNReal.ofReal_lt_top
  have hb0 : 0 ≤ b := by linarith
  refine ⟨b ^ q, Real.rpow_nonneg hb0 _, fun d m _ h => ?_⟩
  set μ : Measure (Fin d → ZMod m) := GroupBasis.unifPi (fun _ : Fin d => m) with hμ
  set ℱ := GroupBasis.coordFiltration (fun _ : Fin d => m) with hℱ
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∏ _j : Fin d, (m : ℝ)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ GroupBasis.prod_inv_pos (fun _ : Fin d => m)
  have hpt : ∀ x : Fin d → ZMod m, μ {x} = ENNReal.ofReal c := fun x => by
    rw [hc, hμ]
    exact GroupBasis.unifPi_singleton (fun _ : Fin d => m) x
  have hint : ∀ F : (Fin d → ZMod m) → ℂ, ∫ x, F x ∂μ = c • ∑ x, F x := by
    intro F
    rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [measureReal_def, hpt, ENNReal.toReal_ofReal hc0.le]
  set X : ℕ → (Fin d → ZMod m) → ℂ := fun n => μ[h | ℱ n] with hXdef
  have hae : ∀ n, Wybor.sr n h =ᵐ[μ] X n := by
    classical
    intro n
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) Integrable.of_finite
      (fun t _ _ => Integrable.of_finite.integrableOn) (fun t ht _ => ?_) ?_
    · rw [← integral_indicator MeasurableSet.of_discrete,
        ← integral_indicator MeasurableSet.of_discrete, hint, hint]
      congr 1
      have hφ : Wybor.Mierz n (fun x : Fin d → ZMod m => if x ∈ t then (1 : ℂ) else 0) := by
        intro x y hy
        have : y ∈ t ↔ x ∈ t :=
          (ht x y fun l hl => (Wybor.mem_kom.1 hy l hl).symm).symm
        simp only [this]
      have e : ∀ (g : (Fin d → ZMod m) → ℂ) x,
          t.indicator g x = (if x ∈ t then 1 else 0) * g x := fun g x => by
        rw [Set.indicator_apply]
        split_ifs <;> simp
      simp only [e]
      exact Wybor.sum_mul_sr hφ h
    · have hm : Measurable[ℱ n] (Wybor.sr n h) := by
        intro t _ x y hxy
        have : Wybor.sr n h y = Wybor.sr n h x :=
          Wybor.mierz_sr n h x y (Wybor.mem_kom.2 fun k hk => (hxy k hk).symm)
        simp only [Set.mem_preimage, this]
      exact hm.stronglyMeasurable.aestronglyMeasurable
  have hX : ∀ n x, X n x = Wybor.sr n h x := fun n x =>
    ((ae_iff_of_countable.1 (hae n)) x (by
      rw [hpt]
      exact (ENNReal.ofReal_pos.2 hc0).ne')).symm
  have hmart : Martingale X ℱ μ := martingale_condExp h ℱ μ
  have hmem : ∀ j, MemLp (X j) (ENNReal.ofReal q) μ := fun j => MemLp.of_discrete
  have h2 := (hb (Fin d → ZMod m) μ ℱ X hmart hmem d).2
  have hnorm : ∀ {G : Type} [NormedAddCommGroup G] (F : (Fin d → ZMod m) → G),
      eLpNorm F (ENNReal.ofReal q) μ = ENNReal.ofReal ((c * ∑ x, ‖F x‖ ^ q) ^ (1 / q)) := by
    intro G _ F
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top AEStronglyMeasurable.of_discrete, ENNReal.toReal_ofReal hq0.le,
      lintegral_fintype]
    have e : ∑ x, ‖F x‖ₑ ^ q * μ {x} = ENNReal.ofReal (c * ∑ x, ‖F x‖ ^ q) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun x _ =>
        mul_nonneg hc0.le (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hpt, ← ofReal_norm (F x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
    rw [e, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc0.le
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)) (one_div_nonneg.2 hq0.le)]
  rw [hnorm, hnorm, ← ENNReal.ofReal_mul hb0] at h2
  have hsumB : 0 ≤ c * ∑ x, ‖X d x‖ ^ q :=
    mul_nonneg hc0.le (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb0 (Real.rpow_nonneg hsumB _))] at h2
  set S : (Fin d → ZMod m) → ℝ := fun x => ∑ j ∈ Finset.range (d + 1), ‖TorusBasis.mdiff X j x‖ ^ 2
    with hS
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsumA : 0 ≤ c * ∑ x, ‖√(S x)‖ ^ q :=
    mul_nonneg hc0.le (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hsumA _) h2 hq0.le
  rw [Real.mul_rpow hb0 (Real.rpow_nonneg hsumB _), one_div,
    Real.rpow_inv_rpow hsumA hq0.ne', Real.rpow_inv_rpow hsumB hq0.ne',
    mul_left_comm] at h3
  have h4 := le_of_mul_le_mul_left h3 hc0
  have e1 : ∑ x, ‖X d x‖ ^ q = ∑ x, ‖h x‖ ^ q :=
    Finset.sum_congr rfl fun x _ => by rw [hX, sr_top]
  rw [e1] at h4
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) h4
  have e2 : ‖√(S x)‖ ^ q = S x ^ (q / 2) := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (hS0 x)]
    congr 1
    ring
  rw [e2]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ (by linarith)
  have e3 : ∑ j : Fin d, ‖Wybor.sr ((j : ℕ) + 1) h x - Wybor.sr (j : ℕ) h x‖ ^ 2 =
      ∑ j ∈ Finset.range d, ‖TorusBasis.mdiff X (j + 1) x‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ‖TorusBasis.mdiff X (j + 1) x‖ ^ 2) d]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = ‖X ((j : ℕ) + 1) x - X (j : ℕ) x‖ ^ 2
    rw [hX, hX]
  rw [e3, hS]
  dsimp only
  rw [Finset.sum_range_succ']
  exact le_add_of_nonneg_right (sq_nonneg _)

/-! ## (6.3) and the size -/

theorem opD_suma (M : ℕ) {ι : Type*} (t : Finset ι) (c : ι → ℂ) (k : ι → ZMod m) (u : ZMod m) :
    opD M (fun v => ∑ γ ∈ t, c γ * GroupBasis.charZ m (k γ) v) u =
      ∑ γ ∈ t, c γ * (if (k γ).val < M then GroupBasis.charZ m (k γ) u else 0) := by
  rw [Finset.sum_congr rfl (g := fun γ => c γ * opD M (GroupBasis.charZ m (k γ)) u)
    fun γ _ => by rw [opD_charZ]]
  unfold opD
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun v _ => ?_
  ring

theorem norm_opD_le {r q C : ℝ} {W : (ZMod m → ℂ) → ZMod m → ℝ} (hW : Maj m r q C W)
    (hr : 0 < r) (a : ZMod m → ℂ) (u : ZMod m) {M : ℕ} (hM : M < m + 1) :
    ‖opD M a u‖ ≤ W a u := by
  have h0 : opD 0 a u = 0 := by simp [opD, kerD]
  have h := (TorusVariation.enorm_sub_le_rVar hr (fun M : Fin (m + 1) => opD M a u) (i := 0) (j := ⟨M, hM⟩)
    (Fin.zero_le _)).trans (hW.D a u)
  simp only [Fin.val_zero, h0, sub_zero] at h
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (hW.nonneg a u)).1 h

/-- Frequencies agreeing with `ξ` above `j`, different from `ξ` at the position `j`. -/
def Gam (ξ : Fin d → ZMod m) (j : Fin d) : Finset (Fin d → ZMod m) :=
  Finset.univ.filter fun γ => (∀ k, j < k → γ k = ξ k) ∧ γ j ≠ ξ j

def lo (j : Fin d) (γ : Fin d → ZMod m) : Fin d → ZMod m := fun k => if k ≤ j then γ k else 0

def hi (ξ : Fin d → ZMod m) (j : Fin d) : Fin d → ZMod m := fun k => if k ≤ j then 0 else ξ k

/-- `Δ_j^ξ g` after removing the phase of the digits above `j`. -/
def delta (g : (Fin d → ZMod m) → ℂ) (ξ : Fin d → ZMod m) (j : Fin d) (y : Fin d → ZMod m) : ℂ :=
  ∑ γ ∈ Gam ξ j, hatF g γ * chF d m (lo j γ) y

theorem delta_dep (g : (Fin d → ZMod m) → ℂ) (ξ : Fin d → ZMod m) (j : Fin d)
    (x y : Fin d → ZMod m) (h : ∀ k ≤ j, x k = y k) : delta g ξ j x = delta g ξ j y := by
  refine Finset.sum_congr rfl fun γ _ => congrArg _ ?_
  unfold chF GroupBasis.charF
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k ≤ j
  · rw [h k hk]
  · have : lo j γ k = 0 := ite_eq_right hk
    rw [this, GroupBasis.charZ_zero_left, GroupBasis.charZ_zero_left]

theorem chF_split {ξ γ : Fin d → ZMod m} {j : Fin d} (hγ : γ ∈ Gam ξ j) (y : Fin d → ZMod m) :
    chF d m γ y = chF d m (lo j γ) y * chF d m (hi ξ j) y := by
  have e : γ = lo j γ + hi ξ j := by
    funext k
    rw [Pi.add_apply]
    unfold lo hi
    by_cases hk : k ≤ j
    · rw [ite_eq_left hk, ite_eq_left hk, add_zero]
    · rw [ite_eq_right hk, ite_eq_right hk, zero_add]
      exact (Finset.mem_filter.1 hγ).2.1 k (not_le.1 hk)
  conv_lhs => rw [e]
  exact GroupBasis.charF_add_left _ _ _

theorem chF_slice (j : Fin d) (γ x : Fin d → ZMod m) (t : ZMod m) :
    chF d m (lo j γ) (update x j t) =
      chF d m (lo j γ) (update x j 0) * GroupBasis.charZ m (γ j) t := by
  have e : update x j t = update x j 0 + Pi.single j t := by
    funext k
    by_cases hk : k = j
    · subst hk
      rw [Pi.add_apply, update_self, update_self, Pi.single_eq_same, zero_add]
    · rw [Pi.add_apply, update_of_ne hk, update_of_ne hk, Pi.single_eq_of_ne hk, add_zero]
  have h1 : lo j γ j = γ j := ite_eq_left le_rfl
  have h2 : chF d m (lo j γ) (Pi.single j t) = GroupBasis.charZ m (γ j) t := by
    rw [← h1]
    exact GroupBasis.charF_single (mm := fun _ : Fin d => m) (lo j γ) j t
  rw [e, ← h2]
  exact GroupBasis.charF_add_right (mm := fun _ : Fin d => m) (lo j γ) _ _

theorem sum_Gam (g : (Fin d → ZMod m) → ℂ) (ξ : Fin d → ZMod m) (j : Fin d)
    (x : Fin d → ZMod m) :
    ∑ γ ∈ Gam ξ j, hatF g γ * chF d m γ x = delta g ξ j x * chF d m (hi ξ j) x := by
  rw [delta, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [chF_split hγ, mul_assoc]

theorem sum_Gam_sr (g : (Fin d → ZMod m) → ℂ) (ξ : Fin d → ZMod m) (j : Fin d)
    (x : Fin d → ZMod m) :
    ∑ γ ∈ Gam ξ j, hatF g γ * chF d m γ x =
      chF d m ξ x * (Wybor.sr ((j : ℕ) + 1) (fun y => g y * conj (chF d m ξ y)) x -
        Wybor.sr (j : ℕ) (fun y => g y * conj (chF d m ξ y)) x) := by
  rw [mul_sub, ← Wybor.suma_om ((j : ℕ) + 1) ξ g x, ← Wybor.suma_om (j : ℕ) ξ g x]
  set A := Finset.univ.filter
    (fun γ : Fin d → ZMod m => ∀ k : Fin d, (j : ℕ) + 1 ≤ (k : ℕ) → γ k = ξ k) with hA
  set B := Finset.univ.filter
    (fun γ : Fin d → ZMod m => ∀ k : Fin d, (j : ℕ) ≤ (k : ℕ) → γ k = ξ k) with hB
  have hBA : B ⊆ A := by
    intro γ hγ
    rw [hB, Finset.mem_filter] at hγ
    rw [hA, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun k hk => hγ.2 k (by omega)⟩
  have hΓ : Gam ξ j = A \ B := by
    ext γ
    simp only [Gam, hA, hB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun k hk => h1 k (Fin.lt_def.2 (by omega)), fun h3 => h2 (h3 j le_rfl)⟩
    · rintro ⟨h1, h2⟩
      have h3 : ∀ k, j < k → γ k = ξ k := fun k hk =>
        h1 k (by have := Fin.lt_def.1 hk; omega)
      refine ⟨h3, fun h4 => h2 fun k hk => ?_⟩
      rcases (Fin.le_def.2 hk).eq_or_lt with h5 | h5
      · rw [← h5]
        exact h4
      · exact h3 k h5
  rw [hΓ, Finset.sum_sdiff_eq_sub hBA]

theorem Dg_lt_eq (g : (Fin d → ZMod m) → ℂ) (ξ : Fin d → ZMod m) (j : Fin d)
    (x : Fin d → ZMod m) :
    Wybor.Dg (fun a b => a < b) g ξ j x =
      chF d m (hi ξ j) x * opD (ξ j).val (fun t => delta g ξ j (update x j t)) (x j) := by
  have hsl : (fun t => delta g ξ j (update x j t)) = fun t => ∑ γ ∈ Gam ξ j,
      (hatF g γ * chF d m (lo j γ) (update x j 0)) * GroupBasis.charZ m (γ j) t := by
    funext t
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [mul_assoc, ← chF_slice]
  rw [hsl, opD_suma, Finset.mul_sum]
  have e1 : ∀ γ ∈ Gam ξ j, chF d m (hi ξ j) x *
      ((hatF g γ * chF d m (lo j γ) (update x j 0)) *
        (if (γ j).val < (ξ j).val then GroupBasis.charZ m (γ j) (x j) else 0)) =
      if (γ j).val < (ξ j).val then hatF g γ * chF d m γ x else 0 := by
    intro γ hγ
    split_ifs
    · have e2 : chF d m (lo j γ) (update x j 0) * GroupBasis.charZ m (γ j) (x j) =
          chF d m (lo j γ) x := by
        rw [← chF_slice, update_eq_self]
      rw [chF_split hγ x, ← e2]
      ring
    · ring
  rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
  unfold Wybor.Dg
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext γ
  simp only [Gam, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun h => by rw [h] at h2; exact lt_irrefl _ h2⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩

theorem Dg_gt_eq (g : (Fin d → ZMod m) → ℂ) (ξ : Fin d → ZMod m) (j : Fin d)
    (x : Fin d → ZMod m) :
    Wybor.Dg (fun a b => b < a) g ξ j x =
      (∑ γ ∈ Gam ξ j, hatF g γ * chF d m γ x) - Wybor.Dg (fun a b => a < b) g ξ j x := by
  rw [eq_sub_iff_add_eq, add_comm]
  unfold Wybor.Dg
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext γ
    simp only [Gam, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, fun h => by rw [h] at h2; exact lt_irrefl _ h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; exact lt_irrefl _ h2⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne (fun h => h2 (ZMod.val_injective m h)) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
  · rw [Finset.disjoint_filter]
    rintro γ _ ⟨_, h1⟩ ⟨_, h2⟩
    omega

/-- (6.3) in global form: the square functions of `Δ_j^{ξ,±}` are bounded on `L^q`. -/
theorem rozmiar_glob (hVC : TorusVariation.VariationalCarleson) {r q : ℝ} (hr : 2 < r)
    (hq : r / (r - 1) < q) (hq2 : q ≤ 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d m : ℕ) [NeZero m]
    (g : (Fin d → ZMod m) → ℂ) (ξ : Fin d → ZMod m),
    ∑ x, (∑ j, ‖Wybor.Dg (fun a b => a < b) g ξ j x‖ ^ 2) ^ (q / 2) ≤ C * ∑ x, ‖g x‖ ^ q ∧
    ∑ x, (∑ j, ‖Wybor.Dg (fun a b => b < a) g ξ j x‖ ^ 2) ^ (q / 2) ≤ C * ∑ x, ‖g x‖ ^ q := by
  have hr0 : 0 < r := by linarith
  have hq1 : 1 < q := by
    refine lt_trans ?_ hq
    rw [one_lt_div (by linarith)]
    linarith
  obtain ⟨CM, hCM, hWm⟩ := majoranta hVC hr hq hq2
  obtain ⟨C', hC', hk⟩ := kwadratowe (r := r) hq1 hq2 hCM
  obtain ⟨b, hb0, hb⟩ := kwad_mart hq1
  refine ⟨2 * (1 + C') * b, by positivity, fun d m _ g ξ => ?_⟩
  obtain ⟨W, hW⟩ := hWm m
  set y : Fin d → (Fin d → ZMod m) → ℝ := fun j x =>
    W (fun t => delta g ξ j (update x j t)) (x j) with hy
  have hy0 : ∀ j x, 0 ≤ y j x := fun j x => hW.nonneg _ _
  have hnd : ∀ j x, ‖∑ γ ∈ Gam ξ j, hatF g γ * chF d m γ x‖ = ‖delta g ξ j x‖ := fun j x => by
    rw [sum_Gam, norm_mul, Wybor.norm_chF, mul_one]
  have hlt : ∀ j x, ‖Wybor.Dg (fun a b => a < b) g ξ j x‖ ≤ y j x := by
    intro j x
    rw [Dg_lt_eq, norm_mul, Wybor.norm_chF, one_mul]
    exact norm_opD_le hW hr0 _ _ (by have := (ξ j).val_lt; omega)
  have hgt : ∀ j x, ‖Wybor.Dg (fun a b => b < a) g ξ j x‖ ≤ ‖delta g ξ j x‖ + y j x := by
    intro j x
    rw [Dg_gt_eq]
    exact (norm_sub_le _ _).trans (add_le_add (hnd j x).le (hlt j x))
  have hY : ∑ x, (∑ j, y j x ^ 2) ^ (q / 2) ≤
      C' * ∑ x, (∑ j, ‖delta g ξ j x‖ ^ 2) ^ (q / 2) :=
    hk d m W hW (delta g ξ) (delta_dep g ξ)
  have hD : ∑ x, (∑ j, ‖delta g ξ j x‖ ^ 2) ^ (q / 2) ≤ b * ∑ x, ‖g x‖ ^ q := by
    have e1 : ∀ j x, ‖delta g ξ j x‖ =
        ‖Wybor.sr ((j : ℕ) + 1) (fun y => g y * conj (chF d m ξ y)) x -
          Wybor.sr (j : ℕ) (fun y => g y * conj (chF d m ξ y)) x‖ := fun j x => by
      rw [← hnd, sum_Gam_sr, norm_mul, Wybor.norm_chF, one_mul]
    have e2 : ∀ x, ‖g x * conj (chF d m ξ x)‖ = ‖g x‖ := fun x => by
      rw [norm_mul, RCLike.norm_conj, Wybor.norm_chF, mul_one]
    have h := hb d m fun y => g y * conj (chF d m ξ y)
    simp only [← e1, e2] at h
    exact h
  have hq20 : 0 ≤ q / 2 := by linarith
  have hD0 : 0 ≤ ∑ x, (∑ j, ‖delta g ξ j x‖ ^ 2) ^ (q / 2) :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have hG0 : 0 ≤ ∑ x, ‖g x‖ ^ q :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hbG : 0 ≤ b * ∑ x, ‖g x‖ ^ q := mul_nonneg hb0 hG0
  have hfin : 2 * (1 + C') * ∑ x, (∑ j, ‖delta g ξ j x‖ ^ 2) ^ (q / 2) ≤
      2 * (1 + C') * b * ∑ x, ‖g x‖ ^ q := by
    rw [mul_assoc _ b]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  constructor
  · have h1 : ∑ x, (∑ j, ‖Wybor.Dg (fun a b => a < b) g ξ j x‖ ^ 2) ^ (q / 2) ≤
        ∑ x, (∑ j, y j x ^ 2) ^ (q / 2) :=
      Finset.sum_le_sum fun x _ => Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hlt j x) 2) hq20
    refine (h1.trans hY).trans (le_trans ?_ hfin)
    exact mul_le_mul_of_nonneg_right (by linarith) hD0
  · have h1 : ∀ x, (∑ j, ‖Wybor.Dg (fun a b => b < a) g ξ j x‖ ^ 2) ^ (q / 2) ≤
        2 * ((∑ j, ‖delta g ξ j x‖ ^ 2) ^ (q / 2) + (∑ j, y j x ^ 2) ^ (q / 2)) := by
      intro x
      set A : ℝ := ∑ j, ‖delta g ξ j x‖ ^ 2 with hA
      set B : ℝ := ∑ j, y j x ^ 2 with hB
      have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : ∑ j, ‖Wybor.Dg (fun a b => b < a) g ξ j x‖ ^ 2 ≤ 2 * (A + B) := by
        rw [hA, hB, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        refine (pow_le_pow_left₀ (norm_nonneg _) (hgt j x) 2).trans ?_
        nlinarith [sq_nonneg (‖delta g ξ j x‖ - y j x)]
      have h3 : (2 : ℝ) ^ (q / 2) ≤ 2 := by
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (show q / 2 ≤ 1 by linarith)).trans ?_
        rw [Real.rpow_one]
      refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) h2 hq20).trans ?_
      rw [Real.mul_rpow (by norm_num) (add_nonneg hA0 hB0)]
      exact mul_le_mul h3 (Real.rpow_add_le_add_rpow hA0 hB0 hq20 (by linarith))
        (Real.rpow_nonneg (add_nonneg hA0 hB0) _) (by norm_num)
    refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_trans ?_ hfin)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    linarith

theorem Dg_lokalne (R : ℕ → ℕ → Prop) [DecidableRel R] {f g : (Fin d → ZMod m) → ℂ}
    {ξ x : Fin d → ZMod m} {j : Fin d} (h : ∀ y ∈ Wybor.kom (j : ℕ) x, f y = g y) :
    Wybor.Dg R f ξ j x = Wybor.Dg R g ξ j x := by
  rw [Wybor.Dg_eq, Wybor.Dg_eq]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Wybor.suma_om, Wybor.suma_om]
  unfold Wybor.sr
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun y hy => ?_))
  dsimp only
  rw [h y hy]

theorem s2_ogr (R : ℕ → ℕ → Prop) [DecidableRel R] {q C τ : ℝ} (hq0 : 0 < q) (hC : 0 ≤ C)
    (hτ : 0 ≤ τ) (f : (Fin d → ZMod m) → ℂ) (F : Finset (Fin d → ZMod m))
    (hf : ∀ x, ‖f x‖ ≤ if x ∈ F then 1 else 0) (P : Finset (Kafel d m))
    (h2 : ∀ p₀ : Kafel d m, (∃ p ∈ P, p ≤ p₀) → ((F ∩ p₀.S).card : ℝ) ≤ τ * p₀.S.card)
    (p₀ : Kafel d m) (ξ : Fin d → ZMod m)
    (hR : ∀ g : (Fin d → ZMod m) → ℂ,
      ∑ x, (∑ j, ‖Wybor.Dg R g ξ j x‖ ^ 2) ^ (q / 2) ≤ C * ∑ x, ‖g x‖ ^ q) :
    ∑ x ∈ p₀.S, (∑ j ∈ poziomy P p₀ ξ x, ‖Wybor.Dg R f ξ j x‖ ^ 2) ^ (q / 2) ≤
      C * (τ * p₀.S.card) := by
  have hq20 : 0 ≤ q / 2 := by linarith
  by_cases hex : ∃ p ∈ P, p ≤ p₀
  swap
  · have h0 : ∀ x, poziomy P p₀ ξ x = ∅ := fun x => by
      refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
      simp only [poziomy, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨p, hp, hle, _⟩ := hj
      exact hex ⟨p, hp, hle⟩
    rw [Finset.sum_eq_zero fun x _ => by
      rw [h0, Finset.sum_empty, Real.zero_rpow (by positivity)]]
    exact mul_nonneg hC (mul_nonneg hτ (Nat.cast_nonneg _))
  set g : (Fin d → ZMod m) → ℂ := fun x => if x ∈ p₀.S then f x else 0 with hg
  have hloc : ∀ x ∈ p₀.S, ∀ j ∈ poziomy P p₀ ξ x,
      Wybor.Dg R f ξ j x = Wybor.Dg R g ξ j x := by
    intro x _ j hj
    simp only [poziomy, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨p, _, hle, rfl, hh, hxp, _⟩ := hj
    refine Dg_lokalne R fun y hy => ?_
    have : y ∈ p.S := by
      rw [Wybor.mem_S_full hh]
      intro k hk
      rw [Wybor.mem_kom.1 hy k (Fin.lt_def.1 hk), (Wybor.mem_S_full hh).1 hxp k hk]
    exact (ite_eq_left (hle.1 this)).symm
  have h3 : ∑ x, ‖g x‖ ^ q ≤ ((F ∩ p₀.S).card : ℝ) := by
    have e : ((F ∩ p₀.S).card : ℝ) = ∑ x, if x ∈ F ∩ p₀.S then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [e]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ p₀.S
    · have e1 : g x = f x := ite_eq_left hx
      rw [e1]
      by_cases hxF : x ∈ F
      · rw [ite_eq_left (Finset.mem_inter.2 ⟨hxF, hx⟩)]
        have h4 := hf x
        rw [ite_eq_left hxF] at h4
        exact Real.rpow_le_one (norm_nonneg _) h4 hq0.le
      · have h4 := hf x
        rw [ite_eq_right hxF] at h4
        rw [le_antisymm h4 (norm_nonneg _), Real.zero_rpow hq0.ne']
        split_ifs <;> norm_num
    · have e1 : g x = 0 := ite_eq_right hx
      rw [e1, norm_zero, Real.zero_rpow hq0.ne']
      split_ifs <;> norm_num
  calc ∑ x ∈ p₀.S, (∑ j ∈ poziomy P p₀ ξ x, ‖Wybor.Dg R f ξ j x‖ ^ 2) ^ (q / 2)
      ≤ ∑ x ∈ p₀.S, (∑ j, ‖Wybor.Dg R g ξ j x‖ ^ 2) ^ (q / 2) := by
        refine Finset.sum_le_sum fun x hx => ?_
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hq20
        rw [Finset.sum_congr rfl fun j hj => by rw [hloc x hx j hj]]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ ∑ x, (∑ j, ‖Wybor.Dg R g ξ j x‖ ^ 2) ^ (q / 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
    _ ≤ C * ∑ x, ‖g x‖ ^ q := hR g
    _ ≤ C * (τ * p₀.S.card) := mul_le_mul_of_nonneg_left (h3.trans (h2 p₀ hex)) hC

/-- The size of a set of pairs in terms of the densities of the set `F` on which `f` is
supported. -/
theorem rozmiar (hVC : TorusVariation.VariationalCarleson) {r q : ℝ} (hr : 2 < r) (hq : r / (r - 1) < q)
    (hq2 : q ≤ 2) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (d m : ℕ) [NeZero m] (f : (Fin d → ZMod m) → ℂ)
    (F : Finset (Fin d → ZMod m)) (P : Finset (Kafel d m)) (τ : ℝ), 0 ≤ τ →
    (∀ x, ‖f x‖ ≤ if x ∈ F then 1 else 0) →
    (∀ p ∈ P, ((F ∩ p.Sst).card : ℝ) ≤ τ * p.Sst.card) →
    (∀ p₀ : Kafel d m, (∃ p ∈ P, p ≤ p₀) → ((F ∩ p₀.S).card : ℝ) ≤ τ * p₀.S.card) →
    SizeLE q P f ((A * τ) ^ (1 / q)) := by
  have hq1 : 1 < q := by
    refine lt_trans ?_ hq
    rw [one_lt_div (by linarith)]
    linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC, H⟩ := rozmiar_glob hVC hr hq hq2
  refine ⟨max 1 C, le_max_left _ _, fun d m _ f F P τ hτ hf h1 h2 => ?_⟩
  have hA : 0 ≤ max 1 C * τ := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hτ
  have hpow : ((max 1 C * τ) ^ (1 / q)) ^ q = max 1 C * τ := by
    rw [one_div, Real.rpow_inv_rpow hA hq0.ne']
  have hC2 : ∀ N : ℕ, C * (τ * N) ≤ ((max 1 C * τ) ^ (1 / q)) ^ q * N := fun N => by
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ) (Nat.cast_nonneg _)
  refine ⟨fun p hp => ?_, fun p₀ ξ _ => ?_, fun p₀ ξ _ => ?_⟩
  · rw [hpow]
    exact (s1_ogr f F hf p hq1.le).trans ((h1 p hp).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hτ (le_max_left _ _)) (Nat.cast_nonneg _)))
  · exact (s2_ogr (fun a b => a < b) hq0 hC hτ f F hf P h2 p₀ ξ
      fun g => (H d m g ξ).1).trans (hC2 _)
  · exact (s2_ogr (fun a b => b < a) hq0 hC hτ f F hf P h2 p₀ ξ
      fun g => (H d m g ξ).2).trans (hC2 _)

/-! ## Lemma 6.1 -/

/-- The points lying in some `S_p^*` on which the density of `g` exceeds `l`. -/
def bad (g : Finset (Fin d → ZMod m)) (l : ℝ) : Finset (Fin d → ZMod m) :=
  Finset.univ.filter fun x => ∃ p : Kafel d m, x ∈ p.Sst ∧ l * p.Sst.card < ((g ∩ p.Sst).card : ℝ)

/-- **Lemma 6.1** (weak type `(1,1)`). -/
theorem bad_card (g : Finset (Fin d → ZMod m)) {l : ℝ} (hl : 0 < l) :
    l * ((bad g l).card : ℝ) ≤ 14 * g.card := by
  classical
  set S : Finset (Kafel d m) :=
    Finset.univ.filter fun p => l * p.Sst.card < ((g ∩ p.Sst).card : ℝ) with hS
  set rk : Kafel d m → ℕ := fun p => (d - (p.j : ℕ)) * (2 * m + 1) + (2 * m - p.h) with hrk
  obtain ⟨T, hTS, hdis, hcov⟩ := pokrycie (fun p : Kafel d m => p.Sst) rk S
    fun p _ => p.S_nonempty.mono p.S_subset_Sst
  set big : Kafel d m → Finset (Fin d → ZMod m) :=
    fun p => Wybor.pas p.j p.z (arcBig m p.h p.i) with hbigdef
  have hbig : ∀ p, (big p).card ≤ 14 * p.Sst.card := by
    intro p
    have e : p.S.card = (arc m p.h p.i).card * (Wybor.pas p.j p.z {0}).card := by
      rw [Wybor.S_eq_pas, Wybor.card_pas]
    calc (big p).card = (arcBig m p.h p.i).card * (Wybor.pas p.j p.z {0}).card :=
          Wybor.card_pas _ _ _
      _ ≤ 14 * (arc m p.h p.i).card * (Wybor.pas p.j p.z {0}).card :=
          Nat.mul_le_mul_right _ (card_arcBig_le p.hne)
      _ = 14 * p.S.card := by rw [e, mul_assoc]
      _ ≤ 14 * p.Sst.card := Nat.mul_le_mul_left _ (Finset.card_le_card p.S_subset_Sst)
  have hh : ∀ p : Kafel d m, p.h ≤ 2 * m := fun p => by
    have h1 := p.two_pow_h_le
    have h2 := Nat.lt_two_pow_self (n := p.h)
    omega
  have hsub : ∀ p p' : Kafel d m, rk p ≤ rk p' → ¬ Disjoint p.Sst p'.Sst → p.Sst ⊆ big p' := by
    intro p p' hle hint
    obtain ⟨w, hw, hw'⟩ := Finset.not_disjoint_iff.1 hint
    have h1 := hh p
    have h2 := hh p'
    have hj : p'.j ≤ p.j := by
      by_contra hcon
      have hlt : (p.j : ℕ) < p'.j := Fin.lt_def.1 (not_le.1 hcon)
      have h3 : d - (p'.j : ℕ) + 1 ≤ d - (p.j : ℕ) := by
        have := p'.j.isLt
        omega
      have h4 := Nat.mul_le_mul_right (2 * m + 1) h3
      rw [Nat.add_mul, Nat.one_mul] at h4
      simp only [hrk] at hle
      omega
    intro x hx
    rw [hbigdef]
    dsimp only
    rw [Wybor.mem_pas]
    rw [Kafel.mem_Sst] at hx hw hw'
    rcases hj.lt_or_eq with hlt | heq
    · have h3 : ∀ k ≤ p'.j, x k = w k := fun k hk => by
        rw [hx.1 k (hk.trans_lt hlt), hw.1 k (hk.trans_lt hlt)]
      refine ⟨fun k hk => (h3 k hk.le).trans (hw'.1 k hk), ?_⟩
      refine arcStar_subset_arcBig_self p'.i_lt ?_
      rw [h3 _ le_rfl]
      exact hw'.2
    · have hhh : p'.h ≤ p.h := by
        simp only [hrk] at hle
        rw [heq] at hle
        omega
      have hz : ∀ k, k < p'.j → p.z k = p'.z k := fun k hk => by
        rw [← hw.1 k (heq ▸ hk), ← hw'.1 k hk]
      refine ⟨fun k hk => (hx.1 k (heq ▸ hk)).trans (hz k hk), ?_⟩
      have hint' : (arcStar m p.h p.i ∩ arcStar m p'.h p'.i).Nonempty := by
        refine ⟨w p.j, Finset.mem_inter.2 ⟨hw.2, ?_⟩⟩
        have h5 := hw'.2
        rwa [heq] at h5
      rw [heq]
      exact arcStar_subset_arcBig hhh p'.i_lt p.hne hint' hx.2
  have hcover : bad g l ⊆ T.biUnion big := by
    intro x hx
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨p, hxp, hp⟩ := hx
    obtain ⟨p', hp'T, hle, hint⟩ :=
      hcov p (by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hp⟩)
    exact Finset.mem_biUnion.2 ⟨p', hp'T, hsub p p' hle hint hxp⟩
  have h1 : (bad g l).card ≤ 14 * ∑ p ∈ T, p.Sst.card := by
    refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => hbig p
  have h2 : l * ∑ p ∈ T, (p.Sst.card : ℝ) ≤ g.card := by
    have h3 : ∑ p ∈ T, (g ∩ p.Sst).card ≤ g.card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card (Finset.biUnion_subset.2 fun p _ => Finset.inter_subset_left)
      · intro a ha b hb hab
        exact (hdis ha hb hab).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (g := fun p => ((g ∩ p.Sst).card : ℝ)) fun p hp => ?_) ?_
    · have h4 := hTS hp
      rw [hS, Finset.mem_filter] at h4
      exact h4.2.le
    · exact_mod_cast h3
  have h5 : ((bad g l).card : ℝ) ≤ 14 * ∑ p ∈ T, (p.Sst.card : ℝ) := by exact_mod_cast h1
  have h6 := mul_le_mul_of_nonneg_left h5 hl.le
  linarith

theorem bad_half (g : Finset (Fin d → ZMod m)) {e h : ℝ} (he : (g.card : ℝ) = e) (he0 : 0 < e)
    (hh : 0 < h) : ((bad g (28 * (e / h))).card : ℝ) ≤ h / 2 := by
  have h1 := bad_card g (show 0 < 28 * (e / h) by positivity)
  rw [he] at h1
  set B : ℝ := ((bad g (28 * (e / h))).card : ℝ)
  have h2 : 14 * e * (2 * B) ≤ 14 * e * h := by
    have h3 := mul_le_mul_of_nonneg_right h1 hh.le
    have e1 : 28 * (e / h) * B * h = 14 * e * (2 * B) := by
      field_simp
      ring
    linarith
  have h4 := le_of_mul_le_mul_left h2 (by positivity)
  linarith

/-! ## Iteration and small computations -/

theorem iteracja {X : Type*} [DecidableEq X] {α N C₀ C₁ : ℝ} (hα : 0 < α) (hN : 0 ≤ N)
    (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (R : Finset X → ℝ → Prop)
    (mono : ∀ H b b', R H b → b ≤ b' → R H b')
    (maly : ∀ H : Finset X, (H.card : ℝ) ≤ N → R H (C₀ * (H.card : ℝ) ^ α))
    (krok : ∀ H : Finset X, N < H.card → ∃ H' ⊆ H, (H.card : ℝ) ≤ 2 * H'.card ∧
      ∀ b, R (H \ H') b → R H (C₁ * (H.card : ℝ) ^ α + b)) (H : Finset X) :
    R H ((C₀ + C₁ / (1 - (2 : ℝ) ^ (-α))) * (H.card : ℝ) ^ α) := by
  have h2 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h20 : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
  have hD : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith
  set B : ℝ := C₀ + C₁ / (1 - (2 : ℝ) ^ (-α)) with hB
  have hB0 : 0 ≤ B := add_nonneg h0 (div_nonneg h1 hD.le)
  have hBC : C₁ ≤ B * (1 - (2 : ℝ) ^ (-α)) := by
    rw [hB, add_mul, div_mul_cancel₀ _ hD.ne']
    exact le_add_of_nonneg_left (mul_nonneg h0 hD.le)
  induction H using Finset.strongInduction with
  | _ H ih => ?_
  have hX : 0 ≤ (H.card : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hH : (H.card : ℝ) ≤ N
  · refine mono _ _ _ (maly H hH) (mul_le_mul_of_nonneg_right ?_ hX)
    exact le_add_of_nonneg_right (div_nonneg h1 hD.le)
  obtain ⟨H', hsub, hc, hstep⟩ := krok H (not_le.1 hH)
  have hpos : (0 : ℝ) < H.card := hN.trans_lt (not_le.1 hH)
  have hne : H'.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < H'.card := by linarith
    exact_mod_cast this
  have hlt : H \ H' ⊂ H := Finset.sdiff_ssubset hsub hne
  refine mono _ _ _ (hstep _ (ih _ hlt)) ?_
  have hcard : ((H \ H').card : ℝ) ≤ H.card / 2 := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    linarith
  have h3 : ((H \ H').card : ℝ) ^ α ≤ (H.card : ℝ) ^ α * (2 : ℝ) ^ (-α) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hα.le).trans (le_of_eq ?_)
    rw [Real.div_rpow hpos.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
  have h4 := mul_le_mul_of_nonneg_left h3 hB0
  have h5 := mul_le_mul_of_nonneg_right hBC hX
  nlinarith

theorem przesun {a b β θ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hβ : 0 < β) (h : β ≤ θ) :
    a ^ θ * b ^ (1 - θ) ≤ a ^ β * b ^ (1 - β) := by
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (hβ.trans_le h).ne', Real.zero_rpow hβ.ne', zero_mul, zero_mul]
  have hb := h0.trans_le hab
  have e1 : a ^ θ = a ^ β * a ^ (θ - β) := by
    rw [← Real.rpow_add h0]
    congr 1
    ring
  have e2 : b ^ (1 - β) = b ^ (θ - β) * b ^ (1 - θ) := by
    rw [← Real.rpow_add hb]
    congr 1
    ring
  rw [e1, e2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow h0.le hab (sub_nonneg.2 h)) (Real.rpow_nonneg hb.le _))
    (Real.rpow_nonneg h0.le _)

theorem mul_div_rpow {φ h : ℝ} (hφ : 0 ≤ φ) (hh : 0 < h) (t : ℝ) :
    h * (φ / h) ^ t = φ ^ t * h ^ (1 - t) := by
  rw [Real.div_rpow hφ hh.le, Real.rpow_sub hh, Real.rpow_one]
  ring

theorem sq_sum_le (f : (Fin d → ZMod m) → ℂ) (F : Finset (Fin d → ZMod m))
    (hf : ∀ x, ‖f x‖ ≤ if x ∈ F then 1 else 0) : ∑ x, ‖f x‖ ^ 2 ≤ (F.card : ℝ) := by
  have e : (F.card : ℝ) = ∑ x, if x ∈ F then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [e]
  refine Finset.sum_le_sum fun x _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (hf x) 2).trans (le_of_eq ?_)
  split_ifs <;> norm_num

theorem densLE_of (L : Lin d m J s) (p : Kafel d m) (δ : ℝ)
    (h : ∀ p', p ≤ p' → ((p'.S ∩ L.E).card : ℝ) ≤ δ ^ s * p'.S.card) : DensLE L p δ := by
  intro p' hp'
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ => ?_) ?_
  · refine le_trans ?_ (L.wle x)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact h p' hp'

theorem wyp_gora {P : Finset (Kafel d m)} (h : ∀ p ∈ P, ∀ q, p ≤ q → q ∈ P) : Wypukly P :=
  fun p hp _ _ q hpq _ => h p hp q hpq

end SlabyTyp

open SlabyTyp

/-- **Proposition 6.2**. -/
theorem slaby_gt (hVC : TorusVariation.VariationalCarleson) {p r : ℝ} (hp : 2 < p)
    (hr : 2 < r) : Slaby p r := by
  have hr0 : 0 < r := by linarith
  have hs2 : r / (r - 1) < 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hs0 : 0 < r / (r - 1) := div_pos hr0 (by linarith)
  obtain ⟨CT, hCT, hDT⟩ : ∃ C : ℝ, 0 ≤ C ∧ DrzewoOsz r 2 C := drzewo_VC hVC hr hs2 le_rfl
  obtain ⟨A, hA1, hA⟩ := rozmiar hVC hr hs2 le_rfl
  obtain ⟨t, ht2, htp, htr⟩ : ∃ t : ℝ, 2 < t ∧ t < p ∧ t < r := by
    obtain ⟨t, h1, h2⟩ := exists_between (lt_min hp hr)
    exact ⟨t, h1, h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / t := ⟨_, rfl⟩
  have hθr : 1 / r < θ := hθ ▸ one_div_lt_one_div_of_lt (by linarith) htr
  have hθ2 : θ < 1 / 2 := hθ ▸ one_div_lt_one_div_of_lt two_pos ht2
  have hpθ : 1 / p < θ := hθ ▸ one_div_lt_one_div_of_lt (by linarith) htp
  have hθ0 : 0 < θ := lt_trans (by positivity) hθr
  have hA0 : 0 ≤ A * 1 := by linarith
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : ℝ, σ = (A * 1) ^ (1 / (2 : ℝ)) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ₀ := hσ₀ ▸ Real.rpow_nonneg hA0 _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 36 * CT * stalaT r θ * σ₀ ^ (1 - 2 * θ) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCT)
      (stalaT_nonneg (Suma.wykl hr hθr) (by linarith))) (Real.rpow_nonneg hσ0 _)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 / p := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]
    exact one_div_pos.2 (by linarith)
  have h2α : 0 < 1 - (2 : ℝ) ^ (-α) := by
    have : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith
  have h196 : 0 ≤ (196 : ℝ) ^ θ := Real.rpow_nonneg (by norm_num) _
  refine ⟨K + K * 196 ^ θ / (1 - (2 : ℝ) ^ (-α)),
    add_nonneg hK0 (div_nonneg (mul_nonneg hK0 h196) h2α.le), fun d m J _ hm L Fs f hf => ?_⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (L.E.card : ℝ) := ⟨_, rfl⟩
  rw [← he, ← hα]
  rcases Nat.eq_zero_or_pos L.E.card with h0 | h0
  · have h1 : form L .univ f = 0 := by
      unfold form
      rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]
    have h2 : 0 ≤ e := he ▸ Nat.cast_nonneg _
    rw [h1, norm_zero]
    exact mul_nonneg (mul_nonneg (add_nonneg hK0 (div_nonneg (mul_nonneg hK0 h196) h2α.le))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg h2 _)
  have he0 : 0 < e := by
    rw [he]
    exact_mod_cast h0
  have key : ∀ (P₀ : Finset (Kafel d m)) (g : (Fin d → ZMod m) → ℂ)
      (H : Finset (Fin d → ZMod m)) (η : ℝ), Wypukly P₀ → 0 < η → η ≤ 1 →
      (∀ p ∈ P₀, ((p.S ∩ L.E).card : ℝ) ≤ η * p.S.card) →
      (∀ p ∈ P₀, DensLE L p (η ^ (1 / (r / (r - 1))))) →
      (∀ x, ‖g x‖ ≤ if x ∈ H then 1 else 0) → SizeLE 2 P₀ g σ₀ →
      ‖form L P₀ g‖ ≤ K * η ^ θ * (H.card : ℝ) ^ θ * e ^ (1 - θ) := by
    intro P₀ g H η hP hη hη1 hsp hd hg hs
    have h := suma_theta hr two_pos le_rfl hCT hθr hθ2 hDT hm L g P₀ hP hη hη1
      (Real.rpow_nonneg hη.le _) hσ0 hsp hd hs
    have hηθ : η ^ (1 / r) * (η ^ (1 / (r / (r - 1)))) ^ (1 - r / (r - 1) * (1 - θ)) = η ^ θ := by
      rw [← Real.rpow_mul hη.le, ← Real.rpow_add hη]
      congr 1
      have h1 : r - 1 ≠ 0 := by
        intro h
        linarith
      field_simp
      ring
    rw [← he] at h
    have e1 : 36 * CT * stalaT r θ * η ^ (1 / r) *
        (η ^ (1 / (r / (r - 1)))) ^ (1 - r / (r - 1) * (1 - θ)) * σ₀ ^ (1 - 2 * θ) *
        (∑ x, ‖g x‖ ^ 2) ^ θ * e ^ (1 - θ) = K * η ^ θ * (∑ x, ‖g x‖ ^ 2) ^ θ * e ^ (1 - θ) := by
      rw [← hηθ, hK]
      ring
    rw [e1] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hK0 (Real.rpow_nonneg hη.le _))) (Real.rpow_nonneg he0.le _))
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_sum_le g H hg) hθ0.le
  have main := iteracja (X := Fin d → ZMod m) (α := α) (N := e) (C₀ := K * e ^ (1 - α))
    (C₁ := K * 196 ^ θ * e ^ (1 - α)) hα0 he0.le
    (mul_nonneg hK0 (Real.rpow_nonneg he0.le _))
    (mul_nonneg (mul_nonneg hK0 h196) (Real.rpow_nonneg he0.le _))
    (fun H b => ∀ g : (Fin d → ZMod m) → ℂ, (∀ x, ‖g x‖ ≤ if x ∈ H then 1 else 0) →
      ‖form L .univ g‖ ≤ b)
    (fun H b b' h hb g hg => (h g hg).trans hb) ?_ ?_ Fs
  · refine (main f hf).trans (le_of_eq ?_)
    ring
  · intro H hH g hg
    have h1 : ∀ p : Kafel d m, ((H ∩ p.Sst).card : ℝ) ≤ 1 * p.Sst.card := fun p => by
      rw [one_mul]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have h2 : ∀ p : Kafel d m, ((H ∩ p.S).card : ℝ) ≤ 1 * p.S.card := fun p => by
      rw [one_mul]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have h3 : ∀ p : Kafel d m, ((p.S ∩ L.E).card : ℝ) ≤ 1 * p.S.card := fun p => by
      rw [one_mul]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have hs := hA d m g H .univ 1 zero_le_one hg (fun p _ => h1 p) (fun p _ => h2 p)
    rw [← hσ₀] at hs
    have h := key .univ g H 1 (wyp_gora fun _ _ q _ => Finset.mem_univ q) one_pos le_rfl
      (fun p _ => h3 p)
      (fun p _ => densLE_of L p _ fun p' _ => by
        rw [Real.one_rpow, Real.one_rpow]
        exact h3 p') hg hs
    rw [Real.one_rpow, mul_one] at h
    have h4 := przesun (a := (H.card : ℝ)) (b := e) (β := α) (θ := θ) (Nat.cast_nonneg _) hH hα0
      (hα ▸ hpθ.le)
    refine h.trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h4 hK0).trans (le_of_eq ?_)
    ring
  · intro H hH
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (H.card : ℝ) := ⟨_, rfl⟩
    rw [← hn] at hH ⊢
    have hn0 : 0 < n := he0.trans hH
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = e / n := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := hρ ▸ div_pos he0 hn0
    have hρn : ρ * n = e := by
      rw [hρ]
      exact div_mul_cancel₀ _ hn0.ne'
    have hBad : ((bad L.E (28 * ρ)).card : ℝ) ≤ n / 2 :=
      hρ ▸ bad_half L.E he.symm he0 hn0
    refine ⟨H \ bad L.E (28 * ρ), Finset.sdiff_subset, ?_, fun b hb g hg => ?_⟩
    · have h1 : n ≤ ((H \ bad L.E (28 * ρ)).card : ℝ) + (bad L.E (28 * ρ)).card := by
        rw [hn]
        exact_mod_cast Finset.card_le_card_sdiff_add_card (s := H) (t := bad L.E (28 * ρ))
      linarith
    obtain ⟨H', hH'⟩ : ∃ H' : Finset (Fin d → ZMod m), H' = H \ bad L.E (28 * ρ) := ⟨_, rfl⟩
    rw [← hH'] at hb
    have hH'H : H' ⊆ H := hH' ▸ Finset.sdiff_subset
    set g1 : (Fin d → ZMod m) → ℂ := fun x => if x ∈ H' then g x else 0 with hg1def
    set g2 : (Fin d → ZMod m) → ℂ := fun x => if x ∈ H' then 0 else g x with hg2def
    have hsum : g = fun x => g1 x + g2 x := by
      funext x
      simp only [hg1def, hg2def]
      split_ifs <;> simp
    have hg1 : ∀ x, ‖g1 x‖ ≤ if x ∈ H' then 1 else 0 := by
      intro x
      simp only [hg1def]
      split_ifs with h
      · have h1 := hg x
        rwa [ite_eq_left (hH'H h)] at h1
      · rw [norm_zero]
    have hg2 : ∀ x, ‖g2 x‖ ≤ if x ∈ H \ H' then 1 else 0 := by
      intro x
      simp only [hg2def]
      by_cases h : x ∈ H'
      · rw [ite_eq_left h, norm_zero]
        split_ifs <;> norm_num
      · rw [ite_eq_right h]
        have e2 : (x ∈ H \ H') = (x ∈ H) := by
          rw [Finset.mem_sdiff]
          exact propext (and_iff_left h)
        simp only [e2]
        exact hg x
    have h1 : ‖form L .univ g1‖ ≤ K * 196 ^ θ * e ^ (1 - α) * n ^ α := by
      set P₀ : Finset (Kafel d m) := Finset.univ.filter fun p => (p.Sst ∩ H').Nonempty with hP₀
      have hup : ∀ p ∈ P₀, ∀ q, p ≤ q → q ∈ P₀ := by
        intro p hp q hpq
        rw [hP₀, Finset.mem_filter] at hp ⊢
        obtain ⟨y, hy⟩ := hp.2
        rw [Finset.mem_inter] at hy
        exact ⟨Finset.mem_univ _, y, Finset.mem_inter.2 ⟨Kafel.Sst_mono hpq hy.1, hy.2⟩⟩
      have hzero : ∀ p, p ∉ P₀ → ∀ (M : ℕ), ∀ x ∈ L.E, Tp g1 p M x = 0 := by
        intro p hp M x _
        refine Tp_eq_zero g1 p (locf_zero g1 H' hg1 p ?_) M x
        refine Finset.not_nonempty_iff_eq_empty.1 fun h => hp ?_
        rw [hP₀, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h⟩
      rw [form_ogr L g1 P₀ hzero]
      obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min 1 (196 * ρ) := ⟨_, rfl⟩
      have hη0 : 0 < η := hη ▸ lt_min one_pos (by positivity)
      have hη1 : η ≤ 1 := hη ▸ min_le_left _ _
      have hdens : ∀ p ∈ P₀, ((p.S ∩ L.E).card : ℝ) ≤ η * p.S.card := by
        intro p hp
        have ha : ((p.S ∩ L.E).card : ℝ) ≤ 1 * p.S.card := by
          rw [one_mul]
          exact_mod_cast Finset.card_le_card Finset.inter_subset_left
        have hb' : ((p.S ∩ L.E).card : ℝ) ≤ 196 * ρ * p.S.card := by
          rw [hP₀, Finset.mem_filter] at hp
          obtain ⟨y, hy⟩ := hp.2
          rw [Finset.mem_inter, hH', Finset.mem_sdiff] at hy
          have h28 : ((L.E ∩ p.Sst).card : ℝ) ≤ 28 * ρ * p.Sst.card := by
            refine not_lt.1 fun h => hy.2.2 ?_
            rw [bad, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, p, hy.1, h⟩
          have h3 : ((p.S ∩ L.E).card : ℝ) ≤ ((L.E ∩ p.Sst).card : ℝ) := by
            refine Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_)
            rw [Finset.mem_inter] at hz ⊢
            exact ⟨hz.2, p.S_subset_Sst hz.1⟩
          have h4 : (p.Sst.card : ℝ) ≤ 7 * p.S.card := by exact_mod_cast p.card_Sst_le
          have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 28 * ρ by positivity)
          linarith
        rw [hη, min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
        exact le_min ha hb'
      have h1 : ∀ p ∈ P₀, ((H' ∩ p.Sst).card : ℝ) ≤ 1 * p.Sst.card := fun p _ => by
        rw [one_mul]
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have h2 : ∀ p₀ : Kafel d m, (∃ p ∈ P₀, p ≤ p₀) →
          ((H' ∩ p₀.S).card : ℝ) ≤ 1 * p₀.S.card := fun p _ => by
        rw [one_mul]
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have hs := hA d m g1 H' P₀ 1 zero_le_one hg1 h1 h2
      rw [← hσ₀] at hs
      have h := key P₀ g1 H' η (wyp_gora hup) hη0 hη1 hdens
        (fun p hp => densLE_of L p _ fun p' hp' => by
          rw [one_div, Real.rpow_inv_rpow hη0.le hs0.ne']
          exact hdens p' (hup p hp p' hp')) hg1 hs
      have hcard : (H'.card : ℝ) ≤ n := hn ▸ Nat.cast_le.2 (Finset.card_le_card hH'H)
      have h3 : η ^ θ ≤ (196 : ℝ) ^ θ * ρ ^ θ := by
        rw [← Real.mul_rpow (by norm_num) hρ0.le]
        exact Real.rpow_le_rpow hη0.le (hη ▸ min_le_right _ _) hθ0.le
      have h4 : (H'.card : ℝ) ^ θ ≤ n ^ θ := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hθ0.le
      have h5 : ρ ^ θ * n ^ θ = e ^ θ := by rw [← Real.mul_rpow hρ0.le hn0.le, hρn]
      have h6 : e ^ θ * e ^ (1 - θ) = e := by
        rw [← Real.rpow_add he0, add_sub_cancel, Real.rpow_one]
      have h7 : e ≤ e ^ (1 - α) * n ^ α := by
        have h8 : e ^ α * e ^ (1 - α) = e := by
          rw [← Real.rpow_add he0, add_sub_cancel, Real.rpow_one]
        calc e = e ^ (1 - α) * e ^ α := by rw [mul_comm, h8]
          _ ≤ e ^ (1 - α) * n ^ α :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he0.le hH.le hα0.le)
                (Real.rpow_nonneg he0.le _)
      have h9 : K * η ^ θ * (H'.card : ℝ) ^ θ * e ^ (1 - θ) ≤
          K * (196 ^ θ * ρ ^ θ) * n ^ θ * e ^ (1 - θ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg he0.le _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hK0) h4
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (mul_nonneg hK0 (mul_nonneg h196 (Real.rpow_nonneg hρ0.le _)))
      have h10 : K * (196 ^ θ * ρ ^ θ) * n ^ θ * e ^ (1 - θ) = K * 196 ^ θ * e := by
        have : K * (196 ^ θ * ρ ^ θ) * n ^ θ * e ^ (1 - θ) =
            K * 196 ^ θ * ((ρ ^ θ * n ^ θ) * e ^ (1 - θ)) := by ring
        rw [this, h5, h6]
      refine (h.trans (h9.trans_eq h10)).trans ?_
      rw [mul_assoc (K * 196 ^ θ)]
      exact mul_le_mul_of_nonneg_left h7 (mul_nonneg hK0 h196)
    rw [hsum, form_add]
    exact (norm_add_le _ _).trans (add_le_add h1 (hb g2 hg2))

/-- **Proposition 6.3** (with a finite, large `r` instead of `r = ∞`). -/
theorem slaby_lt (hVC : TorusVariation.VariationalCarleson) {p : ℝ} (h1 : 1 < p)
    (h2 : p < 2) : ∃ R : ℝ, ∀ r ≥ R, Slaby p r := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 + p) / 2 := ⟨_, rfl⟩
  have hq1 : 1 < q := by linarith
  have hqp : q < p := by linarith
  have hq2 : q < 2 := by linarith
  have hq0 : 0 < q := by linarith
  have hpq : 0 < 1 / q - 1 / p := sub_pos.2 (one_div_lt_one_div_of_lt hq0 hqp)
  have h2q : 0 < 2 / q - 1 := by
    rw [sub_pos, one_lt_div hq0]
    exact hq2
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min ((1 / q - 1 / p) / (2 / q - 1)) (1 / 4) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := hθ ▸ lt_min (div_pos hpq h2q) (by norm_num)
  have hθ4 : θ ≤ 1 / 4 := hθ ▸ min_le_right _ _
  have hθp : 1 / p ≤ θ + (1 - 2 * θ) / q := by
    have h3 : θ * (2 / q - 1) ≤ 1 / q - 1 / p :=
      (le_div_iff₀ h2q).1 (hθ ▸ min_le_left _ _)
    have e : θ + (1 - 2 * θ) / q = 1 / q - θ * (2 / q - 1) := by ring
    linarith
  refine ⟨2 / θ + q / (q - 1) + 1, fun r hr => ?_⟩
  have hqq : 0 < q / (q - 1) := div_pos hq0 (by linarith)
  have h8 : 8 ≤ 2 / θ := by
    rw [le_div_iff₀ hθ0]
    linarith
  have hr2 : 2 < r := by linarith
  have hr0 : 0 < r := by linarith
  have hrq : r / (r - 1) < q := by
    have h3 : q < r * (q - 1) := (div_lt_iff₀ (by linarith)).1 (by linarith)
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hθr : 1 / r < θ := by
    have h3 : 2 < r * θ := (div_lt_iff₀ hθ0).1 (by linarith)
    rw [div_lt_iff₀ hr0]
    linarith
  have hθ2 : θ < 1 / 2 := by linarith
  have hs0 : 0 < r / (r - 1) := div_pos hr0 (by linarith)
  obtain ⟨CT, hCT, hDT⟩ : ∃ C : ℝ, 0 ≤ C ∧ DrzewoOsz r q C := drzewo_VC hVC hr2 hrq hq2.le
  obtain ⟨A, hA1, hA⟩ := rozmiar hVC hr2 hrq hq2.le
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 - 2 * θ) / q := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := hκ ▸ div_nonneg (by linarith) hq0.le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 36 * CT * stalaT r θ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg (by norm_num) hCT)
      (stalaT_nonneg (Suma.wykl hr2 hθr) (by linarith))
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 - 1 / p := ⟨_, rfl⟩
  have hp12 : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt (by linarith) h2
  have hp11 : 1 / p < 1 := (div_lt_one (by linarith)).2 h1
  have hα0 : 0 < α := by linarith
  have h2α : 0 < 1 - (2 : ℝ) ^ (-α) := by
    have : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith
  have hAκ : 0 ≤ A ^ κ := Real.rpow_nonneg hA0 _
  have h196 : 0 ≤ (196 * A) ^ κ := Real.rpow_nonneg (by linarith) _
  have hCC : 0 ≤ K * A ^ κ + K * (196 * A) ^ κ / (1 - (2 : ℝ) ^ (-α)) :=
    add_nonneg (mul_nonneg hK0 hAκ) (div_nonneg (mul_nonneg hK0 h196) h2α.le)
  refine ⟨K * A ^ κ + K * (196 * A) ^ κ / (1 - (2 : ℝ) ^ (-α)), hCC,
    fun d m J _ hm L Fs f hf => ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = (Fs.card : ℝ) := ⟨_, rfl⟩
  rw [← hφ, ← hα]
  rcases Nat.eq_zero_or_pos Fs.card with h0 | h0
  · have hf0 : f = fun _ => 0 := by
      funext x
      have h3 := hf x
      rw [Finset.card_eq_zero.1 h0, ite_eq_right (Finset.notMem_empty x)] at h3
      exact norm_le_zero_iff.1 h3
    have h3 : form L .univ f = 0 :=
      form_zero_of L f .univ fun p _ M x _ => by
        rw [hf0]
        exact Tp_zero p M x
    have h4 : 0 ≤ φ := hφ ▸ Nat.cast_nonneg _
    rw [h3, norm_zero]
    exact mul_nonneg (mul_nonneg hCC (Real.rpow_nonneg h4 _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hφ0 : 0 < φ := by
    rw [hφ]
    exact_mod_cast h0
  have key : ∀ (H : Finset (Fin d → ZMod m)) (P₀ : Finset (Kafel d m)) (τ : ℝ), Wypukly P₀ →
      0 ≤ τ → (∀ p ∈ P₀, ((Fs ∩ p.Sst).card : ℝ) ≤ τ * p.Sst.card) →
      (∀ p₀ : Kafel d m, (∃ p ∈ P₀, p ≤ p₀) → ((Fs ∩ p₀.S).card : ℝ) ≤ τ * p₀.S.card) →
      ‖form (restr L H) P₀ f‖ ≤ K * (A * τ) ^ κ * φ ^ θ * (H.card : ℝ) ^ (1 - θ) := by
    intro H P₀ τ hP hτ hs1 hs2
    have hsp : ∀ p : Kafel d m, ((p.S ∩ (restr L H).E).card : ℝ) ≤ 1 * p.S.card := fun p => by
      rw [one_mul]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have hAτ : 0 ≤ A * τ := mul_nonneg hA0 hτ
    have h := suma_theta hr2 hq0 hq2.le hCT hθr hθ2 hDT hm (restr L H) f P₀ hP one_pos le_rfl
      zero_le_one (Real.rpow_nonneg hAτ (1 / q)) (fun p _ => hsp p)
      (fun p _ => densLE_of (restr L H) p 1 fun p' _ => by
        rw [Real.one_rpow]
        exact hsp p') (hA d m f Fs P₀ τ hτ hf hs1 hs2)
    have e1 : ((A * τ) ^ (1 / q)) ^ (1 - 2 * θ) = (A * τ) ^ κ := by
      rw [← Real.rpow_mul hAτ, hκ]
      congr 1
      ring
    have e2 : (restr L H).E = H := rfl
    rw [Real.one_rpow, mul_one, Real.one_rpow, mul_one, e1, e2, ← hK] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg hK0 (Real.rpow_nonneg hAτ _))) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (hφ ▸ sq_sum_le f Fs hf) hθ0.le
  have main := iteracja (X := Fin d → ZMod m) (α := α) (N := φ) (C₀ := K * A ^ κ * φ ^ (1 / p))
    (C₁ := K * (196 * A) ^ κ * φ ^ (1 / p)) hα0 hφ0.le
    (mul_nonneg (mul_nonneg hK0 hAκ) (Real.rpow_nonneg hφ0.le _))
    (mul_nonneg (mul_nonneg hK0 h196) (Real.rpow_nonneg hφ0.le _))
    (fun H b => ‖form (restr L H) .univ f‖ ≤ b)
    (fun H b b' h hb => le_trans h hb) ?_ ?_ L.E
  · rw [restr_self] at main
    refine main.trans (le_of_eq ?_)
    ring
  · intro H hH
    have h3 : ∀ p : Kafel d m, ((Fs ∩ p.Sst).card : ℝ) ≤ 1 * p.Sst.card := fun p => by
      rw [one_mul]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have h4 : ∀ p : Kafel d m, ((Fs ∩ p.S).card : ℝ) ≤ 1 * p.S.card := fun p => by
      rw [one_mul]
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have h := key H .univ 1 (wyp_gora fun _ _ q _ => Finset.mem_univ q) zero_le_one
      (fun p _ => h3 p) (fun p _ => h4 p)
    rw [mul_one] at h
    have h5 := przesun (a := (H.card : ℝ)) (b := φ) (β := α) (θ := 1 - θ) (Nat.cast_nonneg _) hH
      hα0 (by linarith)
    rw [sub_sub_cancel, show 1 - α = 1 / p by linarith] at h5
    refine h.trans ?_
    have e1 : K * A ^ κ * φ ^ θ * (H.card : ℝ) ^ (1 - θ) =
        K * A ^ κ * ((H.card : ℝ) ^ (1 - θ) * φ ^ θ) := by ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left h5 (mul_nonneg hK0 hAκ)).trans (le_of_eq ?_)
    ring
  · intro H hH
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (H.card : ℝ) := ⟨_, rfl⟩
    rw [← hn] at hH ⊢
    have hn0 : 0 < n := hφ0.trans hH
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = φ / n := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := hρ ▸ div_pos hφ0 hn0
    have hρ1 : ρ ≤ 1 := hρ ▸ (div_le_one hn0).2 hH.le
    have hBad : ((bad Fs (28 * ρ)).card : ℝ) ≤ n / 2 := hρ ▸ bad_half Fs hφ.symm hφ0 hn0
    refine ⟨H \ bad Fs (28 * ρ), Finset.sdiff_subset, ?_, fun b hb => ?_⟩
    · have h3 : n ≤ ((H \ bad Fs (28 * ρ)).card : ℝ) + (bad Fs (28 * ρ)).card := by
        rw [hn]
        exact_mod_cast Finset.card_le_card_sdiff_add_card (s := H) (t := bad Fs (28 * ρ))
      linarith
    obtain ⟨H', hH'⟩ : ∃ H' : Finset (Fin d → ZMod m), H' = H \ bad Fs (28 * ρ) := ⟨_, rfl⟩
    rw [← hH'] at hb
    have hH'H : H' ⊆ H := hH' ▸ Finset.sdiff_subset
    have h3 : ‖form (restr L H') .univ f‖ ≤ K * (196 * A) ^ κ * φ ^ (1 / p) * n ^ α := by
      set P₀ : Finset (Kafel d m) := Finset.univ.filter fun p => (p.S ∩ H').Nonempty with hP₀
      have hup : ∀ p ∈ P₀, ∀ q, p ≤ q → q ∈ P₀ := by
        intro p hp q hpq
        rw [hP₀, Finset.mem_filter] at hp ⊢
        obtain ⟨y, hy⟩ := hp.2
        rw [Finset.mem_inter] at hy
        exact ⟨Finset.mem_univ _, y, Finset.mem_inter.2 ⟨hpq.1 hy.1, hy.2⟩⟩
      have hzero : ∀ p, p ∉ P₀ → ∀ (M : ℕ), ∀ x ∈ (restr L H').E, Tp f p M x = 0 := by
        intro p hp M x hx
        refine ite_eq_right fun h => hp ?_
        rw [hP₀, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, x, Finset.mem_inter.2 ⟨h, hx⟩⟩
      rw [form_ogr (restr L H') f P₀ hzero]
      have h28 : ∀ p ∈ P₀, ((Fs ∩ p.Sst).card : ℝ) ≤ 28 * ρ * p.Sst.card := by
        intro p hp
        rw [hP₀, Finset.mem_filter] at hp
        obtain ⟨y, hy⟩ := hp.2
        rw [Finset.mem_inter, hH', Finset.mem_sdiff] at hy
        refine not_lt.1 fun h => hy.2.2 ?_
        rw [bad, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, p, p.S_subset_Sst hy.1, h⟩
      have hs1 : ∀ p ∈ P₀, ((Fs ∩ p.Sst).card : ℝ) ≤ 196 * ρ * p.Sst.card := fun p hp =>
        (h28 p hp).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hρ0.le) (Nat.cast_nonneg _))
      have hs2 : ∀ p₀ : Kafel d m, (∃ p ∈ P₀, p ≤ p₀) →
          ((Fs ∩ p₀.S).card : ℝ) ≤ 196 * ρ * p₀.S.card := by
        rintro p₀ ⟨p, hp, hle⟩
        have h4 := h28 p₀ (hup p hp p₀ hle)
        have h5 : ((Fs ∩ p₀.S).card : ℝ) ≤ ((Fs ∩ p₀.Sst).card : ℝ) :=
          Nat.cast_le.2 (Finset.card_le_card
            (Finset.inter_subset_inter subset_rfl p₀.S_subset_Sst))
        have h6 : (p₀.Sst.card : ℝ) ≤ 7 * p₀.S.card := by exact_mod_cast p₀.card_Sst_le
        have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 28 * ρ by positivity)
        linarith
      have h := key H' P₀ (196 * ρ) (wyp_gora hup) (by positivity) hs1 hs2
      have hcard : (H'.card : ℝ) ≤ n := hn ▸ Nat.cast_le.2 (Finset.card_le_card hH'H)
      have e1 : (A * (196 * ρ)) ^ κ = (196 * A) ^ κ * ρ ^ κ := by
        rw [← Real.mul_rpow (by linarith) hρ0.le]
        congr 1
        ring
      rw [e1] at h
      have h4 : (H'.card : ℝ) ^ (1 - θ) ≤ n ^ (1 - θ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith)
      have h5 : φ ^ θ * n ^ (1 - θ) = n * ρ ^ θ := by
        rw [hρ, mul_div_rpow hφ0.le hn0]
      have h6 : ρ ^ κ * ρ ^ θ ≤ ρ ^ (1 / p) := by
        rw [← Real.rpow_add hρ0]
        refine Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 ?_
        rw [hκ, add_comm]
        exact hθp
      have h7 : n * ρ ^ (1 / p) = φ ^ (1 / p) * n ^ α := by
        rw [hρ, hα, mul_div_rpow hφ0.le hn0]
      have h9 : 0 ≤ K * ((196 * A) ^ κ * ρ ^ κ) * φ ^ θ :=
        mul_nonneg (mul_nonneg hK0 (mul_nonneg h196 (Real.rpow_nonneg hρ0.le _)))
          (Real.rpow_nonneg hφ0.le _)
      refine (h.trans (mul_le_mul_of_nonneg_left h4 h9)).trans ?_
      have e2 : K * ((196 * A) ^ κ * ρ ^ κ) * φ ^ θ * n ^ (1 - θ) =
          K * (196 * A) ^ κ * (n * (ρ ^ κ * ρ ^ θ)) := by
        have : K * ((196 * A) ^ κ * ρ ^ κ) * φ ^ θ * n ^ (1 - θ) =
            K * ((196 * A) ^ κ * ρ ^ κ) * (φ ^ θ * n ^ (1 - θ)) := by ring
        rw [this, h5]
        ring
      have e3 : K * (196 * A) ^ κ * φ ^ (1 / p) * n ^ α =
          K * (196 * A) ^ κ * (n * ρ ^ (1 / p)) := by
        rw [h7]
        ring
      rw [e2, e3]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hn0.le) (mul_nonneg hK0 h196)
    rw [form_sdiff_restr L .univ f hH'H]
    exact (norm_add_le _ _).trans (add_le_add h3 hb)

end CompactVariation

#print axioms CompactVariation.SlabyTyp.bad_card
#print axioms CompactVariation.SlabyTyp.kwad_mart
#print axioms CompactVariation.SlabyTyp.rozmiar
#print axioms CompactVariation.slaby_gt
#print axioms CompactVariation.slaby_lt
