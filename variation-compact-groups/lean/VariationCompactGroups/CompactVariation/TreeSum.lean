import VariationCompactGroups.CompactVariation.Selection
import VariationCompactGroups.CompactVariation.Decomposition

/-!
# Positive part: summation over trees

Paper: `variation-compact-groups.tex`, Part I, §5,
Corollary 5.4, inequality (5.2).

Lemma 4.1 (`drzewo`) enters as the explicit hypothesis `DrzewoOsz r q C`.

* `suma`: (5.2), sums over `δ = δ₀ 2^{-n}` and `σ = σ₀ 2^{-k}`;
* `suma_theta`: (5.2) after summing the series, the form of (6.1)/(6.2).

Differences from the paper: `d(p)` as a supremum and the separate case `d(p) = 0` are not used; the
sets of pairs which remain after `N` levels of density or size are estimated by one-element trees
and vanish in the limit `N → ∞`.
-/

open scoped ENNReal
open Filter Topology Function

noncomputable section

namespace CompactVariation

/-- The content of Lemma 4.1 (`drzewo`) for fixed `r, q`, with constant `C`. -/
def DrzewoOsz (r q C : ℝ) : Prop :=
  ∀ (d m J : ℕ) [NeZero m], 2 ≤ m → ∀ (L : Lin d m J (r / (r - 1)))
    (f : (Fin d → ZMod m) → ℂ) (Tr : Finset (Kafel d m)) (pT : Kafel d m) (ξ : Fin d → ZMod m),
    Drzewo Tr pT ξ → ∀ η δ σ : ℝ, 0 < η → η ≤ 1 → 0 ≤ δ → 0 ≤ σ →
    (∀ p ∈ Tr, ((p.S ∩ L.E).card : ℝ) ≤ η * p.S.card) → (∀ p ∈ Tr, DensLE L p δ) →
    SizeLE q Tr f σ → ‖form L Tr f‖ ≤ C * η ^ (1 / r) * δ * σ * pT.S.card

namespace Suma

variable {d m J : ℕ} [NeZero m]

/-! ## The series of (5.2) -/

/-- The term of the series (5.2). -/
def wyraz (s δ₀ σ₀ F E : ℝ) (n k : ℕ) : ℝ :=
  (δ₀ * 2⁻¹ ^ n) * (σ₀ * 2⁻¹ ^ k) *
    min ((σ₀ * 2⁻¹ ^ k)⁻¹ ^ 2 * F) ((δ₀ * 2⁻¹ ^ n) ^ (-s) * E)

theorem wyraz_nonneg {s δ₀ σ₀ F E : ℝ} (hδ : 0 ≤ δ₀) (hσ : 0 ≤ σ₀) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (n k : ℕ) : 0 ≤ wyraz s δ₀ σ₀ F E n k := by
  unfold wyraz
  have h1 : 0 ≤ δ₀ * 2⁻¹ ^ n := mul_nonneg hδ (by positivity)
  have h2 : 0 ≤ σ₀ * 2⁻¹ ^ k := mul_nonneg hσ (by positivity)
  exact mul_nonneg (mul_nonneg h1 h2)
    (le_min (mul_nonneg (sq_nonneg _) hF) (mul_nonneg (Real.rpow_nonneg h1 _) hE))

theorem min_le_geom {X Y θ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    min X Y ≤ X ^ θ * Y ^ (1 - θ) := by
  have h0 : 0 ≤ min X Y := le_min hX hY
  have h1 : min X Y = min X Y ^ θ * min X Y ^ (1 - θ) := by
    rw [← Real.rpow_add_of_nonneg h0 hθ0 (by linarith), add_sub_cancel, Real.rpow_one]
  calc min X Y = min X Y ^ θ * min X Y ^ (1 - θ) := h1
    _ ≤ X ^ θ * Y ^ (1 - θ) :=
        mul_le_mul (Real.rpow_le_rpow h0 (min_le_left _ _) hθ0)
          (Real.rpow_le_rpow h0 (min_le_right _ _) (by linarith)) (Real.rpow_nonneg h0 _)
          (Real.rpow_nonneg hX _)

theorem pow_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (a : ℝ) : (x ^ n) ^ a = (x ^ a) ^ n := by
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]

theorem wyraz_le {s δ₀ σ₀ F E θ : ℝ} (hδ : 0 ≤ δ₀) (hσ : 0 ≤ σ₀) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (n k : ℕ) :
    wyraz s δ₀ σ₀ F E n k ≤
      δ₀ ^ (1 - s * (1 - θ)) * σ₀ ^ (1 - 2 * θ) * F ^ θ * E ^ (1 - θ) *
        ((((2⁻¹ : ℝ) ^ (1 - s * (1 - θ))) ^ n) * (((2⁻¹ : ℝ) ^ (1 - 2 * θ)) ^ k)) := by
  have hR : 0 ≤ δ₀ ^ (1 - s * (1 - θ)) * σ₀ ^ (1 - 2 * θ) * F ^ θ * E ^ (1 - θ) *
      ((((2⁻¹ : ℝ) ^ (1 - s * (1 - θ))) ^ n) * (((2⁻¹ : ℝ) ^ (1 - 2 * θ)) ^ k)) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
    all_goals positivity
  have e1 : δ₀ ^ (1 - s * (1 - θ)) * (((2⁻¹ : ℝ) ^ (1 - s * (1 - θ))) ^ n) =
      (δ₀ * 2⁻¹ ^ n) ^ (1 - s * (1 - θ)) := by
    rw [Real.mul_rpow hδ (by positivity), pow_rpow (by norm_num)]
  have e2 : σ₀ ^ (1 - 2 * θ) * (((2⁻¹ : ℝ) ^ (1 - 2 * θ)) ^ k) =
      (σ₀ * 2⁻¹ ^ k) ^ (1 - 2 * θ) := by
    rw [Real.mul_rpow hσ (by positivity), pow_rpow (by norm_num)]
  have e3 : δ₀ ^ (1 - s * (1 - θ)) * σ₀ ^ (1 - 2 * θ) * F ^ θ * E ^ (1 - θ) *
      ((((2⁻¹ : ℝ) ^ (1 - s * (1 - θ))) ^ n) * (((2⁻¹ : ℝ) ^ (1 - 2 * θ)) ^ k)) =
      (δ₀ * 2⁻¹ ^ n) ^ (1 - s * (1 - θ)) * (σ₀ * 2⁻¹ ^ k) ^ (1 - 2 * θ) * F ^ θ *
        E ^ (1 - θ) := by
    rw [← e1, ← e2]
    ring
  rw [e3] at hR ⊢
  unfold wyraz
  have hδ' : 0 ≤ δ₀ * 2⁻¹ ^ n := mul_nonneg hδ (by positivity)
  have hσ' : 0 ≤ σ₀ * 2⁻¹ ^ k := mul_nonneg hσ (by positivity)
  generalize δ₀ * 2⁻¹ ^ n = δ at hδ' hR ⊢
  generalize σ₀ * 2⁻¹ ^ k = σ at hσ' hR ⊢
  rcases hδ'.eq_or_lt with h | hδp
  · rw [← h, zero_mul, zero_mul]
    rw [← h] at hR
    exact hR
  rcases hσ'.eq_or_lt with h | hσp
  · rw [← h, mul_zero, zero_mul]
    rw [← h] at hR
    exact hR
  have hX : 0 ≤ σ⁻¹ ^ 2 * F := mul_nonneg (sq_nonneg _) hF
  have hY : 0 ≤ δ ^ (-s) * E := mul_nonneg (Real.rpow_nonneg hδ' _) hE
  refine (mul_le_mul_of_nonneg_left (min_le_geom hX hY hθ0 hθ1)
    (mul_nonneg hδ' hσ')).trans (le_of_eq ?_)
  have hX' : (σ⁻¹ ^ 2 * F) ^ θ = σ ^ (-(2 * θ)) * F ^ θ := by
    have h2 : (σ⁻¹ ^ 2 : ℝ) = σ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hσ', Real.rpow_two, inv_pow]
    rw [h2, Real.mul_rpow (Real.rpow_nonneg hσ' _) hF, ← Real.rpow_mul hσ', neg_mul]
  have hY' : (δ ^ (-s) * E) ^ (1 - θ) = δ ^ (-s * (1 - θ)) * E ^ (1 - θ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hδ' _) hE, ← Real.rpow_mul hδ']
  have hd1 : δ ^ (1 - s * (1 - θ)) = δ * δ ^ (-s * (1 - θ)) := by
    rw [show 1 - s * (1 - θ) = 1 + (-s * (1 - θ)) by ring, Real.rpow_add hδp, Real.rpow_one]
  have hs1 : σ ^ (1 - 2 * θ) = σ * σ ^ (-(2 * θ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hσp, Real.rpow_one]
  rw [hX', hY', hd1, hs1]
  ring

theorem wyraz_sum {s δ₀ σ₀ F E θ : ℝ} (hδ : 0 ≤ δ₀) (hσ : 0 ≤ σ₀) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : 0 < 1 - s * (1 - θ)) (hb : 0 < 1 - 2 * θ) :
    (∀ n, Summable (wyraz s δ₀ σ₀ F E n)) ∧ Summable (fun n => ∑' k, wyraz s δ₀ σ₀ F E n k) ∧
      ∑' n, ∑' k, wyraz s δ₀ σ₀ F E n k ≤
        δ₀ ^ (1 - s * (1 - θ)) * σ₀ ^ (1 - 2 * θ) * F ^ θ * E ^ (1 - θ) *
          ((1 - (2⁻¹ : ℝ) ^ (1 - s * (1 - θ)))⁻¹ * (1 - (2⁻¹ : ℝ) ^ (1 - 2 * θ))⁻¹) := by
  have key := fun n k => wyraz_le (s := s) (n := n) (k := k) hδ hσ hF hE hθ0 hθ1
  set A : ℝ := δ₀ ^ (1 - s * (1 - θ)) * σ₀ ^ (1 - 2 * θ) * F ^ θ * E ^ (1 - θ) with hA
  set x : ℝ := (2⁻¹ : ℝ) ^ (1 - s * (1 - θ)) with hx
  set y : ℝ := (2⁻¹ : ℝ) ^ (1 - 2 * θ) with hy
  have hx0 : 0 ≤ x := Real.rpow_nonneg (by norm_num) _
  have hy0 : 0 ≤ y := Real.rpow_nonneg (by norm_num) _
  have hx1 : x < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hy1 : y < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hb
  have hyk : ∀ n, Summable fun k => A * (x ^ n * y ^ k) := fun n =>
    ((summable_geometric_of_lt_one hy0 hy1).mul_left (x ^ n)).mul_left A
  have h1 : ∀ n, Summable (wyraz s δ₀ σ₀ F E n) := fun n =>
    Summable.of_nonneg_of_le (wyraz_nonneg hδ hσ hF hE n) (key n) (hyk n)
  have h2 : ∀ n, ∑' k, wyraz s δ₀ σ₀ F E n k ≤ A * (1 - y)⁻¹ * x ^ n := by
    intro n
    refine ((h1 n).tsum_le_tsum (key n) (hyk n)).trans (le_of_eq ?_)
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hy0 hy1]
    ring
  have hxs : Summable fun n => A * (1 - y)⁻¹ * x ^ n :=
    (summable_geometric_of_lt_one hx0 hx1).mul_left _
  have h3 : Summable fun n => ∑' k, wyraz s δ₀ σ₀ F E n k :=
    Summable.of_nonneg_of_le (fun n => tsum_nonneg (wyraz_nonneg hδ hσ hF hE n)) h2 hxs
  refine ⟨h1, h3, (h3.tsum_le_tsum h2 hxs).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hx0 hx1]
  ring

theorem wykl {r θ : ℝ} (hr : 2 < r) (hθ : 1 / r < θ) : 0 < 1 - r / (r - 1) * (1 - θ) := by
  have hr0 : 0 < r := by linarith
  have h1 : 1 < θ * r := (div_lt_iff₀ hr0).1 hθ
  have h2 : r / (r - 1) * (1 - θ) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
    nlinarith
  linarith

/-! ## The form on families of trees -/

theorem form_rozbior {s : ℝ} (L : Lin d m J s) (f : (Fin d → ZMod m) → ℂ)
    {V : Finset (Kafel d m)} {n : ℕ} (Tr : Fin n → Finset (Kafel d m))
    (hdis : Pairwise (Disjoint on Tr)) (hV : V = Finset.univ.biUnion Tr) :
    form L V f = ∑ k, form L (Tr k) f := by
  rw [hV]
  exact form_biUnion L f _ _ fun a _ b _ hab => hdis hab

theorem norm_form_le_single {s : ℝ} (L : Lin d m J s) (f : (Fin d → ZMod m) → ℂ)
    (P : Finset (Kafel d m)) : ‖form L P f‖ ≤ ∑ p ∈ P, ‖form L {p} f‖ := by
  have h : form L (P.biUnion fun p => {p}) f = ∑ p ∈ P, form L {p} f := by
    refine form_biUnion L f _ _ fun a _ b _ hab => ?_
    exact Finset.disjoint_singleton.2 hab
  rw [Finset.biUnion_singleton_eq_self] at h
  rw [h]
  exact norm_sum_le _ _

theorem drzewo_single (p : Kafel d m) : Drzewo {p} p p.n := by
  refine ⟨fun a ha b hb q haq hqb => ?_, fun q hq => ?_, p.n_mem_om⟩
  · rw [Finset.mem_singleton] at ha hb ⊢
    subst a b
    exact le_antisymm hqb haq
  · rw [Finset.mem_singleton] at hq
    exact hq.le

section Ogr

variable {r q C : ℝ} {L : Lin d m J (r / (r - 1))} {f : (Fin d → ZMod m) → ℂ}
  {V : Finset (Kafel d m)} {η δ σ : ℝ}

theorem ogr_drzewa (hT : DrzewoOsz r q C) (hm : 2 ≤ m) (hC : 0 ≤ C) (hq0 : 0 < q) (hη : 0 < η)
    (hη1 : η ≤ 1) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ)
    (hsp : ∀ p ∈ V, ((p.S ∩ L.E).card : ℝ) ≤ η * p.S.card) (hd : ∀ p ∈ V, DensLE L p δ)
    (hs : SizeLE q V f σ) {n : ℕ} (Tr : Fin n → Finset (Kafel d m)) (pT : Fin n → Kafel d m)
    (ξ : Fin n → Fin d → ZMod m) (htr : ∀ k, Drzewo (Tr k) (pT k) (ξ k))
    (hdis : Pairwise (Disjoint on Tr)) (hV : V = Finset.univ.biUnion Tr) {B : ℝ}
    (hB : ∑ k, ((pT k).S.card : ℝ) ≤ B) : ‖form L V f‖ ≤ C * η ^ (1 / r) * δ * σ * B := by
  have h0 : 0 ≤ C * η ^ (1 / r) * δ * σ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hη.le _)) hδ) hσ
  have hsub : ∀ k, Tr k ⊆ V := fun k p hp => by
    rw [hV]
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hp⟩
  rw [form_rozbior L f Tr hdis hV]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun k => C * η ^ (1 / r) * δ * σ * (pT k).S.card)
    fun k _ => ?_) ?_
  · exact hT d m J hm L f (Tr k) (pT k) (ξ k) (htr k) η δ σ hη hη1 hδ hσ
      (fun p hp => hsp p (hsub k hp)) (fun p hp => hd p (hsub k hp))
      (SizeLE.mono hq0.le hs (hsub k))
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hB h0

theorem ogr_maly (hT : DrzewoOsz r q C) (hm : 2 ≤ m) (hq0 : 0 < q) (hη : 0 < η)
    (hη1 : η ≤ 1) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ)
    (hsp : ∀ p ∈ V, ((p.S ∩ L.E).card : ℝ) ≤ η * p.S.card) (hd : ∀ p ∈ V, DensLE L p δ)
    (hs : SizeLE q V f σ) :
    ‖form L V f‖ ≤ C * η ^ (1 / r) * δ * σ * ∑ p ∈ V, (p.S.card : ℝ) := by
  refine (norm_form_le_single L f V).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hsub : ({p} : Finset (Kafel d m)) ⊆ V := Finset.singleton_subset_iff.2 hp
  exact hT d m J hm L f {p} p p.n (drzewo_single p) η δ σ hη hη1 hδ hσ
    (fun p' hp' => hsp p' (hsub hp')) (fun p' hp' => hd p' (hsub hp'))
    (SizeLE.mono hq0.le hs hsub)

end Ogr

theorem le_of_le_add_geom {x y c : ℝ} (h : ∀ K : ℕ, x ≤ y + c * 2⁻¹ ^ K) : x ≤ y := by
  have h1 : Tendsto (fun K : ℕ => y + c * (2⁻¹ : ℝ) ^ K) atTop (𝓝 (y + c * 0)) :=
    tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul c)
  rw [mul_zero, add_zero] at h1
  exact ge_of_tendsto' h1 h

/-! ## One density level -/

theorem poziom {r q C : ℝ} (hr : 2 < r) (hq0 : 0 < q) (hq2 : q ≤ 2) (hC : 0 ≤ C)
    (hT : DrzewoOsz r q C) (hm : 2 ≤ m) (L : Lin d m J (r / (r - 1)))
    (f : (Fin d → ZMod m) → ℂ) (U : Finset (Kafel d m)) (hU : Wypukly U) {η δ σ₀ : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ₀)
    (hsp : ∀ p ∈ U, ((p.S ∩ L.E).card : ℝ) ≤ η * p.S.card)
    (hd : ∀ p ∈ U, DensLE L p δ ∧ ¬ DensLE L p (δ / 2)) (hs : SizeLE q U f σ₀)
    (hsum : Summable fun k : ℕ => δ * (σ₀ * 2⁻¹ ^ k) *
      min ((σ₀ * 2⁻¹ ^ k)⁻¹ ^ 2 * ∑ x, ‖f x‖ ^ 2) (δ ^ (-(r / (r - 1))) * L.E.card)) :
    ‖form L U f‖ ≤ ∑' k : ℕ, 36 * C * η ^ (1 / r) * (δ * (σ₀ * 2⁻¹ ^ k) *
      min ((σ₀ * 2⁻¹ ^ k)⁻¹ ^ 2 * ∑ x, ‖f x‖ ^ 2) (δ ^ (-(r / (r - 1))) * L.E.card)) := by
  have hF : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  set F : ℝ := ∑ x, ‖f x‖ ^ 2 with hFdef
  set E : ℝ := (L.E.card : ℝ) with hEdef
  have hE : 0 ≤ E := Nat.cast_nonneg _
  have hηr : 0 ≤ η ^ (1 / r) := Real.rpow_nonneg hη.le _
  set c : ℝ := 36 * C * η ^ (1 / r) with hc
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) hC) hηr
  set b : ℕ → ℝ := fun k => c * (δ * (σ₀ * 2⁻¹ ^ k) *
    min ((σ₀ * 2⁻¹ ^ k)⁻¹ ^ 2 * F) (δ ^ (-(r / (r - 1))) * E)) with hbdef
  have hbsum : Summable b := hsum.mul_left c
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    refine mul_nonneg hc0 (mul_nonneg (mul_nonneg hδ (mul_nonneg hσ (by positivity))) ?_)
    exact le_min (mul_nonneg (sq_nonneg _) hF) (mul_nonneg (Real.rpow_nonneg hδ _) hE)
  change _ ≤ ∑' k, b k
  rcases hδ.eq_or_lt with hδ0 | hδ0
  · have hUe : U = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
      have h := hd p hp
      rw [← hδ0, zero_div] at h
      exact h.2 h.1
    rw [hUe, form_empty, norm_zero]
    exact tsum_nonneg hb0
  rcases hσ.eq_or_lt with hσ0 | hσ0
  · have h := ogr_maly (σ := σ₀) hT hm hq0 hη hη1 hδ0.le hσ hsp (fun p hp => (hd p hp).1) hs
    rw [← hσ0, mul_zero, zero_mul] at h
    exact h.trans (tsum_nonneg hb0)
  have step : ∀ K : ℕ, ∃ P' ⊆ U, Wypukly P' ∧ SizeLE q P' f (σ₀ * 2⁻¹ ^ K) ∧
      ‖form L U f‖ ≤ ∑ k ∈ Finset.range K, b k + ‖form L P' f‖ := by
    intro K
    induction K with
    | zero =>
      refine ⟨U, subset_rfl, hU, by rwa [pow_zero, mul_one], ?_⟩
      rw [Finset.sum_range_zero, zero_add]
    | succ K ih =>
      obtain ⟨P', hPU, hPw, hPs, hle⟩ := ih
      have hτ : 0 < σ₀ * 2⁻¹ ^ (K + 1) := mul_pos hσ0 (by positivity)
      obtain ⟨P'', hsub, hw'', hwd, hs'', n, Tr, pT, ξ, htr, hdis, hV, hbd⟩ :=
        wybor hq0 hq2 P' hPw hτ f
      set σ : ℝ := σ₀ * 2⁻¹ ^ K with hσK
      have hσp : 0 < σ := mul_pos hσ0 (by positivity)
      set V := P' \ P'' with hVdef
      have hVU : V ⊆ U := Finset.sdiff_subset.trans hPU
      have hVs : SizeLE q V f σ := SizeLE.mono hq0.le hPs Finset.sdiff_subset
      have hbd1 : ∑ k, ((pT k).S.card : ℝ) ≤ 36 * (σ⁻¹ ^ 2 * F) := by
        refine hbd.trans (le_of_eq ?_)
        rw [show σ₀ * 2⁻¹ ^ (K + 1) = σ / 2 by rw [hσK, pow_succ]; ring, ← hFdef, inv_div]
        ring
      obtain ⟨n2, Tr2, pT2, ξ2, htr2, hdis2, hV2, hbd2⟩ :=
        wybor_gest L V hwd hδ0 fun p hp => (hd p (hVU hp)).2
      have hbd2' : ∑ k, ((pT2 k).S.card : ℝ) ≤ 36 * (δ ^ (-(r / (r - 1))) * E) := by
        refine hbd2.trans ?_
        have hs0 : 0 ≤ r / (r - 1) := div_nonneg (by linarith) (by linarith)
        have hs2 : r / (r - 1) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have h4 : (2 : ℝ) ^ (r / (r - 1)) ≤ 4 := by
          refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs2).trans ?_
          rw [Real.rpow_two]
          norm_num
        have e : ((δ / 2) ^ (r / (r - 1)))⁻¹ =
            (2 : ℝ) ^ (r / (r - 1)) * δ ^ (-(r / (r - 1))) := by
          rw [Real.div_rpow hδ (by norm_num), inv_div, Real.rpow_neg hδ, div_eq_mul_inv]
        have h5 : 0 ≤ δ ^ (-(r / (r - 1))) * E := mul_nonneg (Real.rpow_nonneg hδ _) hE
        rw [e, ← hEdef]
        calc 2 * ((2 : ℝ) ^ (r / (r - 1)) * δ ^ (-(r / (r - 1)))) * E
            = 2 * (2 : ℝ) ^ (r / (r - 1)) * (δ ^ (-(r / (r - 1))) * E) := by ring
          _ ≤ 36 * (δ ^ (-(r / (r - 1))) * E) :=
              mul_le_mul_of_nonneg_right (by linarith) h5
      have h1 := ogr_drzewa hT hm hC hq0 hη hη1 hδ hσp.le
        (fun p hp => hsp p (hVU hp)) (fun p hp => (hd p (hVU hp)).1) hVs Tr pT ξ htr hdis hV hbd1
      have h2 := ogr_drzewa hT hm hC hq0 hη hη1 hδ hσp.le
        (fun p hp => hsp p (hVU hp)) (fun p hp => (hd p (hVU hp)).1) hVs Tr2 pT2 ξ2 htr2 hdis2
        hV2 hbd2'
      have h0 : 0 ≤ C * η ^ (1 / r) * δ * σ :=
        mul_nonneg (mul_nonneg (mul_nonneg hC hηr) hδ) hσp.le
      have hV_le : ‖form L V f‖ ≤ b K := by
        have h3 := le_min h1 h2
        rw [← mul_min_of_nonneg _ _ h0, ← mul_min_of_nonneg _ _ (show (0:ℝ) ≤ 36 by norm_num)]
          at h3
        refine h3.trans (le_of_eq ?_)
        simp only [hbdef, hc, ← hσK]
        ring
      refine ⟨P'', hsub.trans hPU, hw'', hs'', ?_⟩
      have hsplit : form L P' f = form L V f + form L P'' f := by
        rw [← form_union L f Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
      rw [Finset.sum_range_succ]
      have h6 : ‖form L P' f‖ ≤ b K + ‖form L P'' f‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add hV_le le_rfl)
      linarith
  refine le_of_le_add_geom (c := C * η ^ (1 / r) * δ * σ₀ * ∑ p ∈ U, (p.S.card : ℝ)) fun K => ?_
  obtain ⟨P', hPU, _, hPs, hle⟩ := step K
  have h1 := ogr_maly (σ := σ₀ * 2⁻¹ ^ K) hT hm hq0 hη hη1 hδ (mul_nonneg hσ (by positivity))
    (fun p hp => hsp p (hPU hp)) (fun p hp => (hd p (hPU hp)).1) hPs
  have h2 : ∑ p ∈ P', (p.S.card : ℝ) ≤ ∑ p ∈ U, (p.S.card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hPU fun _ _ _ => Nat.cast_nonneg _
  have h3 : 0 ≤ C * η ^ (1 / r) * δ * (σ₀ * 2⁻¹ ^ K) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hηr) hδ) (mul_nonneg hσ (by positivity))
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 h3)
  have h5 : ∑ k ∈ Finset.range K, b k ≤ ∑' k, b k :=
    hbsum.sum_le_tsum _ fun k _ => hb0 k
  refine hle.trans ((add_le_add h5 h4).trans (le_of_eq ?_))
  ring

theorem densLE_le {s : ℝ} (L : Lin d m J s) (hs : 0 ≤ s) {p : Kafel d m} {δ δ' : ℝ} (hδ : 0 ≤ δ)
    (h : δ ≤ δ') (hp : DensLE L p δ) : DensLE L p δ' := fun p' hp' =>
  (hp p' hp').trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ h hs) (Nat.cast_nonneg _))

end Suma

variable {d m J : ℕ} [NeZero m]

open Suma

/-- **Corollary 5.4**, inequality (5.2). -/
theorem suma {r q C : ℝ} (hr : 2 < r) (hq0 : 0 < q) (hq2 : q ≤ 2) (hC : 0 ≤ C)
    (hT : DrzewoOsz r q C) (hm : 2 ≤ m) (L : Lin d m J (r / (r - 1)))
    (f : (Fin d → ZMod m) → ℂ) (P₀ : Finset (Kafel d m)) (hP : Wypukly P₀) {η δ₀ σ₀ : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 ≤ δ₀) (hσ : 0 ≤ σ₀)
    (hsp : ∀ p ∈ P₀, ((p.S ∩ L.E).card : ℝ) ≤ η * p.S.card) (hd : ∀ p ∈ P₀, DensLE L p δ₀)
    (hs : SizeLE q P₀ f σ₀) :
    ‖form L P₀ f‖ ≤ 36 * C * η ^ (1 / r) * ∑' n : ℕ, ∑' k : ℕ,
      (δ₀ * 2⁻¹ ^ n) * (σ₀ * 2⁻¹ ^ k) *
        min ((σ₀ * 2⁻¹ ^ k)⁻¹ ^ 2 * ∑ x, ‖f x‖ ^ 2)
          ((δ₀ * 2⁻¹ ^ n) ^ (-(r / (r - 1))) * L.E.card) := by
  classical
  change _ ≤ 36 * C * η ^ (1 / r) * ∑' n, ∑' k,
    wyraz (r / (r - 1)) δ₀ σ₀ (∑ x, ‖f x‖ ^ 2) L.E.card n k
  have hF : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hE : (0 : ℝ) ≤ L.E.card := Nat.cast_nonneg _
  have hr0 : 0 < r := by linarith
  have hs0 : 0 ≤ r / (r - 1) := div_nonneg (by linarith) (by linarith)
  have hηr : 0 ≤ η ^ (1 / r) := Real.rpow_nonneg hη.le _
  set c : ℝ := 36 * C * η ^ (1 / r) with hc
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) hC) hηr
  -- summability
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ : ℝ, 1 / r < θ ∧ θ < 1 / 2 := by
    have h : 1 / r < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hr
    exact exists_between h
  have hθ0 : 0 < θ := lt_trans (by positivity) hθ
  obtain ⟨hs1, hs2, _⟩ := wyraz_sum (s := r / (r - 1)) hδ hσ hF hE hθ0.le (by linarith)
    (wykl hr hθ) (show 0 < 1 - 2 * θ by linarith)
  set w : ℕ → ℕ → ℝ := wyraz (r / (r - 1)) δ₀ σ₀ (∑ x, ‖f x‖ ^ 2) L.E.card with hw
  have hw0 : ∀ n k, 0 ≤ w n k := wyraz_nonneg hδ hσ hF hE
  set A : ℕ → ℝ := fun n => c * ∑' k, w n k with hA
  have hAsum : Summable A := hs2.mul_left c
  have hA0 : ∀ n, 0 ≤ A n := fun n => mul_nonneg hc0 (tsum_nonneg (hw0 n))
  set Z : ℕ → Finset (Kafel d m) := fun N => P₀.filter fun p => DensLE L p (δ₀ * 2⁻¹ ^ N)
    with hZ
  have hmemZ : ∀ N p, p ∈ Z N ↔ p ∈ P₀ ∧ DensLE L p (δ₀ * 2⁻¹ ^ N) := fun N p => by
    simp only [hZ, Finset.mem_filter]
  have hδn : ∀ n : ℕ, 0 ≤ δ₀ * 2⁻¹ ^ n := fun n => mul_nonneg hδ (by positivity)
  have hZs : ∀ N, Z (N + 1) ⊆ Z N := by
    intro N p hp
    rw [hmemZ] at hp ⊢
    refine ⟨hp.1, densLE_le L hs0 (hδn _) ?_ hp.2⟩
    refine mul_le_mul_of_nonneg_left ?_ hδ
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
  have hlevel : ∀ n, ‖form L (Z n \ Z (n + 1)) f‖ ≤ A n := by
    intro n
    have hmem : ∀ p, p ∈ Z n \ Z (n + 1) → p ∈ P₀ ∧ DensLE L p (δ₀ * 2⁻¹ ^ n) ∧
        ¬ DensLE L p (δ₀ * 2⁻¹ ^ (n + 1)) := by
      intro p hp
      rw [Finset.mem_sdiff, hmemZ, hmemZ] at hp
      exact ⟨hp.1.1, hp.1.2, fun h => hp.2 ⟨hp.1.1, h⟩⟩
    have hW : Wypukly (Z n \ Z (n + 1)) := by
      intro p hp p' hp' x hpx hxp'
      have h1 := hmem p hp
      have h2 := hmem p' hp'
      have hx : x ∈ P₀ := hP p h1.1 p' h2.1 x hpx hxp'
      rw [Finset.mem_sdiff, hmemZ, hmemZ]
      exact ⟨⟨hx, h1.2.1.mono hpx⟩, fun h => h2.2.2 (h.2.mono hxp')⟩
    have hhalf : δ₀ * 2⁻¹ ^ n / 2 = δ₀ * 2⁻¹ ^ (n + 1) := by
      rw [pow_succ]
      ring
    have h := poziom hr hq0 hq2 hC hT hm L f _ hW hη hη1 (hδn n) hσ
      (fun p hp => hsp p (hmem p hp).1)
      (fun p hp => ⟨(hmem p hp).2.1, by rw [hhalf]; exact (hmem p hp).2.2⟩)
      (SizeLE.mono hq0.le hs fun p hp => (hmem p hp).1) (hs1 n)
    refine h.trans (le_of_eq ?_)
    rw [hA]
    exact tsum_mul_left
  have step : ∀ N : ℕ, ‖form L P₀ f‖ ≤ ∑ n ∈ Finset.range N, A n + ‖form L (Z N) f‖ := by
    intro N
    induction N with
    | zero =>
      have h0 : Z 0 = P₀ := by
        rw [hZ]
        dsimp only
        rw [pow_zero, mul_one]
        exact Finset.filter_true_of_mem hd
      rw [h0, Finset.sum_range_zero, zero_add]
    | succ N ih =>
      have hsplit : form L (Z N) f = form L (Z N \ Z (N + 1)) f + form L (Z (N + 1)) f := by
        rw [← form_union L f Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (hZs N)]
      have h6 : ‖form L (Z N) f‖ ≤ A N + ‖form L (Z (N + 1)) f‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add (hlevel N) le_rfl)
      rw [Finset.sum_range_succ]
      linarith
  have htot : ∑' n, A n = c * ∑' n, ∑' k, w n k := tsum_mul_left
  rw [← htot]
  refine le_of_le_add_geom (c := C * η ^ (1 / r) * δ₀ * σ₀ * ∑ p ∈ P₀, (p.S.card : ℝ))
    fun N => ?_
  have hZP : Z N ⊆ P₀ := fun p hp => ((hmemZ N p).1 hp).1
  have h1 := ogr_maly (δ := δ₀ * 2⁻¹ ^ N) hT hm hq0 hη hη1 (hδn N) hσ
    (fun p hp => hsp p (hZP hp)) (fun p hp => ((hmemZ N p).1 hp).2)
    (SizeLE.mono hq0.le hs hZP)
  have h2 : ∑ p ∈ Z N, (p.S.card : ℝ) ≤ ∑ p ∈ P₀, (p.S.card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hZP fun _ _ _ => Nat.cast_nonneg _
  have h3 : 0 ≤ C * η ^ (1 / r) * (δ₀ * 2⁻¹ ^ N) * σ₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hηr) (hδn N)) hσ
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 h3)
  have h5 : ∑ n ∈ Finset.range N, A n ≤ ∑' n, A n := hAsum.sum_le_tsum _ fun n _ => hA0 n
  refine (step N).trans ((add_le_add h5 h4).trans (le_of_eq ?_))
  ring

/-- The constant from (6.1)/(6.2). -/
def stalaT (r θ : ℝ) : ℝ :=
  (1 - (2⁻¹ : ℝ) ^ (1 - r / (r - 1) * (1 - θ)))⁻¹ * (1 - (2⁻¹ : ℝ) ^ (1 - 2 * θ))⁻¹

theorem stalaT_nonneg {r θ : ℝ} (ha : 0 < 1 - r / (r - 1) * (1 - θ)) (hb : 0 < 1 - 2 * θ) :
    0 ≤ stalaT r θ := by
  have h1 : (2⁻¹ : ℝ) ^ (1 - r / (r - 1) * (1 - θ)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have h2 : (2⁻¹ : ℝ) ^ (1 - 2 * θ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hb
  exact mul_nonneg (inv_nonneg.2 (by linarith)) (inv_nonneg.2 (by linarith))

/-- (5.2) after summing the geometric series; this is the form used in §6. -/
theorem suma_theta {r q C θ : ℝ} (hr : 2 < r) (hq0 : 0 < q) (hq2 : q ≤ 2) (hC : 0 ≤ C)
    (hθ : 1 / r < θ) (hθ' : θ < 1 / 2) (hT : DrzewoOsz r q C) (hm : 2 ≤ m)
    (L : Lin d m J (r / (r - 1))) (f : (Fin d → ZMod m) → ℂ) (P₀ : Finset (Kafel d m))
    (hP : Wypukly P₀) {η δ₀ σ₀ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 ≤ δ₀) (hσ : 0 ≤ σ₀)
    (hsp : ∀ p ∈ P₀, ((p.S ∩ L.E).card : ℝ) ≤ η * p.S.card) (hd : ∀ p ∈ P₀, DensLE L p δ₀)
    (hs : SizeLE q P₀ f σ₀) :
    ‖form L P₀ f‖ ≤ 36 * C * stalaT r θ * η ^ (1 / r) * δ₀ ^ (1 - r / (r - 1) * (1 - θ)) *
      σ₀ ^ (1 - 2 * θ) * (∑ x, ‖f x‖ ^ 2) ^ θ * (L.E.card : ℝ) ^ (1 - θ) := by
  have h := suma hr hq0 hq2 hC hT hm L f P₀ hP hη hη1 hδ hσ hsp hd hs
  have hF : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hθ0 : 0 < θ := lt_trans (by have : 0 < r := by linarith
                                   positivity) hθ
  obtain ⟨_, _, h3⟩ := wyraz_sum (s := r / (r - 1)) (E := (L.E.card : ℝ)) hδ hσ hF
    (Nat.cast_nonneg _) hθ0.le (by linarith) (wykl hr hθ) (show 0 < 1 - 2 * θ by linarith)
  have h0 : 0 ≤ 36 * C * η ^ (1 / r) :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg hη.le _)
  refine h.trans ((mul_le_mul_of_nonneg_left h3 h0).trans (le_of_eq ?_))
  unfold stalaT
  ring

end CompactVariation

#print axioms CompactVariation.suma
#print axioms CompactVariation.suma_theta
