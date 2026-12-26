import VariationCompactGroups.CompactVariation.Arcs
import VariationCompactGroups.GroupBasis.Finite

/-!
# Positive part: decomposition of partial sums into tiles (proofs)

Reference: `variation-compact-groups.tex`, Part I, §2.
The definitions are in `CompactVariation.Tiles`, the arithmetic of arcs in `CompactVariation.Arcs`.

* `Kafel.card_Sst_le`: `μ(S_p^*) ≤ 7 μ(S_p)` (Lemma 1.3(3) on a layer);
* `T_congr`: `T_p^M f` depends only on `f_p` on `S_p^*`;
* `nu_lt_iff`: the order of `Γ` is the order of digits starting from the last one;
* `CP_univ`, `form_univ`: the identity (2.3);
* `form_union`, `form_empty`, `form_biUnion`: additivity of the form over families of tiles.
-/

open scoped ENNReal ComplexConjugate

noncomputable section

namespace CompactVariation

variable {d m : ℕ} [NeZero m]

/-! ## `μ(S^*) ≤ 7 μ(S)` -/

private theorem card_layer (p : Kafel d m) (A : Finset (ZMod m)) :
    (Finset.univ.filter fun x : Fin d → ZMod m =>
        (∀ k, k < p.j → x k = p.z k) ∧ x p.j ∈ A).card =
      A.card * ∏ k ∈ Finset.univ.erase p.j,
        (if k < p.j then ({p.z k} : Finset (ZMod m)) else Finset.univ).card := by
  have e : (Finset.univ.filter fun x : Fin d → ZMod m =>
        (∀ k, k < p.j → x k = p.z k) ∧ x p.j ∈ A) =
      Fintype.piFinset fun k => if k = p.j then A else
        if k < p.j then ({p.z k} : Finset (ZMod m)) else Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ k
      split_ifs with hk hk'
      · rw [hk]
        exact h2
      · exact Finset.mem_singleton.2 (h1 k hk')
      · exact Finset.mem_univ _
    · intro h
      refine ⟨fun k hk => ?_, ?_⟩
      · have := h k
        rwa [ite_eq_right hk.ne, ite_eq_left hk, Finset.mem_singleton] at this
      · have := h p.j
        rwa [ite_eq_left rfl] at this
  rw [e, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p.j), ite_eq_left rfl]
  refine congrArg _ (Finset.prod_congr rfl fun k hk => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hk)]

/-- **Lemma 1.3(3)** on a layer: `μ(S_p^*) ≤ 7 μ(S_p)`. -/
theorem Kafel.card_Sst_le (p : Kafel d m) : p.Sst.card ≤ 7 * p.S.card := by
  unfold Kafel.S Kafel.Sst
  rw [card_layer p, card_layer p, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (card_arcStar_le p.hne)

/-! ## Locality of `T_p` -/

/-- The difference `E^{b₂}_M - E^{b₁}_M`, `b₁ ≤ b₂`, has its kernel in `{t : 2^{b₁+1} |t| ≤ m}`. -/
theorem opE_sub_opE_congr {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (M : ℕ) {a a' : ZMod m → ℂ} {u : ZMod m}
    (h : ∀ t, 2 ^ (b₁ + 1) * absZ t ≤ m → a (u - t) = a' (u - t)) :
    opE b₂ M a u - opE b₁ M a u = opE b₂ M a' u - opE b₁ M a' u := by
  unfold opE
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : 2 ^ (b₁ + 1) * absZ t ≤ m
  · rw [h t h1]
  · have h2 : ¬ 2 ^ (b₂ + 1) * absZ t ≤ m := fun hc =>
      h1 (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))) hc)
    simp only [ite_eq_right h1, ite_eq_right h2, sub_self]

/-- `D_M - E^b_M` has its kernel in `{t : 2^{b+1} |t| ≤ m}`. -/
theorem opD_sub_opE_congr {b : ℕ} (M : ℕ) {a a' : ZMod m → ℂ} {u : ZMod m}
    (h : ∀ t, 2 ^ (b + 1) * absZ t ≤ m → a (u - t) = a' (u - t)) :
    opD M a u - opE b M a u = opD M a' u - opE b M a' u := by
  unfold opD opE
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : 2 ^ (b + 1) * absZ t ≤ m
  · rw [h t h1]
  · simp only [ite_eq_right h1, sub_self]

/-- Agreement on `S^*` suffices for kernels from `{t : 2^{h+1} |t| ≤ m}` at points `u ∈ S`. -/
theorem eq_on_of_arcStar {h i : ℕ} {a a' : ZMod m → ℂ} (ha : ∀ v ∈ arcStar m h i, a v = a' v)
    {u : ZMod m} (hu : u ∈ arc m h i) (t : ZMod m) (ht : 2 ^ (h + 1) * absZ t ≤ m) :
    a (u - t) = a' (u - t) := by
  refine ha _ (sub_mem_arcStar hu ?_)
  have hm := NeZero.pos m
  rw [pow_succ] at ht
  have : 2 ^ h * 2 * absZ t = 2 * (absZ t * 2 ^ h) := by ring
  omega

/-- `T_p^M f` depends only on `f_p` on `S_p^*`. -/
theorem T_congr {f g : (Fin d → ZMod m) → ℂ} (p : Kafel d m)
    (h : ∀ x ∈ p.Sst, locf f p x = locf g p x) (M : ℕ) (x : Fin d → ZMod m) :
    Tp f p M x = Tp g p M x := by
  unfold Tp
  split_ifs with hx hc
  · have ha : ∀ v ∈ arcStar m p.h p.i, af f p v = af g p v := fun v hv => by
      refine h _ (Kafel.mem_Sst.2 ⟨Kafel.mem_K.1 (p.update_mem_K v), ?_⟩)
      rwa [Function.update_self]
    have hu := (Kafel.mem_S.1 hx).2
    exact congrArg _ (opE_sub_opE_congr (Nat.le_succ _) M
      (fun t ht => eq_on_of_arcStar ha hu t ht))
  · have ha : ∀ v ∈ arcStar m p.h p.i, af f p v = af g p v := fun v hv => by
      refine h _ (Kafel.mem_Sst.2 ⟨Kafel.mem_K.1 (p.update_mem_K v), ?_⟩)
      rwa [Function.update_self]
    have hu := (Kafel.mem_S.1 hx).2
    exact congrArg _ (opD_sub_opE_congr M (fun t ht => eq_on_of_arcStar ha hu t ht))
  · rfl

/-! ## The order on `Γ` -/

private theorem low_digits_lt (γ : Fin d → ZMod m) (j : Fin d) :
    ∑ k ∈ Finset.Iio j, (γ k).val * m ^ (k : ℕ) < m ^ (j : ℕ) := by
  have hm := NeZero.pos m
  have h1 : ∑ k ∈ Finset.Iio j, (γ k).val * m ^ (k : ℕ) ≤
      ∑ k ∈ Finset.Iio j, (m - 1) * m ^ (k : ℕ) :=
    Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (γ k).val_lt)
  have h2 : ∑ k ∈ Finset.Iio j, (m - 1) * m ^ (k : ℕ) =
      ∑ i ∈ Finset.range (j : ℕ), (m - 1) * m ^ i := by
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map]
    rfl
  have h3 := geom_sum_mul_add (m - 1) (j : ℕ)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Finset.sum_mul] at h3
  have h4 : ∑ i ∈ Finset.range (j : ℕ), (m - 1) * m ^ i =
      ∑ i ∈ Finset.range (j : ℕ), m ^ i * (m - 1) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  omega

omit [NeZero m] in
private theorem nu_split (γ : Fin d → ZMod m) (j : Fin d) :
    nu γ = ∑ k ∈ Finset.Iio j, (γ k).val * m ^ (k : ℕ) + (γ j).val * m ^ (j : ℕ) +
      ∑ k with ¬ k ≤ j, (γ k).val * m ^ (k : ℕ) := by
  unfold nu
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k ≤ j)]
  have e : (Finset.univ.filter fun k : Fin d => k ≤ j) = insert j (Finset.Iio j) := by
    rw [Finset.insert_Iio]
    ext k
    simp
  rw [e, Finset.sum_insert (by simp), add_comm ((γ j).val * m ^ (j : ℕ))]

/-- If the digits of `γ` and `N` agree above `j`, and at position `j` the digit of `γ` is smaller,
then `γ < N` in `Γ`. -/
theorem nu_lt_of {γ N : Fin d → ZMod m} (j : Fin d) (hag : ∀ k, j < k → γ k = N k)
    (hlt : (γ j).val < (N j).val) : nu γ < nu N := by
  rw [nu_split γ j, nu_split N j]
  have hhigh : ∑ k with ¬ k ≤ j, (γ k).val * m ^ (k : ℕ) =
      ∑ k with ¬ k ≤ j, (N k).val * m ^ (k : ℕ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hag k (not_le.1 (Finset.mem_filter.1 hk).2)]
  have h1 := low_digits_lt γ j
  have h2 : ((γ j).val + 1) * m ^ (j : ℕ) ≤ (N j).val * m ^ (j : ℕ) :=
    Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem nu_lt_iff {γ N : Fin d → ZMod m} :
    nu γ < nu N ↔ ∃ j, (∀ k, j < k → γ k = N k) ∧ (γ j).val < (N j).val := by
  constructor
  · intro h
    have hne : (Finset.univ.filter fun k => γ k ≠ N k).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
      have e : γ = N := funext fun k => not_not.1 (hc (Finset.mem_univ k))
      rw [e] at h
      exact lt_irrefl _ h
    set j := (Finset.univ.filter fun k => γ k ≠ N k).max' hne with hj
    have hjne : γ j ≠ N j := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    have hag : ∀ k, j < k → γ k = N k := fun k hk => by
      by_contra hc
      have := Finset.le_max' (Finset.univ.filter fun k => γ k ≠ N k) k
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      exact absurd hk (not_lt.2 this)
    have hval : (γ j).val ≠ (N j).val := fun e => hjne (ZMod.val_injective m e)
    refine ⟨j, hag, ?_⟩
    rcases lt_or_gt_of_ne hval with h1 | h1
    · exact h1
    · exact absurd h (not_lt.2 (nu_lt_of j (fun k hk => (hag k hk).symm) h1).le)
  · rintro ⟨j, hag, hlt⟩
    exact nu_lt_of j hag hlt

theorem nu_injective : Function.Injective (nu : (Fin d → ZMod m) → ℕ) := by
  intro γ N h
  by_contra hne
  have : ∃ k, γ k ≠ N k := Function.ne_iff.1 hne
  have hne' : (Finset.univ.filter fun k => γ k ≠ N k).Nonempty := by
    obtain ⟨k, hk⟩ := this
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
  set j := (Finset.univ.filter fun k => γ k ≠ N k).max' hne' with hj
  have hjne : γ j ≠ N j := (Finset.mem_filter.1 (Finset.max'_mem _ hne')).2
  have hag : ∀ k, j < k → γ k = N k := fun k hk => by
    by_contra hc
    have := Finset.le_max' (Finset.univ.filter fun k => γ k ≠ N k) k
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
    exact absurd hk (not_lt.2 this)
  have hval : (γ j).val ≠ (N j).val := fun e => hjne (ZMod.val_injective m e)
  rcases lt_or_gt_of_ne hval with h1 | h1
  · exact absurd h (nu_lt_of j hag h1).ne
  · exact absurd h (nu_lt_of j (fun k hk => (hag k hk).symm) h1).ne'

/-- `{γ < N}` is the disjoint union over the levels `j` of the sets "agreeing with `N` above `j`,
`γ_j < N_j`". -/
theorem sum_nu_lt {E : Type*} [AddCommMonoid E] (g : (Fin d → ZMod m) → E)
    (N : Fin d → ZMod m) :
    ∑ γ with nu γ < nu N, g γ =
      ∑ j, ∑ γ with (∀ k, j < k → γ k = N k) ∧ (γ j).val < (N j).val, g γ := by
  have e : (Finset.univ.filter fun γ => nu γ < nu N) =
      Finset.univ.biUnion fun j : Fin d => Finset.univ.filter fun γ : Fin d → ZMod m =>
        (∀ k, j < k → γ k = N k) ∧ (γ j).val < (N j).val := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact nu_lt_iff
  rw [e, Finset.sum_biUnion]
  intro j _ j' _ hne
  refine Finset.disjoint_left.2 fun γ h1 h2 => ?_
  rw [Finset.mem_filter] at h1 h2
  rcases lt_or_gt_of_ne hne with h | h
  · have := h2.2.2
    rw [h1.2.1 j' h] at this
    exact lt_irrefl _ this
  · have := h1.2.2
    rw [h2.2.1 j h] at this
    exact lt_irrefl _ this

/-! ## One digit on a layer: (2.2) -/

/-- `D_M` on a character of `ℤ/m`. -/
theorem opD_charZ (M : ℕ) (q u : ZMod m) :
    opD M (GroupBasis.charZ m q) u = if q.val < M then GroupBasis.charZ m q u else 0 := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have h1 : ∀ s t : ZMod m, GroupBasis.charZ m s t * GroupBasis.charZ m q (u - t) =
      GroupBasis.charZ m q u * GroupBasis.charZ m (s - q) t := fun s t => by
    have e1 : GroupBasis.charZ m q (u - t) = GroupBasis.charZ m q u * GroupBasis.charZ m (-q) t := by
      rw [sub_eq_add_neg, GroupBasis.charZ_add_right]
      congr 1
      unfold GroupBasis.charZ
      rw [mul_neg, neg_mul]
    rw [e1, sub_eq_add_neg, GroupBasis.charZ_add_left]
    ring
  have h2 : ∀ t, kerD m M t * GroupBasis.charZ m q (u - t) =
      ∑ s : ZMod m with s.val < M,
        (m : ℂ)⁻¹ * GroupBasis.charZ m q u * GroupBasis.charZ m (s - q) t := fun t => by
    unfold kerD
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc, h1, ← mul_assoc]
  unfold opD
  simp only [h2]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, GroupBasis.sum_charZ, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs
  · field_simp
  · rfl

private theorem opD_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (a : ι → ZMod m → ℂ) (M : ℕ)
    (u : ZMod m) :
    opD M (fun v => ∑ γ ∈ s, c γ * a γ v) u = ∑ γ ∈ s, c γ * opD M (a γ) u := by
  unfold opD
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun t _ => ?_
  ring

private theorem chF_update (p : Kafel d m) (γ : Fin d → ZMod m) (v : ZMod m) :
    chF d m γ (Function.update p.z p.j v) = chF d m γ p.z * GroupBasis.charZ m (γ p.j) v := by
  have e : Function.update p.z p.j v = p.z + Pi.single p.j v := by
    funext k
    by_cases hk : k = p.j
    · subst hk
      rw [Function.update_self, Pi.add_apply, Pi.single_eq_same, p.hz _ le_rfl, zero_add]
    · rw [Function.update_of_ne hk, Pi.add_apply, Pi.single_eq_of_ne hk, add_zero]
  rw [e]
  unfold chF
  rw [GroupBasis.charF_add_right, GroupBasis.charF_single]

/-- For `γ ∈ ω_p` and `x ∈ K_p` the character splits into `γ_ω`, a constant of the layer and the
digit `j`. -/
private theorem chF_split (p : Kafel d m) {γ x : Fin d → ZMod m} (hγ : γ ∈ p.om) (hx : x ∈ p.K) :
    chF d m p.n x * chF d m γ p.z * GroupBasis.charZ m (γ p.j) (x p.j) = chF d m γ x := by
  have e : GroupBasis.charZ m (γ p.j) (x p.j) = chF d m γ (Pi.single p.j (x p.j)) :=
    (GroupBasis.charF_single (mm := fun _ : Fin d => m) γ p.j (x p.j)).symm
  rw [e]
  unfold chF GroupBasis.charF
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rcases lt_trichotomy k p.j with hk | hk | hk
  · rw [p.hn k hk.le, Kafel.mem_K.1 hx k hk, Pi.single_eq_of_ne hk.ne]
    simp [GroupBasis.charZ]
  · subst hk
    rw [p.hn _ le_rfl, p.hz _ le_rfl, Pi.single_eq_same]
    simp [GroupBasis.charZ]
  · rw [p.hz k hk.le, Pi.single_eq_of_ne hk.ne', Kafel.mem_om.1 hγ k hk]
    simp [GroupBasis.charZ]

/-- **(2.2)**: `γ_ω(x) D_M a_{K,ω}(u_K(x))` is the sum over `γ ∈ ω` with digit `γ_j < M`. -/
theorem chF_mul_opD_af (f : (Fin d → ZMod m) → ℂ) (p : Kafel d m) (M : ℕ)
    {x : Fin d → ZMod m} (hx : x ∈ p.K) :
    chF d m p.n x * opD M (af f p) (x p.j) =
      ∑ γ ∈ p.om with (γ p.j).val < M, hatF f γ * chF d m γ x := by
  have e : af f p = fun v => ∑ γ ∈ p.om,
      (hatF f γ * chF d m γ p.z) * GroupBasis.charZ m (γ p.j) v := by
    funext v
    unfold af locf
    rw [ite_eq_left (p.update_mem_K v)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [chF_update, mul_assoc]
  rw [e, opD_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [opD_charZ]
  split_ifs with h
  · rw [← chF_split p hγ hx]
    ring
  · ring

/-! ## (2.3) -/

/-- The sum of `T_p^M` over the tiles of one level `j` with `x ∈ S_p`, `N ∈ ω_p` telescopes. -/
private theorem sum_level (hm : 2 ≤ m) (f : (Fin d → ZMod m) → ℂ) (N x : Fin d → ZMod m)
    (j : Fin d) :
    ∑ p ∈ (Finset.univ.filter fun p : Kafel d m => x ∈ p.S ∧ N ∈ p.om) with p.j = j,
        Tp f p (N p.j).val x =
      ∑ γ with (∀ k, j < k → γ k = N k) ∧ (γ j).val < (N j).val, hatF f γ * chF d m γ x := by
  set p₀ : Kafel d m := pelny hm j x N with hp₀
  have hx0 : x ∈ p₀.S := mem_pelny_S.2 fun _ _ => rfl
  have hN0 : N ∈ p₀.om := mem_pelny_om.2 fun _ _ => rfl
  set L := lisc (x j) with hL
  have hmin : ∀ h ∈ Finset.range (L + 1),
      h = 0 ∨ 2 ≤ (arc m (h - 1) (idx h (x j) / 2)).card := fun h hh =>
    minimal_iff_le_lisc.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hh))
  let mk : (h : ℕ) → h ∈ Finset.range (L + 1) → Kafel d m := fun h hh =>
    { two_le := hm, j := j, h := h, i := idx h (x j), z := p₀.z, n := p₀.n,
      hz := p₀.hz, hn := p₀.hn, hne := ⟨x j, mem_arc.2 rfl⟩, hmin := hmin h hh }
  have hS : ∀ h hh, x ∈ (mk h hh).S := fun h hh =>
    Kafel.mem_S.2 ⟨(Kafel.mem_S.1 hx0).1, mem_arc.2 rfl⟩
  have hom : ∀ h hh, N ∈ (mk h hh).om := fun h hh => Kafel.mem_om.2 (Kafel.mem_om.1 hN0)
  set a := af f p₀ with ha
  set u := x j with hu
  set M := (N j).val with hM
  set g : ℕ → ℂ := fun h => chF d m p₀.n x *
    ((if h < L then opE (h + 1) M a u else opD M a u) - opE h M a u) with hg
  have hterm : ∀ h hh, Tp f (mk h hh) (N (mk h hh).j).val x = g h := by
    intro h hh
    have e1 : af f (mk h hh) = a := rfl
    have e2 : Tp f (mk h hh) M x = g h := by
      unfold Tp
      rw [ite_eq_left (hS h hh), e1]
      have e3 : (2 ≤ (arc m h (idx h u)).card) = (h < L) := propext two_le_card_iff_lt_lisc
      simp only [hg, mk, ← hu, e3]
    exact e2
  have hsum : ∑ p ∈ (Finset.univ.filter fun p : Kafel d m => x ∈ p.S ∧ N ∈ p.om) with p.j = j,
      Tp f p (N p.j).val x = ∑ h ∈ Finset.range (L + 1), g h := by
    symm
    refine Finset.sum_bij mk (fun h hh => ?_) (fun h hh h' hh' e => ?_) (fun p hp => ?_)
      (fun h hh => (hterm h hh).symm)
    · rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hS h hh, hom h hh⟩, rfl⟩
    · exact congrArg Kafel.h e
    · rw [Finset.mem_filter, Finset.mem_filter] at hp
      obtain ⟨⟨-, hxp, hNp⟩, hj⟩ := hp
      have hi : p.i = idx p.h u := by
        have := mem_arc.1 (Kafel.mem_S.1 hxp).2
        rw [hj] at this
        exact this.symm
      have hle : p.h ≤ L := by
        have := p.hmin
        rw [hi] at this
        exact minimal_iff_le_lisc.1 this
      have hmem : p.h ∈ Finset.range (L + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hle)
      refine ⟨p.h, hmem, ?_⟩
      have hz : p₀.z = p.z := Kafel.z_eq (p := p₀) (p' := p) hj.symm (p₀.S_subset_K hx0)
        (p.S_subset_K hxp)
      have hn : p₀.n = p.n := Kafel.n_eq (p := p₀) (p' := p) hj.symm hN0 hNp
      exact Kafel.ext hj.symm rfl hi.symm hz hn
  have htel : ∑ h ∈ Finset.range (L + 1), g h = chF d m p₀.n x * opD M a u := by
    simp only [hg]
    rw [← Finset.mul_sum]
    refine congrArg _ ?_
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl L)]
    have : ∑ h ∈ Finset.range L, ((if h < L then opE (h + 1) M a u else opD M a u) - opE h M a u) =
        ∑ h ∈ Finset.range L, (opE (h + 1) M a u - opE h M a u) :=
      Finset.sum_congr rfl fun h hh => by rw [ite_eq_left (Finset.mem_range.1 hh)]
    rw [this, Finset.sum_range_sub (fun h => opE h M a u), opE_zero]
    ring
  rw [hsum, htel, ha, hu, hM]
  have h22 := chF_mul_opD_af f p₀ (N j).val (p₀.S_subset_K hx0)
  refine h22.trans (Finset.sum_congr ?_ fun _ _ => rfl)
  ext γ
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [hp₀, mem_pelny_om]
  rfl

/-- **(2.3)**: `S_N f(x) = ∑_{p : x ∈ S_p, N ∈ ω_p} T_p^{N_{j(p)}} f(x)`. -/
theorem CP_univ (f : (Fin d → ZMod m) → ℂ) (N x : Fin d → ZMod m) :
    CP Finset.univ f N x = SumN f (nu N) x := by
  unfold CP SumN
  rcases lt_or_ge m 2 with hm | hm
  · have : Subsingleton (ZMod m) := by
      have h1 : m = 1 := by
        have := NeZero.ne m
        omega
      subst h1
      infer_instance
    have e1 : (Finset.univ.filter fun p : Kafel d m => x ∈ p.S ∧ N ∈ p.om) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun p _ _ => absurd p.two_le (not_le.2 hm)
    have e2 : (Finset.univ.filter fun γ : Fin d → ZMod m => nu γ < nu N) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun γ _ h => by
        rw [Subsingleton.elim γ N] at h
        exact lt_irrefl _ h
    rw [e1, e2, Finset.sum_empty, Finset.sum_empty]
  · rw [← Finset.sum_fiberwise _ (fun p : Kafel d m => p.j), sum_nu_lt]
    exact Finset.sum_congr rfl fun j _ => sum_level hm f N x j

variable {J : ℕ} {s : ℝ}

/-- **(2.3)** for the linearized form. -/
theorem form_univ (L : Lin d m J s) (f : (Fin d → ZMod m) → ℂ) :
    form L .univ f = ∑ x ∈ L.E, ∑ l : Fin J, L.w x l *
      (SumN f (nu (L.N x l.succ)) x - SumN f (nu (L.N x l.castSucc)) x) := by
  unfold form
  simp only [CP_univ]

/-! ## Additivity over tiles -/

theorem CP_union {P Q : Finset (Kafel d m)} (h : Disjoint P Q) (f : (Fin d → ZMod m) → ℂ)
    (N x : Fin d → ZMod m) : CP (P ∪ Q) f N x = CP P f N x + CP Q f N x := by
  unfold CP
  rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter h)]

theorem form_union (L : Lin d m J s) (f : (Fin d → ZMod m) → ℂ) {P Q : Finset (Kafel d m)}
    (h : Disjoint P Q) : form L (P ∪ Q) f = form L P f + form L Q f := by
  unfold form
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [CP_union h, CP_union h]
  ring

theorem form_empty (L : Lin d m J s) (f : (Fin d → ZMod m) → ℂ) : form L ∅ f = 0 := by
  simp [form, CP]

theorem form_biUnion {ι : Type*} (L : Lin d m J s) (f : (Fin d → ZMod m) → ℂ) (t : Finset ι)
    (P : ι → Finset (Kafel d m)) (h : (t : Set ι).PairwiseDisjoint P) :
    form L (t.biUnion P) f = ∑ k ∈ t, form L (P k) f := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty, form_empty, Finset.sum_empty]
  | insert a t ha ih =>
    have hdis : Disjoint (P a) (t.biUnion P) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact h (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb)
        (fun e => ha (e ▸ hb))
    rw [Finset.biUnion_insert, form_union L f hdis, Finset.sum_insert ha,
      ih (h.subset (by simp))]

end CompactVariation

#print axioms CompactVariation.Kafel.card_Sst_le
#print axioms CompactVariation.T_congr
#print axioms CompactVariation.form_univ
#print axioms CompactVariation.form_union
#print axioms CompactVariation.form_biUnion
