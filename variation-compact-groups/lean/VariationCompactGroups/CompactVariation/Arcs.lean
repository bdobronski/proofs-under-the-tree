import VariationCompactGroups.CompactVariation.Tiles

/-!
# Positive part: arithmetic of arcs

Reference: `variation-compact-groups.tex`, Part I, Lemma 1.3.
Here arcs are given by the formula `arc m h i = {u : ⌊u 2^h / m⌋ = i}`, so the proofs differ from
those in the paper (computations with integer parts instead of induction over the subdivisions).

* lengths: `card_arc_mul_lt`, `lt_card_arc_mul`, `abs_card_arc_sub_lt` (1.3(1)),
  `card_arc_le_succ`;
* 1.3(2): `sub_mem_arcStar`, `mem_arcStar_of_absZ_sub`;
* 1.3(3): `card_arcStar_le`; the version for the covering in Lemma 6.1: `arcBig`,
  `arcStar_subset_arcBig`, `card_arcBig_le`;
* 1.3(5): `two_pow_lt_and_card_of_two_le`, `two_pow_le_two_mul`, `absZ_sub_mul_lt`;
* halves of an arc: `arc_eq_union_children`, `card_arc_le_three_mul_child`;
* neighbours: `arcStar_eq_union`, `arc_subset_arcStar_symm`, `exists_coarse_neighbour`;
* the chain of arcs over a point: `lisc`, `two_le_card_iff_lt_lisc`, `minimal_iff_le_lisc`;
* every nonempty arc is the arc of a tile of no larger level:
  `exists_minimal_level`, `exists_kafel_of_arc`, `Kafel.exists_neighbour`.
-/

open scoped ENNReal

noncomputable section

namespace CompactVariation

variable {d m : ℕ} [NeZero m]

/-! ## Lengths of arcs -/

theorem idx_eq_iff {h i : ℕ} {u : ZMod m} :
    idx h u = i ↔ i * m ≤ u.val * 2 ^ h ∧ u.val * 2 ^ h < (i + 1) * m := by
  have hm : 0 < m := NeZero.pos m
  unfold idx
  constructor
  · rintro rfl
    have h1 := Nat.div_add_mod (u.val * 2 ^ h) m
    have h2 := Nat.mod_lt (u.val * 2 ^ h) hm
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (u.val * 2 ^ h / m) m]
    omega
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 h2

theorem lt_two_pow_of_arc_nonempty {h i : ℕ} (hne : (arc m h i).Nonempty) : i < 2 ^ h := by
  obtain ⟨u, hu⟩ := hne
  rw [← mem_arc.1 hu]
  exact idx_lt _ _

/-- The starting point of an arc: `⌈i m / q⌉`. -/
private def cl (m q i : ℕ) : ℕ := (i * m + q - 1) / q

omit [NeZero m] in
private theorem cl_le_iff {q i v : ℕ} (hq : 0 < q) : cl m q i ≤ v ↔ i * m ≤ v * q := by
  unfold cl
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hq, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
  omega

omit [NeZero m] in
private theorem cl_mul_lt {q i : ℕ} (hq : 0 < q) : cl m q i * q < i * m + q := by
  have h1 : cl m q i * q ≤ i * m + q - 1 := Nat.div_mul_le_self _ _
  omega

private theorem card_arc_eq {h i : ℕ} (hi : i < 2 ^ h) :
    (arc m h i).card = cl m (2 ^ h) (i + 1) - cl m (2 ^ h) i := by
  have hq : 0 < 2 ^ h := by positivity
  have himg : (arc m h i).image ZMod.val =
      Finset.Ico (cl m (2 ^ h) i) (cl m (2 ^ h) (i + 1)) := by
    ext v
    simp only [Finset.mem_image, mem_arc, Finset.mem_Ico]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h1, h2⟩ := idx_eq_iff.1 hu
      refine ⟨(cl_le_iff hq).2 h1, ?_⟩
      rw [← not_le, cl_le_iff hq, not_le]
      exact h2
    · rintro ⟨h1, h2⟩
      rw [cl_le_iff hq] at h1
      rw [← not_le, cl_le_iff hq, not_le] at h2
      have h3 : (i + 1) * m ≤ 2 ^ h * m := Nat.mul_le_mul_right m hi
      have hv : v < m := by
        refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ h) ?_
        rw [Nat.mul_comm m]
        omega
      refine ⟨(v : ZMod m), idx_eq_iff.2 ?_, ZMod.val_cast_of_lt hv⟩
      rw [ZMod.val_cast_of_lt hv]
      exact ⟨h1, h2⟩
  rw [← Finset.card_image_of_injective _ (ZMod.val_injective m), himg, Nat.card_Ico]

/-- Lemma 1.3(1), upper bound: `ℓ 2^h < m + 2^h`. -/
theorem card_arc_mul_lt {h i : ℕ} (hi : i < 2 ^ h) :
    (arc m h i).card * 2 ^ h < m + 2 ^ h := by
  have hq : 0 < 2 ^ h := by positivity
  have h1 : i * m ≤ cl m (2 ^ h) i * 2 ^ h := (cl_le_iff hq).1 le_rfl
  have h2 : cl m (2 ^ h) (i + 1) * 2 ^ h < (i + 1) * m + 2 ^ h := cl_mul_lt hq
  rw [Nat.add_mul i 1 m, Nat.one_mul] at h2
  rw [card_arc_eq hi, Nat.sub_mul]
  have := NeZero.pos m
  omega

/-- Lemma 1.3(1), lower bound: `m < ℓ 2^h + 2^h`. -/
theorem lt_card_arc_mul {h i : ℕ} (hi : i < 2 ^ h) :
    m < (arc m h i).card * 2 ^ h + 2 ^ h := by
  have hq : 0 < 2 ^ h := by positivity
  have h1 : (i + 1) * m ≤ cl m (2 ^ h) (i + 1) * 2 ^ h := (cl_le_iff hq).1 le_rfl
  have h2 : cl m (2 ^ h) i * 2 ^ h < i * m + 2 ^ h := cl_mul_lt hq
  rw [Nat.add_mul i 1 m, Nat.one_mul] at h1
  rw [card_arc_eq hi, Nat.sub_mul]
  have := NeZero.pos m
  omega

/-- Lemma 1.3(1): `|ℓ(S) - m 2^{-h}| < 1`. -/
theorem abs_card_arc_sub_lt {h i : ℕ} (hi : i < 2 ^ h) :
    |((arc m h i).card : ℝ) - m / 2 ^ h| < 1 := by
  have hq : (0 : ℝ) < 2 ^ h := by positivity
  have h1 : ((arc m h i).card : ℝ) * 2 ^ h < m + 2 ^ h := by
    exact_mod_cast card_arc_mul_lt (m := m) hi
  have h2 : (m : ℝ) < (arc m h i).card * 2 ^ h + 2 ^ h := by
    exact_mod_cast lt_card_arc_mul (m := m) hi
  have h3 : ((m : ℝ) / 2 ^ h) * 2 ^ h = m := div_mul_cancel₀ _ hq.ne'
  rw [abs_sub_lt_iff]
  constructor
  · refine lt_of_mul_lt_mul_right ?_ hq.le
    rw [sub_mul, h3]
    linarith
  · refine lt_of_mul_lt_mul_right ?_ hq.le
    rw [sub_mul, h3]
    linarith

/-- The lengths of arcs of the same level differ by at most `1`. -/
theorem card_arc_le_succ {h i i' : ℕ} (hi : i < 2 ^ h) (hi' : i' < 2 ^ h) :
    (arc m h i').card ≤ (arc m h i).card + 1 := by
  have h1 := card_arc_mul_lt (m := m) hi'
  have h2 := lt_card_arc_mul (m := m) hi
  have h3 : (arc m h i').card * 2 ^ h < ((arc m h i).card + 2) * 2 ^ h := by
    rw [Nat.add_mul]
    omega
  have := Nat.lt_of_mul_lt_mul_right h3
  omega

/-! ## Neighbours -/

theorem arcStar_eq_union (h i : ℕ) : arcStar m h i =
    arc m h i ∪ arc m h ((i + 1) % 2 ^ h) ∪ arc m h ((i + 2 ^ h - 1) % 2 ^ h) := by
  ext u
  simp only [Finset.mem_union, mem_arc, mem_arcStar, or_assoc]

/-- Lemma 1.3(3): `ℓ(S^*) ≤ 7 ℓ(S)`. -/
theorem card_arcStar_le {h i : ℕ} (hne : (arc m h i).Nonempty) :
    (arcStar m h i).card ≤ 7 * (arc m h i).card := by
  have hi := lt_two_pow_of_arc_nonempty hne
  have hq : 0 < 2 ^ h := by positivity
  have h0 : 0 < (arc m h i).card := Finset.card_pos.2 hne
  have h1 := card_arc_le_succ (m := m) hi (Nat.mod_lt (i + 1) hq)
  have h2 := card_arc_le_succ (m := m) hi (Nat.mod_lt (i + 2 ^ h - 1) hq)
  have h3 := Finset.card_union_le (arc m h i ∪ arc m h ((i + 1) % 2 ^ h))
    (arc m h ((i + 2 ^ h - 1) % 2 ^ h))
  have h4 := Finset.card_union_le (arc m h i) (arc m h ((i + 1) % 2 ^ h))
  rw [arcStar_eq_union]
  omega

private theorem succ_mod_eq {i q : ℕ} (hi : i < q) :
    (i + 1) % q = if i + 1 = q then 0 else i + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem pred_mod_eq {i q : ℕ} (hi : i < q) :
    (i + q - 1) % q = if i = 0 then q - 1 else i - 1 := by
  split_ifs with h
  · rw [h, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show i + q - 1 = i - 1 + q by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- `u ∈ S^*` when the index of the arc of the point `u` differs from `i` by at most `1`
modulo `2^h`. -/
theorem mem_arcStar_iff_dvd {h i : ℕ} (hi : i < 2 ^ h) {u : ZMod m} :
    u ∈ arcStar m h i ↔
      ∃ e : ℤ, -1 ≤ e ∧ e ≤ 1 ∧ ((2 ^ h : ℕ) : ℤ) ∣ (idx h u : ℤ) - i - e := by
  have hx := idx_lt h u
  rw [mem_arcStar, succ_mod_eq hi, pred_mod_eq hi]
  generalize 2 ^ h = q at hi hx ⊢
  generalize idx h u = x at hx ⊢
  constructor
  · rintro (h1 | h1 | h1)
    · exact ⟨0, by omega, by omega, ⟨0, by omega⟩⟩
    · split_ifs at h1 with h2
      · exact ⟨1, by omega, by omega, ⟨-1, by omega⟩⟩
      · exact ⟨1, by omega, by omega, ⟨0, by omega⟩⟩
    · split_ifs at h1 with h2
      · exact ⟨-1, by omega, by omega, ⟨1, by omega⟩⟩
      · exact ⟨-1, by omega, by omega, ⟨0, by omega⟩⟩
  · rintro ⟨e, he1, he2, k, hk⟩
    have hq : (0 : ℤ) < q := by omega
    have hk1 : -1 ≤ k := by
      by_contra hc
      have : (q : ℤ) * k ≤ (q : ℤ) * (-2) := mul_le_mul_of_nonneg_left (by omega) hq.le
      omega
    have hk2 : k ≤ 1 := by
      by_contra hc
      have : (q : ℤ) * 2 ≤ (q : ℤ) * k := mul_le_mul_of_nonneg_left (by omega) hq.le
      omega
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    all_goals
      obtain rfl | rfl | rfl : e = -1 ∨ e = 0 ∨ e = 1 := by omega
      all_goals split_ifs <;> omega

/-- Adjacency of arcs of the same level is symmetric. -/
theorem arc_subset_arcStar_symm {h i i' : ℕ} (hi : i < 2 ^ h) {v : ZMod m} (hv : v ∈ arc m h i')
    (hvs : v ∈ arcStar m h i) : arc m h i ⊆ arcStar m h i' := by
  have hi' : i' < 2 ^ h := lt_two_pow_of_arc_nonempty ⟨v, hv⟩
  obtain ⟨e, he1, he2, hd⟩ := (mem_arcStar_iff_dvd hi).1 hvs
  rw [mem_arc.1 hv] at hd
  intro u hu
  refine (mem_arcStar_iff_dvd hi').2 ⟨-e, by omega, by omega, ?_⟩
  rw [mem_arc.1 hu]
  have : (i : ℤ) - i' - -e = -((i' : ℤ) - i - e) := by ring
  rw [this]
  exact hd.neg_right

/-- Used in Step 1 of Lemma 5.2: a neighbour `S` of the arc `S'` at level `h` lies in a single arc
of level `h'' ≤ h` which is equal or adjacent to the arc `S'' ⊇ S'`. -/
theorem exists_coarse_neighbour {h h'' i i' i'' : ℕ} (hle : h'' ≤ h) (hne : (arc m h i).Nonempty)
    (hne' : (arc m h i').Nonempty) (hsub : arc m h i' ⊆ arc m h'' i'')
    (hnb : arc m h i ⊆ arcStar m h i') :
    ∃ s, arc m h i ⊆ arc m h'' s ∧ arc m h'' s ⊆ arcStar m h'' i'' := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨v, hv⟩ := hne'
  refine ⟨idx h'' w, arc_nested hle hw (mem_arc.2 rfl), fun y hy => ?_⟩
  have h1 := mem_arcStar.1 (arcStar_mono hle hv (hsub hv) (hnb hw))
  rw [mem_arc] at hy
  rw [mem_arcStar, hy]
  exact h1

/-! ## Enlargement of an arc (the covering in Lemma 6.1) -/

variable (m) in
/-- The union of the arcs of level `h` whose indices differ from `i` by at most `3` modulo `2^h`. -/
def arcBig (h i : ℕ) : Finset (ZMod m) := Finset.univ.filter fun u =>
  ∃ e ∈ Finset.Icc (-3 : ℤ) 3, ((2 ^ h : ℕ) : ℤ) ∣ (idx h u : ℤ) - i - e

theorem mem_arcBig {h i : ℕ} {u : ZMod m} : u ∈ arcBig m h i ↔
    ∃ e ∈ Finset.Icc (-3 : ℤ) 3, ((2 ^ h : ℕ) : ℤ) ∣ (idx h u : ℤ) - i - e := by
  simp [arcBig]

theorem arcStar_subset_arcBig_self {h i : ℕ} (hi : i < 2 ^ h) : arcStar m h i ⊆ arcBig m h i := by
  intro u hu
  obtain ⟨e, he1, he2, hd⟩ := (mem_arcStar_iff_dvd hi).1 hu
  exact mem_arcBig.2 ⟨e, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hd⟩

/-- If `S'^*` meets `S^*` and the level of `S'` is not lower, then `S'^*` lies in the enlargement
of `S`. -/
theorem arcStar_subset_arcBig {h h' i i' : ℕ} (hle : h ≤ h') (hi : i < 2 ^ h)
    (hne : (arc m h' i').Nonempty) (hint : (arcStar m h' i' ∩ arcStar m h i).Nonempty) :
    arcStar m h' i' ⊆ arcBig m h i := by
  obtain ⟨v, hv⟩ := hne
  have hs : idx h v < 2 ^ h := idx_lt h v
  have hmono : arcStar m h' i' ⊆ arcStar m h (idx h v) := arcStar_mono hle hv (mem_arc.2 rfl)
  obtain ⟨w, hw⟩ := hint
  rw [Finset.mem_inter] at hw
  obtain ⟨e1, a1, b1, d1⟩ := (mem_arcStar_iff_dvd hs).1 (hmono hw.1)
  obtain ⟨e2, a2, b2, d2⟩ := (mem_arcStar_iff_dvd hi).1 hw.2
  intro y hy
  obtain ⟨e3, a3, b3, d3⟩ := (mem_arcStar_iff_dvd hs).1 (hmono hy)
  refine mem_arcBig.2 ⟨e3 - e1 + e2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  have key : (idx h y : ℤ) - i - (e3 - e1 + e2) =
      ((idx h y : ℤ) - idx h v - e3) - ((idx h w : ℤ) - idx h v - e1) +
        ((idx h w : ℤ) - i - e2) := by ring
  rw [key]
  exact dvd_add (dvd_sub d3 d1) d2

theorem card_arcBig_le {h i : ℕ} (hne : (arc m h i).Nonempty) :
    (arcBig m h i).card ≤ 14 * (arc m h i).card := by
  have hi := lt_two_pow_of_arc_nonempty hne
  have h0 : 0 < (arc m h i).card := Finset.card_pos.2 hne
  have hq : (0 : ℤ) < ((2 ^ h : ℕ) : ℤ) := by positivity
  have hsub : arcBig m h i ⊆ (Finset.Icc (-3 : ℤ) 3).biUnion fun e =>
      arc m h (((i : ℤ) + e) % ((2 ^ h : ℕ) : ℤ)).toNat := by
    intro u hu
    obtain ⟨e, he, hd⟩ := mem_arcBig.1 hu
    refine Finset.mem_biUnion.2 ⟨e, he, mem_arc.2 ?_⟩
    have h1 : ((i : ℤ) + e) % ((2 ^ h : ℕ) : ℤ) = (idx h u : ℤ) := by
      have h2 : (i : ℤ) + e ≡ (idx h u : ℤ) [ZMOD ((2 ^ h : ℕ) : ℤ)] := by
        refine Int.modEq_iff_dvd.2 ?_
        rwa [← sub_sub]
      rw [h2.eq]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast idx_lt h u)
    rw [h1, Int.toNat_natCast]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hbound : ∀ e ∈ Finset.Icc (-3 : ℤ) 3,
      (arc m h (((i : ℤ) + e) % ((2 ^ h : ℕ) : ℤ)).toNat).card ≤ 2 * (arc m h i).card := by
    intro e _
    have h1 := Int.emod_nonneg ((i : ℤ) + e) hq.ne'
    have h2 := Int.emod_lt_of_pos ((i : ℤ) + e) hq
    have h3 := card_arc_le_succ (m := m) hi
      (i' := (((i : ℤ) + e) % ((2 ^ h : ℕ) : ℤ)).toNat) (by omega)
    omega
  refine (Finset.sum_le_sum hbound).trans (le_of_eq ?_)
  rw [Finset.sum_const, Int.card_Icc, show (3 + 1 - (-3 : ℤ)).toNat = 7 from rfl, smul_eq_mul]
  omega

/-! ## Halves of an arc -/

theorem arc_eq_union_children (h i : ℕ) :
    arc m h i = arc m (h + 1) (2 * i) ∪ arc m (h + 1) (2 * i + 1) := by
  ext u
  have h1 := idx_add_div h 1 u
  rw [pow_one] at h1
  simp only [Finset.mem_union, mem_arc]
  omega

theorem disjoint_children (h i : ℕ) :
    Disjoint (arc m (h + 1) (2 * i)) (arc m (h + 1) (2 * i + 1)) := by
  refine Finset.disjoint_left.2 fun u h1 h2 => ?_
  rw [mem_arc] at h1 h2
  omega

theorem card_arc_eq_add_children (h i : ℕ) :
    (arc m h i).card = (arc m (h + 1) (2 * i)).card + (arc m (h + 1) (2 * i + 1)).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_children h i), ← arc_eq_union_children]

/-- Each half of an arc with at least two elements has at least `1/3` of its length. -/
theorem card_arc_le_three_mul_child {h i c : ℕ} (hc : 2 ≤ (arc m h i).card) (h1 : 2 * i ≤ c)
    (h2 : c ≤ 2 * i + 1) : (arc m h i).card ≤ 3 * (arc m (h + 1) c).card := by
  have h0 : 0 < (arc m h i).card := by omega
  have hi : i < 2 ^ h := lt_two_pow_of_arc_nonempty (Finset.card_pos.1 h0)
  have ha : 2 * i < 2 ^ (h + 1) := by rw [pow_succ]; omega
  have hb : 2 * i + 1 < 2 ^ (h + 1) := by rw [pow_succ]; omega
  have e := card_arc_eq_add_children (m := m) h i
  have l1 := card_arc_le_succ (m := m) ha hb
  have l2 := card_arc_le_succ (m := m) hb ha
  obtain rfl | rfl : c = 2 * i ∨ c = 2 * i + 1 := by omega
  all_goals omega

theorem child_nonempty {h i c : ℕ} (hc : 2 ≤ (arc m h i).card) (h1 : 2 * i ≤ c)
    (h2 : c ≤ 2 * i + 1) : (arc m (h + 1) c).Nonempty := by
  have := card_arc_le_three_mul_child hc h1 h2
  exact Finset.card_pos.1 (by omega)

/-! ## Levels -/

/-- Lemma 1.3(5): for an arc with at least two elements, `2^h < m` and `ℓ 2^h < 2m`. -/
theorem two_pow_lt_and_card_of_two_le {h i : ℕ} (hc : 2 ≤ (arc m h i).card) :
    2 ^ h < m ∧ (arc m h i).card * 2 ^ h < 2 * m := by
  have h1 := lt_of_two_le_card hc
  have h2 := card_arc_mul_lt (m := m)
    (lt_two_pow_of_arc_nonempty (h := h) (i := i)
      (Finset.card_pos.1 (by omega : 0 < (arc m h i).card)))
  exact ⟨h1, by omega⟩

/-- Lemma 1.3(5): for a minimal level, `2^h ≤ 2m`. -/
theorem two_pow_le_two_mul {h i : ℕ} (hmin : h = 0 ∨ 2 ≤ (arc m (h - 1) (i / 2)).card) :
    2 ^ h ≤ 2 * m := by
  have hm := NeZero.pos m
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · rw [h0, pow_zero]
    omega
  · have h1 := lt_of_two_le_card (hmin.resolve_left h0.ne')
    have h2 : 2 ^ h = 2 ^ (h - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega

theorem Kafel.two_pow_h_le (p : Kafel d m) : 2 ^ p.h ≤ 2 * m := two_pow_le_two_mul p.hmin

theorem Kafel.i_lt (p : Kafel d m) : p.i < 2 ^ p.h := lt_two_pow_of_arc_nonempty p.hne

/-! ## Distance in `ℤ/m` -/

/-- `|t|` does not exceed the absolute value of any representative. -/
theorem absZ_le_natAbs {t : ZMod m} {y : ℤ} (hy : (y : ZMod m) = t) : absZ t ≤ y.natAbs :=
  ZMod.natAbs_min_of_le_div_two m _ _ (by rw [ZMod.coe_valMinAbs, hy])
    (ZMod.natAbs_valMinAbs_le t)

/-- Two points of one arc: `|u - v| 2^h < m`. -/
theorem absZ_sub_mul_lt {h i : ℕ} {u v : ZMod m} (hu : u ∈ arc m h i) (hv : v ∈ arc m h i) :
    absZ (u - v) * 2 ^ h < m := by
  obtain ⟨u1, u2⟩ := idx_eq_iff.1 (mem_arc.1 hu)
  obtain ⟨v1, v2⟩ := idx_eq_iff.1 (mem_arc.1 hv)
  rw [Nat.add_mul, Nat.one_mul] at u2 v2
  have h1 : absZ (u - v) ≤ ((u.val : ℤ) - v.val).natAbs :=
    absZ_le_natAbs (by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) ?_
  rcases le_total v.val u.val with h2 | h2
  · rw [show ((u.val : ℤ) - v.val).natAbs = u.val - v.val by omega, Nat.sub_mul]
    omega
  · rw [show ((u.val : ℤ) - v.val).natAbs = v.val - u.val by omega, Nat.sub_mul]
    omega

/-- Lemma 1.3(2): if `u ∈ S` and `|t| < m 2^{-h}`, then `u - t ∈ S^*`. -/
theorem sub_mem_arcStar {h i : ℕ} {u t : ZMod m} (hu : u ∈ arc m h i)
    (ht : absZ t * 2 ^ h < m) : u - t ∈ arcStar m h i := by
  have hm : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  have hi : i < 2 ^ h := lt_two_pow_of_arc_nonempty ⟨u, hu⟩
  obtain ⟨u1, u2⟩ := idx_eq_iff.1 (mem_arc.1 hu)
  set τ : ℤ := t.valMinAbs with hτ
  set a : ℤ := (u.val : ℤ) - τ with ha
  have hcast : (a : ZMod m) = u - t := by
    rw [ha, hτ]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hval : ((u - t).val : ℤ) = a % (m : ℤ) := by
    rw [← hcast]
    exact ZMod.val_intCast a
  have habs : τ.natAbs * 2 ^ h < m := ht
  have h1 : |τ| * ((2 ^ h : ℕ) : ℤ) < m := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast habs
  have hq : (0 : ℤ) ≤ ((2 ^ h : ℕ) : ℤ) := by positivity
  have h2 : τ * ((2 ^ h : ℕ) : ℤ) < m :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self τ) hq) h1
  have h3 : -(m : ℤ) < τ * ((2 ^ h : ℕ) : ℤ) := by
    have h4 := mul_le_mul_of_nonneg_right (neg_le_abs τ) hq
    rw [neg_mul] at h4
    omega
  set f : ℤ := a * ((2 ^ h : ℕ) : ℤ) / (m : ℤ) with hf
  have u1' : (i : ℤ) * m ≤ (u.val : ℤ) * ((2 ^ h : ℕ) : ℤ) := by exact_mod_cast u1
  have u2' : (u.val : ℤ) * ((2 ^ h : ℕ) : ℤ) < ((i : ℤ) + 1) * m := by exact_mod_cast u2
  have haq : a * ((2 ^ h : ℕ) : ℤ) =
      (u.val : ℤ) * ((2 ^ h : ℕ) : ℤ) - τ * ((2 ^ h : ℕ) : ℤ) := by
    rw [ha, sub_mul]
  have f1 : (i : ℤ) - 1 ≤ f := by
    rw [hf, Int.le_ediv_iff_mul_le hm, haq, sub_mul, one_mul]
    omega
  have f2 : f < (i : ℤ) + 2 := by
    rw [hf, Int.ediv_lt_iff_lt_mul hm, haq]
    have : ((i : ℤ) + 2) * m = ((i : ℤ) + 1) * m + m := by ring
    omega
  refine (mem_arcStar_iff_dvd hi).2 ⟨f - i, by omega, by omega, ?_⟩
  have hidx : (idx h (u - t) : ℤ) = f - a / (m : ℤ) * ((2 ^ h : ℕ) : ℤ) := by
    have h5 : (idx h (u - t) : ℤ) = ((u - t).val : ℤ) * ((2 ^ h : ℕ) : ℤ) / (m : ℤ) := by
      unfold idx
      push_cast
      rfl
    have h6 : a % (m : ℤ) * ((2 ^ h : ℕ) : ℤ) =
        a * ((2 ^ h : ℕ) : ℤ) + -(a / (m : ℤ) * ((2 ^ h : ℕ) : ℤ)) * m := by
      rw [Int.emod_def]
      ring
    rw [h5, hval, h6, Int.add_mul_ediv_right _ _ hm.ne', ← hf, ← sub_eq_add_neg]
  refine ⟨-(a / (m : ℤ)), ?_⟩
  rw [hidx]
  ring

/-- Lemma 1.3(2), stated with the distance between points. -/
theorem mem_arcStar_of_absZ_sub {h i : ℕ} {u v : ZMod m} (hu : u ∈ arc m h i)
    (hv : absZ (u - v) * 2 ^ h < m) : v ∈ arcStar m h i := by
  have := sub_mem_arcStar hu hv
  rwa [sub_sub_cancel] at this

/-! ## The chain of arcs over a point -/

theorem exists_leaf (u : ZMod m) : ∃ h, ¬ 2 ≤ (arc m h (idx h u)).card := by
  refine ⟨m, fun hc => ?_⟩
  exact absurd (lt_of_two_le_card hc) (not_lt.2 (Nat.lt_two_pow_self (n := m)).le)

/-- The level of the leaf over the point `u`: the least `h` for which the arc containing `u` has
`≤ 1` element. -/
def lisc (u : ZMod m) : ℕ := by
  classical
  exact Nat.find (exists_leaf u)

theorem two_le_card_iff_lt_lisc {h : ℕ} {u : ZMod m} :
    2 ≤ (arc m h (idx h u)).card ↔ h < lisc u := by
  classical
  constructor
  · intro hc
    by_contra hlt
    rw [not_lt] at hlt
    have h1 : ¬ 2 ≤ (arc m (lisc u) (idx (lisc u) u)).card := Nat.find_spec (exists_leaf u)
    have h2 : arc m h (idx h u) ⊆ arc m (lisc u) (idx (lisc u) u) :=
      arc_nested hlt (mem_arc.2 rfl) (mem_arc.2 rfl)
    exact h1 (hc.trans (Finset.card_le_card h2))
  · intro hlt
    exact not_not.1 (Nat.find_min (exists_leaf u) hlt)

/-- The minimal levels over `u` are exactly `0, …, lisc u`. -/
theorem minimal_iff_le_lisc {h : ℕ} {u : ZMod m} :
    (h = 0 ∨ 2 ≤ (arc m (h - 1) (idx h u / 2)).card) ↔ h ≤ lisc u := by
  cases h with
  | zero => simp
  | succ t =>
    have e : idx (t + 1) u / 2 = idx t u := by
      have := idx_add_div t 1 u
      rwa [pow_one] at this
    rw [Nat.add_sub_cancel, e, two_le_card_iff_lt_lisc]
    omega

/-! ## Every nonempty arc is the arc of a tile -/

/-- A nonempty arc of level `h` occurs at some minimal level `h' ≤ h`. -/
theorem exists_minimal_level {h i : ℕ} (hne : (arc m h i).Nonempty) :
    ∃ h' i', h' ≤ h ∧ arc m h' i' = arc m h i ∧
      (h' = 0 ∨ 2 ≤ (arc m (h' - 1) (i' / 2)).card) := by
  induction h generalizing i with
  | zero => exact ⟨0, i, le_rfl, rfl, Or.inl rfl⟩
  | succ t ih =>
    by_cases hc : 2 ≤ (arc m t (i / 2)).card
    · exact ⟨t + 1, i, le_rfl, rfl, Or.inr (by rwa [Nat.add_sub_cancel])⟩
    obtain ⟨u, hu⟩ := hne
    have hut : u ∈ arc m t (i / 2) := by
      have h1 := idx_add_div t 1 u
      rw [pow_one] at h1
      rw [mem_arc, ← h1, mem_arc.1 hu]
    have hsub : arc m (t + 1) i ⊆ arc m t (i / 2) := arc_nested (by omega) hu hut
    have heq : arc m (t + 1) i = arc m t (i / 2) := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      have h2 : 0 < (arc m (t + 1) i).card := Finset.card_pos.2 ⟨u, hu⟩
      omega
    obtain ⟨h', i', hle, he, hm'⟩ := ih (i := i / 2) ⟨u, hut⟩
    exact ⟨h', i', by omega, he.trans heq.symm, hm'⟩

/-- Every nonempty arc of level `h` is the arc of a tile (with the given `j, z, n`) of
level `≤ h`. -/
theorem exists_kafel_of_arc (hm : 2 ≤ m) (j : Fin d) (z n : Fin d → ZMod m)
    (hz : ∀ k, j ≤ k → z k = 0) (hn : ∀ k, k ≤ j → n k = 0) {h i : ℕ}
    (hne : (arc m h i).Nonempty) :
    ∃ q : Kafel d m, q.j = j ∧ q.z = z ∧ q.n = n ∧ q.h ≤ h ∧ arc m q.h q.i = arc m h i := by
  obtain ⟨h', i', hle, he, hmin⟩ := exists_minimal_level hne
  exact ⟨⟨hm, j, h', i', z, n, hz, hn, he ▸ hne, hmin⟩, rfl, rfl, rfl, hle, he⟩

/-- A neighbour (any nonempty arc of level `p.h` in the same layer) as a tile with the same
`j, z, n` and level `≤ p.h`. -/
theorem Kafel.exists_neighbour (p : Kafel d m) {i' : ℕ} (hne : (arc m p.h i').Nonempty) :
    ∃ q : Kafel d m, q.j = p.j ∧ q.z = p.z ∧ q.n = p.n ∧ q.h ≤ p.h ∧
      arc m q.h q.i = arc m p.h i' :=
  exists_kafel_of_arc p.two_le p.j p.z p.n p.hz p.hn hne

theorem Kafel.K_congr {p q : Kafel d m} (hj : p.j = q.j) (hz : p.z = q.z) : p.K = q.K := by
  unfold Kafel.K
  rw [hj, hz]

theorem Kafel.om_congr {p q : Kafel d m} (hj : p.j = q.j) (hn : p.n = q.n) : p.om = q.om := by
  unfold Kafel.om
  rw [hj, hn]

theorem locf_congr_tile (f : (Fin d → ZMod m) → ℂ) {p q : Kafel d m} (hj : p.j = q.j)
    (hz : p.z = q.z) (hn : p.n = q.n) : locf f p = locf f q := by
  funext x
  unfold locf
  rw [Kafel.K_congr hj hz, Kafel.om_congr hj hn]

end CompactVariation

#print axioms CompactVariation.sub_mem_arcStar
#print axioms CompactVariation.card_arc_le_three_mul_child
#print axioms CompactVariation.arcStar_subset_arcBig
#print axioms CompactVariation.card_arcBig_le
#print axioms CompactVariation.minimal_iff_le_lisc
#print axioms CompactVariation.exists_kafel_of_arc
