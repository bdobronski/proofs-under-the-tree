import VariationCompactGroups.CompactVariation.Interface

/-!
# Positive part: tiles and the linearised form (definitions)

Paper: `variation-compact-groups.tex`, Part I, §1 ("Arcs"), §2 "Pairs on the group",
§3 "The linearized form, density, trees, size".

Model: `Γ = G = (ℤ/m)^d` with the characters `chF d m`. The most significant digit is the LAST one,
so `A_j` consists of the elements with zero digits at the positions `> j`, and a coset `K` of
`G_{j-1}` is given by fixing `x_k`, `k < j`; the coordinate on the coset is `u_K(x) = x_j`.
Positions are numbered from `0`.

Differences from the paper:
* the arcs of level `h` are given by the formula `⌊u 2^h / m⌋ = i`, not by a recursion;
* the cutoff `χ_b` is sharp (`CompactVariation.opE`);
* counting measure instead of the normalised one (all inequalities are homogeneous);
* `DensLE`, `SizeLE` are inequalities, without suprema; `gest` is `w_p(x)^{r'}`, without the root.

Proved: `S, om` determine the tile (antisymmetry of `≤`), `comparable` (Lemma 2.1(1)),
`Sst_mono` (Lemma 2.1(2)), `locf_eq` (`Π_ω f = γ_ω · a_{K,ω}(u_K)` on `K`).
-/

open scoped ENNReal ComplexConjugate

noncomputable section

namespace CompactVariation

variable {d m : ℕ} [NeZero m]

/-! ## Arcs in `ℤ/m` -/

/-- The number of the arc of level `h` containing `u`. -/
def idx (h : ℕ) (u : ZMod m) : ℕ := u.val * 2 ^ h / m

variable (m) in
/-- The arc of level `h` with number `i`: `{u : ⌊u 2^h / m⌋ = i}`. It may be empty. -/
def arc (h i : ℕ) : Finset (ZMod m) := Finset.univ.filter fun u => idx h u = i

variable (m) in
/-- `S*`: the union of the arcs of level `h` with numbers `i`, `i + 1`, `i - 1` modulo `2^h`. -/
def arcStar (h i : ℕ) : Finset (ZMod m) := Finset.univ.filter fun u =>
  idx h u = i ∨ idx h u = (i + 1) % 2 ^ h ∨ idx h u = (i + 2 ^ h - 1) % 2 ^ h

theorem mem_arc {h i : ℕ} {u : ZMod m} : u ∈ arc m h i ↔ idx h u = i := by simp [arc]

theorem mem_arcStar {h i : ℕ} {u : ZMod m} : u ∈ arcStar m h i ↔
    idx h u = i ∨ idx h u = (i + 1) % 2 ^ h ∨ idx h u = (i + 2 ^ h - 1) % 2 ^ h := by
  simp [arcStar]

theorem idx_lt (h : ℕ) (u : ZMod m) : idx h u < 2 ^ h :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right u.val_lt (by positivity))

theorem idx_zero (u : ZMod m) : idx 0 u = 0 := by
  have h := idx_lt 0 u
  rw [pow_zero] at h
  omega

omit [NeZero m] in
theorem idx_add_div (h k : ℕ) (u : ZMod m) : idx (h + k) u / 2 ^ k = idx h u := by
  unfold idx
  rw [Nat.div_div_eq_div_mul, pow_add, ← mul_assoc, Nat.mul_div_mul_right _ _ (by positivity)]

theorem arc_subset_arcStar (h i : ℕ) : arc m h i ⊆ arcStar m h i := fun _ hu =>
  mem_arcStar.2 (Or.inl (mem_arc.1 hu))

/-- When `2^h ≤ m`, no arc of level `h` is empty. -/
theorem arc_nonempty {h i : ℕ} (hi : i < 2 ^ h) (hm : 2 ^ h ≤ m) : (arc m h i).Nonempty := by
  have hm0 : 0 < m := NeZero.pos m
  generalize hq : 2 ^ h = q at hi hm
  have hq0 : 0 < q := by omega
  obtain ⟨x, hx⟩ : ∃ x, x = (i * m + (q - 1)) / q := ⟨_, rfl⟩
  have h1 := Nat.div_add_mod (i * m + (q - 1)) q
  have h2 := Nat.mod_lt (i * m + (q - 1)) hq0
  rw [← hx] at h1
  have h3 : (i + 1) * m ≤ q * m := Nat.mul_le_mul_right m hi
  rw [Nat.add_mul, Nat.one_mul] at h3
  have hxm : x < m := by
    refine Nat.lt_of_mul_lt_mul_left (a := q) ?_
    omega
  refine ⟨(x : ZMod m), mem_arc.2 ?_⟩
  unfold idx
  rw [ZMod.val_cast_of_lt hxm, hq, mul_comm x q]
  refine Nat.div_eq_of_lt_le ?_ ?_
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

/-- An arc with at least two elements has real length `m / 2^h > 1`. -/
theorem lt_of_two_le_card {h i : ℕ} (hc : 2 ≤ (arc m h i).card) : 2 ^ h < m := by
  have hm0 : 0 < m := NeZero.pos m
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (arc m h i).card by omega)
  wlog hlt : a.val < b.val generalizing a b
  · refine this b hb a ha hab.symm ?_
    have hne : a.val ≠ b.val := fun h => hab (ZMod.val_injective m h)
    omega
  rw [mem_arc] at ha hb
  unfold idx at ha hb
  have h1 := Nat.div_add_mod (a.val * 2 ^ h) m
  have h2 := Nat.div_add_mod (b.val * 2 ^ h) m
  have h3 := Nat.mod_lt (b.val * 2 ^ h) hm0
  rw [ha] at h1
  rw [hb] at h2
  have h4 : (a.val + 1) * 2 ^ h ≤ b.val * 2 ^ h := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at h4
  omega

/-- Arcs with a common point are nested. -/
theorem arc_nested {h i h' i' : ℕ} (hle : h' ≤ h) {u : ZMod m} (hu : u ∈ arc m h i)
    (hu' : u ∈ arc m h' i') : arc m h i ⊆ arc m h' i' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  intro v hv
  rw [mem_arc] at *
  rw [← idx_add_div h' k, hv, ← hu, idx_add_div, hu']

/-- Minimality of the level: an arc whose parent has at least two elements contains no nonempty
arc of smaller level. -/
theorem not_arc_subset {h i h' i' : ℕ} (hlt : h < h')
    (hmin : h' = 0 ∨ 2 ≤ (arc m (h' - 1) (i' / 2)).card) (hne : (arc m h i).Nonempty) :
    ¬ arc m h i ⊆ arc m h' i' := by
  intro hs
  obtain ⟨u, hu⟩ := hne
  have hu' := hs hu
  obtain ⟨t, rfl⟩ : ∃ t, h' = t + 1 := ⟨h' - 1, by omega⟩
  have hc : 2 ≤ (arc m t (i' / 2)).card := by
    have h1 := hmin.resolve_left (Nat.succ_ne_zero t)
    rwa [Nat.add_sub_cancel] at h1
  have hpar : ∀ v : ZMod m, idx t v = idx (t + 1) v / 2 := fun v => by
    rw [← idx_add_div t 1 v, pow_one]
  have hut : u ∈ arc m t (i' / 2) := by
    rw [mem_arc, hpar, mem_arc.1 hu']
  have hP : arc m t (i' / 2) ⊆ arc m (t + 1) i' :=
    (arc_nested (by omega) hut hu).trans hs
  have hq : 2 ^ (t + 1) < m := lt_of_two_le_card (hc.trans (Finset.card_le_card hP))
  have hi' : i' < 2 ^ (t + 1) := by
    rw [← mem_arc.1 hu']
    exact idx_lt _ _
  obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s, s < 2 ^ (t + 1) ∧ s / 2 = i' / 2 ∧ s ≠ i' := by
    rw [pow_succ] at hi' ⊢
    rcases Nat.mod_two_eq_zero_or_one i' with h0 | h0
    · exact ⟨i' + 1, by omega, by omega, by omega⟩
    · exact ⟨i' - 1, by omega, by omega, by omega⟩
  obtain ⟨v, hv⟩ := arc_nonempty (m := m) hs1 hq.le
  have hvP : v ∈ arc m t (i' / 2) := by
    rw [mem_arc, hpar, mem_arc.1 hv, hs2]
  exact hs3 ((mem_arc.1 hv).symm.trans (mem_arc.1 (hP hvP)))

/-- The computation for the right neighbour when passing to a lower level. -/
theorem succ_mod_div {A B i : ℕ} (hA : 0 < A) (hi : i < B * A) :
    (i + 1) % (B * A) / A = i / A ∨ (i + 1) % (B * A) / A = (i / A + 1) % B := by
  have h1 := Nat.div_add_mod i A
  have h2 := Nat.mod_lt i hA
  have hq : i / A < B := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  generalize i / A = q at *
  generalize i % A = r at *
  have h3 : A * (q + 1) = A * q + A := Nat.mul_succ A q
  rcases Nat.lt_or_ge (i + 1) (B * A) with h | h
  · rw [Nat.mod_eq_of_lt h]
    rcases Nat.lt_or_ge (r + 1) A with hr | hr
    · left
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [mul_comm]; omega
      · rw [mul_comm]; omega
    · right
      have h4 : i + 1 = A * (q + 1) := by omega
      have h5 : q + 1 < B := by
        rw [h4, mul_comm B A] at h
        exact Nat.lt_of_mul_lt_mul_left h
      rw [h4, Nat.mul_div_cancel_left _ hA, Nat.mod_eq_of_lt h5]
  · right
    have h4 : i + 1 = B * A := by omega
    have h5 : B ≤ q + 1 := by
      by_contra h7
      have h8 : A * (q + 1 + 1) ≤ A * B := Nat.mul_le_mul_left A (by omega)
      have h9 : A * (q + 1 + 1) = A * (q + 1) + A := Nat.mul_succ A (q + 1)
      rw [mul_comm A B] at h8
      omega
    have h6 : q + 1 = B := by omega
    rw [h4, h6, Nat.mod_self, Nat.mod_self, Nat.zero_div]

/-- The computation for the left neighbour when passing to a lower level. -/
theorem pred_mod_div {A B i : ℕ} (hA : 0 < A) (hi : i < B * A) :
    (i + B * A - 1) % (B * A) / A = i / A ∨
      (i + B * A - 1) % (B * A) / A = (i / A + B - 1) % B := by
  have h1 := Nat.div_add_mod i A
  have h2 := Nat.mod_lt i hA
  have hq : i / A < B := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  generalize i / A = q at *
  generalize i % A = r at *
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · right
    have hq0 : q = 0 := by
      have h4 : A * q = 0 := by omega
      exact (Nat.mul_eq_zero.1 h4).resolve_left hA.ne'
    subst hq0
    have h5 : (B - 1) * A + A = B * A := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [h0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · omega
    · rw [Nat.sub_add_cancel (by omega)]
      omega
  · have h4 : i + B * A - 1 = (i - 1) + B * A := by omega
    rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rcases Nat.eq_zero_or_pos r with hr | hr
    · right
      obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := by
        refine ⟨q - 1, ?_⟩
        rcases Nat.eq_zero_or_pos q with hq0 | hq0
        · subst hq0
          omega
        · omega
      have h3 : A * (t + 1) = A * t + A := Nat.mul_succ A t
      have h5 : t + 1 + B - 1 = t + B := by omega
      rw [h5, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [mul_comm]; omega
      · rw [mul_comm]; omega
    · left
      have h3 : A * (q + 1) = A * q + A := Nat.mul_succ A q
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [mul_comm]; omega
      · rw [mul_comm]; omega

/-- Lemma 1.3(4): `S ⊆ S'` implies `S* ⊆ S'*` (here: a common point and `h' ≤ h`). -/
theorem arcStar_mono {h i h' i' : ℕ} (hle : h' ≤ h) {u : ZMod m} (hu : u ∈ arc m h i)
    (hu' : u ∈ arc m h' i') : arcStar m h i ⊆ arcStar m h' i' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hA : 0 < 2 ^ k := by positivity
  have hi : i < 2 ^ h' * 2 ^ k := by
    rw [← pow_add, ← mem_arc.1 hu]
    exact idx_lt _ _
  have hi' : i' = i / 2 ^ k := by
    rw [← mem_arc.1 hu, idx_add_div, mem_arc.1 hu']
  subst hi'
  intro v hv
  rw [mem_arcStar] at hv ⊢
  rw [← idx_add_div h' k v]
  rw [pow_add] at hv
  rcases hv with hv | hv | hv
  · exact Or.inl (by rw [hv])
  · rw [hv]
    rcases succ_mod_div hA hi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rw [hv]
    rcases pred_mod_div hA hi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-! ## Tiles (pairs `p = (S, ω)`) -/

/-- A pair `p = (S, ω)` of level `j`. `S` lies in the coset `x_k = z_k` (`k < j`) and is there the
arc of level `h` with number `i`; `ω` is `γ_k = n_k` for `k > j`. The fields `hz`, `hn` normalise
the unused coordinates, `hmin` says that `h` is the smallest level at which this arc occurs
(`h(S)` in the paper). The field `two_le` is there so that `≤` is a partial order without extra
assumptions: for `m = 1` the sets `S, ω` do not determine the level. -/
@[ext]
structure Kafel (d m : ℕ) [NeZero m] where
  two_le : 2 ≤ m
  j : Fin d
  h : ℕ
  i : ℕ
  z : Fin d → ZMod m
  n : Fin d → ZMod m
  hz : ∀ k, j ≤ k → z k = 0
  hn : ∀ k, k ≤ j → n k = 0
  hne : (arc m h i).Nonempty
  hmin : h = 0 ∨ 2 ≤ (arc m (h - 1) (i / 2)).card

namespace Kafel

/-- The coset `K ∈ G/G_{j-1}` containing `S`. -/
def K (p : Kafel d m) : Finset (Fin d → ZMod m) :=
  Finset.univ.filter fun x => ∀ k, k < p.j → x k = p.z k

/-- The set `S_p`. -/
def S (p : Kafel d m) : Finset (Fin d → ZMod m) :=
  Finset.univ.filter fun x => (∀ k, k < p.j → x k = p.z k) ∧ x p.j ∈ arc m p.h p.i

/-- The set `S_p^*`. -/
def Sst (p : Kafel d m) : Finset (Fin d → ZMod m) :=
  Finset.univ.filter fun x => (∀ k, k < p.j → x k = p.z k) ∧ x p.j ∈ arcStar m p.h p.i

/-- The set `ω_p`. -/
def om (p : Kafel d m) : Finset (Fin d → ZMod m) :=
  Finset.univ.filter fun γ => ∀ k, p.j < k → γ k = p.n k

variable {p p' : Kafel d m} {x γ : Fin d → ZMod m}

theorem mem_K : x ∈ p.K ↔ ∀ k, k < p.j → x k = p.z k := by simp [K]

theorem mem_S : x ∈ p.S ↔ (∀ k, k < p.j → x k = p.z k) ∧ x p.j ∈ arc m p.h p.i := by simp [S]

theorem mem_Sst : x ∈ p.Sst ↔ (∀ k, k < p.j → x k = p.z k) ∧ x p.j ∈ arcStar m p.h p.i := by
  simp [Sst]

theorem mem_om : γ ∈ p.om ↔ ∀ k, p.j < k → γ k = p.n k := by simp [om]

theorem S_subset_Sst (p : Kafel d m) : p.S ⊆ p.Sst := fun _ hx =>
  mem_Sst.2 ⟨(mem_S.1 hx).1, arc_subset_arcStar _ _ (mem_S.1 hx).2⟩

theorem Sst_subset_K (p : Kafel d m) : p.Sst ⊆ p.K := fun _ hx => mem_K.2 (mem_Sst.1 hx).1

theorem S_subset_K (p : Kafel d m) : p.S ⊆ p.K := p.S_subset_Sst.trans p.Sst_subset_K

theorem n_mem_om (p : Kafel d m) : p.n ∈ p.om := mem_om.2 fun _ _ => rfl

theorem om_nonempty (p : Kafel d m) : p.om.Nonempty := ⟨_, p.n_mem_om⟩

theorem update_mem_K (p : Kafel d m) (u : ZMod m) : Function.update p.z p.j u ∈ p.K :=
  mem_K.2 fun _ hk => Function.update_of_ne hk.ne _ _

theorem S_nonempty (p : Kafel d m) : p.S.Nonempty := by
  obtain ⟨u, hu⟩ := p.hne
  refine ⟨Function.update p.z p.j u, mem_S.2 ⟨mem_K.1 (p.update_mem_K u), ?_⟩⟩
  rwa [Function.update_self]

/-- The set `ω` determines the level: `ω_{p'} ⊆ ω_p` implies `j' ≤ j`. Here `m ≥ 2` is needed. -/
theorem j_le_of_om (h : p'.om ⊆ p.om) : p'.j ≤ p.j := by
  by_contra hlt
  rw [not_le] at hlt
  have : Fact (1 < m) := ⟨p.two_le⟩
  have h1 := mem_om.1 (h p'.n_mem_om) _ hlt
  have h2 : Function.update p'.n p'.j 1 ∈ p'.om :=
    mem_om.2 fun k hk => Function.update_of_ne hk.ne' _ _
  have h3 := mem_om.1 (h h2) _ hlt
  rw [Function.update_self, ← h1, p'.hn _ le_rfl] at h3
  exact one_ne_zero h3

/-- A coset is determined by any of its points. -/
theorem z_eq (hj : p.j = p'.j) (hx : x ∈ p.K) (hx' : x ∈ p'.K) : p.z = p'.z := by
  funext k
  rcases lt_or_ge k p.j with hk | hk
  · rw [← mem_K.1 hx k hk, ← mem_K.1 hx' k (hj ▸ hk)]
  · rw [p.hz k hk, p'.hz k (hj ▸ hk)]

theorem n_eq (hj : p.j = p'.j) (hγ : γ ∈ p.om) (hγ' : γ ∈ p'.om) : p.n = p'.n := by
  funext k
  rcases lt_or_ge p.j k with hk | hk
  · rw [← mem_om.1 hγ k hk, ← mem_om.1 hγ' k (hj ▸ hk)]
  · rw [p.hn k hk, p'.hn k (hj ▸ hk)]

/-- At one level `S ⊆ S'` gives an inclusion of arcs. -/
theorem arc_subset_of (hj : p.j = p'.j) (h : p.S ⊆ p'.S) :
    arc m p.h p.i ⊆ arc m p'.h p'.i := by
  intro u hu
  have h1 : Function.update p.z p.j u ∈ p.S :=
    mem_S.2 ⟨mem_K.1 (p.update_mem_K u), by rwa [Function.update_self]⟩
  have h2 := (mem_S.1 (h h1)).2
  rwa [← hj, Function.update_self] at h2

/-- Lemma 1.3(4), first part: `S ⊆ S'` at one level gives `h(S') ≤ h(S)`. -/
theorem h_le_of (hj : p.j = p'.j) (h : p.S ⊆ p'.S) : p'.h ≤ p.h := by
  by_contra hlt
  exact not_arc_subset (not_le.1 hlt) p'.hmin p.hne (arc_subset_of hj h)

/-- `S` and `ω` determine the tile. -/
theorem ext_sets (hS : p.S = p'.S) (hom : p.om = p'.om) : p = p' := by
  have hj : p.j = p'.j := le_antisymm (j_le_of_om hom.le) (j_le_of_om hom.ge)
  obtain ⟨x, hx⟩ := p.S_nonempty
  have hx' : x ∈ p'.S := hS ▸ hx
  have hh : p.h = p'.h := le_antisymm (h_le_of hj.symm hS.ge) (h_le_of hj hS.le)
  have h1 := mem_arc.1 (mem_S.1 hx).2
  have h2 := mem_arc.1 (mem_S.1 hx').2
  rw [← hj, ← hh, h1] at h2
  exact Kafel.ext hj hh h2 (z_eq hj (p.S_subset_K hx) (p'.S_subset_K hx'))
    (n_eq hj p.n_mem_om (hom ▸ p.n_mem_om))

/-- `p ≤ p' ⟺ S_p ⊆ S_{p'}` and `ω_p ⊇ ω_{p'}`. -/
instance : PartialOrder (Kafel d m) where
  le p p' := p.S ⊆ p'.S ∧ p'.om ⊆ p.om
  le_refl _ := ⟨subset_rfl, subset_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩
  le_antisymm _ _ h h' := ext_sets (h.1.antisymm h'.1) (h'.2.antisymm h.2)

theorem le_def : p ≤ p' ↔ p.S ⊆ p'.S ∧ p'.om ⊆ p.om := Iff.rfl

theorem j_le (h : p ≤ p') : p'.j ≤ p.j := j_le_of_om h.2

instance : DecidableEq (Kafel d m) := Classical.decEq _

instance : DecidableLE (Kafel d m) := fun _ _ => Classical.propDecidable _

instance : Finite (Kafel d m) :=
  Finite.of_injective (fun p : Kafel d m => (p.S, p.om)) fun _ _ h =>
    ext_sets (congrArg Prod.fst h) (congrArg Prod.snd h)

instance : Fintype (Kafel d m) := Fintype.ofFinite _

/-- When `S`, `S'` have a common point and the level of `p'` is strictly smaller, then
`S_p^* ⊆ S_{p'}`. -/
theorem Sst_subset_S (hj : p'.j < p.j) (hx : x ∈ p.S) (hx' : x ∈ p'.S) : p.Sst ⊆ p'.S := by
  intro y hy
  have h1 : ∀ k, k ≤ p'.j → y k = x k := fun k hk => by
    rw [(mem_Sst.1 hy).1 k (hk.trans_lt hj), (mem_S.1 hx).1 k (hk.trans_lt hj)]
  refine mem_S.2 ⟨fun k hk => ?_, ?_⟩
  · rw [h1 k hk.le, (mem_S.1 hx').1 k hk]
  · rw [h1 _ le_rfl]
    exact (mem_S.1 hx').2

/-- **Lemma 2.1(1).** -/
theorem comparable (p p' : Kafel d m) (h : (p.S ∩ p'.S).Nonempty) (h' : (p.om ∩ p'.om).Nonempty) :
    p ≤ p' ∨ p' ≤ p := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨γ, hγ⟩ := h'
  rw [Finset.mem_inter] at hx hγ
  wlog hj : p'.j ≤ p.j generalizing p p'
  · exact (this p' p hx.symm hγ.symm (le_of_not_ge hj)).symm
  rcases hj.lt_or_eq with hj | hj
  · refine Or.inl ⟨p.S_subset_Sst.trans (Sst_subset_S hj hx.1 hx.2), fun y hy => mem_om.2 ?_⟩
    intro k hk
    rw [mem_om.1 hy k (hj.trans hk), ← mem_om.1 hγ.2 k (hj.trans hk), mem_om.1 hγ.1 k hk]
  · have hz := z_eq hj.symm (p.S_subset_K hx.1) (p'.S_subset_K hx.2)
    have hn := n_eq hj.symm hγ.1 hγ.2
    have hom : p.om = p'.om := by
      unfold om
      rw [hj, hn]
    have key : ∀ q q' : Kafel d m, q.j = q'.j → q.z = q'.z → x ∈ q.S → x ∈ q'.S → q'.h ≤ q.h →
        q.S ⊆ q'.S := by
      intro q q' e1 e2 hq hq' hle y hy
      rw [mem_S] at hq hq' hy ⊢
      rw [← e1] at hq' ⊢
      rw [← e2]
      exact ⟨hy.1, arc_nested hle hq.2 hq'.2 hy.2⟩
    rcases le_total p'.h p.h with hh | hh
    · exact Or.inl ⟨key p p' hj.symm hz hx.1 hx.2 hh, hom.ge⟩
    · exact Or.inr ⟨key p' p hj hz.symm hx.2 hx.1 hh, hom.le⟩

/-- **Lemma 2.1(2).** -/
theorem Sst_mono (h : p ≤ p') : p.Sst ⊆ p'.Sst := by
  obtain ⟨x, hx⟩ := p.S_nonempty
  have hx' := h.1 hx
  rcases (j_le h).lt_or_eq with hj | hj
  · exact (Sst_subset_S hj hx hx').trans p'.S_subset_Sst
  · have hz := z_eq hj.symm (p.S_subset_K hx) (p'.S_subset_K hx')
    have hh := h_le_of hj.symm h.1
    intro y hy
    rw [mem_Sst] at hy ⊢
    have h1 := (mem_S.1 hx).2
    have h2 := (mem_S.1 hx').2
    rw [hj] at h2 ⊢
    rw [← hz]
    exact ⟨hy.1, arcStar_mono hh h1 h2 hy.2⟩

end Kafel

/-! ## Full tiles -/

/-- The full pair `P_j^ξ(x) = (x + G_{j-1}, ω_j(ξ))` of level `j`. -/
def pelny (hm : 2 ≤ m) (j : Fin d) (x ξ : Fin d → ZMod m) : Kafel d m where
  two_le := hm
  j := j
  h := 0
  i := 0
  z := fun k => if k < j then x k else 0
  n := fun k => if j < k then ξ k else 0
  hz _ hk := ite_eq_right (not_lt.2 hk)
  hn _ hk := ite_eq_right (not_lt.2 hk)
  hne := ⟨0, mem_arc.2 (idx_zero _)⟩
  hmin := Or.inl rfl

theorem mem_pelny_S {hm : 2 ≤ m} {j : Fin d} {x ξ y : Fin d → ZMod m} :
    y ∈ (pelny hm j x ξ).S ↔ ∀ k, k < j → y k = x k := by
  rw [Kafel.mem_S]
  constructor
  · intro h k hk
    exact (h.1 k hk).trans (ite_eq_left hk)
  · intro h
    exact ⟨fun k hk => (h k hk).trans (ite_eq_left hk).symm, mem_arc.2 (idx_zero _)⟩

theorem mem_pelny_om {hm : 2 ≤ m} {j : Fin d} {x ξ γ : Fin d → ZMod m} :
    γ ∈ (pelny hm j x ξ).om ↔ ∀ k, j < k → γ k = ξ k := by
  rw [Kafel.mem_om]
  constructor
  · intro h k hk
    exact (h k hk).trans (ite_eq_left hk)
  · intro h k hk
    exact (h k hk).trans (ite_eq_left hk).symm

/-- The tile of level `j` with `h = 0` for which `x ∈ S` and `ξ ∈ ω` is `P_j^ξ(x)`. -/
theorem eq_pelny (p : Kafel d m) (hh : p.h = 0) {x ξ : Fin d → ZMod m} (hx : x ∈ p.S)
    (hξ : ξ ∈ p.om) : p = pelny p.two_le p.j x ξ := by
  have hx' : x ∈ (pelny p.two_le p.j x ξ).S := mem_pelny_S.2 fun _ _ => rfl
  have hξ' : ξ ∈ (pelny p.two_le p.j x ξ).om := mem_pelny_om.2 fun _ _ => rfl
  have hi : p.i = 0 := by
    rw [← mem_arc.1 (Kafel.mem_S.1 hx).2, hh]
    exact idx_zero _
  exact Kafel.ext rfl hh hi
    (Kafel.z_eq rfl (p.S_subset_K hx) (Kafel.S_subset_K _ hx')) (Kafel.n_eq rfl hξ hξ')

/-! ## Coefficients, partial sums, local functions -/

/-- The position of `γ` in the order of `Γ`: the last digit is the most significant. -/
def nu (γ : Fin d → ZMod m) : ℕ := ∑ i, (γ i).val * m ^ (i : ℕ)

/-- The Fourier coefficient `f̂(γ)` with respect to the normalised measure. -/
def hatF (f : (Fin d → ZMod m) → ℂ) (γ : Fin d → ZMod m) : ℂ :=
  ((m : ℂ) ^ d)⁻¹ * ∑ x, f x * conj (chF d m γ x)

/-- `S_N f`, the sum over the first `N` elements of `Γ`. -/
def SumN (f : (Fin d → ZMod m) → ℂ) (N : ℕ) (x : Fin d → ZMod m) : ℂ :=
  ∑ γ with nu γ < N, hatF f γ * chF d m γ x

/-- `f_p = 1_K Π_ω f`. -/
def locf (f : (Fin d → ZMod m) → ℂ) (p : Kafel d m) (x : Fin d → ZMod m) : ℂ :=
  if x ∈ p.K then ∑ γ ∈ p.om, hatF f γ * chF d m γ x else 0

/-- `a_{K,ω} : ℤ/m → ℂ` of the paper, that is, `f_p` at the points `z + u e_j` of the coset. -/
def af (f : (Fin d → ZMod m) → ℂ) (p : Kafel d m) (u : ZMod m) : ℂ :=
  locf f p (Function.update p.z p.j u)

/-- `Π_ω f(x) = γ_ω(x) a_{K,ω}(u_K(x))` on `K`; here `γ_ω = n` and `u_K(x) = x_j`. -/
theorem locf_eq (f : (Fin d → ZMod m) → ℂ) (p : Kafel d m) {x : Fin d → ZMod m} (hx : x ∈ p.K) :
    locf f p x = chF d m p.n x * af f p (x p.j) := by
  unfold af locf
  rw [ite_eq_left hx, ite_eq_left (p.update_mem_K _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have h : chF d m γ x = chF d m p.n x * chF d m γ (Function.update p.z p.j (x p.j)) := by
    unfold chF GroupBasis.charF
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rcases lt_trichotomy k p.j with hk | hk | hk
    · rw [Function.update_of_ne hk.ne, p.hn k hk.le, Kafel.mem_K.1 hx k hk]
      simp [GroupBasis.charZ]
    · subst hk
      rw [Function.update_self, p.hn _ le_rfl]
      simp [GroupBasis.charZ]
    · rw [Function.update_of_ne hk.ne', p.hz k hk.le, Kafel.mem_om.1 hγ k hk]
      simp [GroupBasis.charZ]
  rw [h]
  ring

/-- `T_p^M f`. An arc with at least two elements: `(E^{h+1}_M - E^h_M) a_{K,ω}`; a leaf:
`(D_M - E^h_M) a_{K,ω}`. -/
def Tp (f : (Fin d → ZMod m) → ℂ) (p : Kafel d m) (M : ℕ) (x : Fin d → ZMod m) : ℂ :=
  if x ∈ p.S then
    chF d m p.n x * ((if 2 ≤ (arc m p.h p.i).card then opE (p.h + 1) M (af f p) (x p.j)
      else opD M (af f p) (x p.j)) - opE p.h M (af f p) (x p.j))
  else 0

/-! ## The linearised form -/

/-- Linearisation data: `E`, `N_0(x) ≤ … ≤ N_J(x)` in `Γ` and weights `w_1(x), …, w_J(x)` with
`∑_l |w_l(x)|^s ≤ 1`; in applications `s = r'`. -/
structure Lin (d m J : ℕ) [NeZero m] (s : ℝ) where
  E : Finset (Fin d → ZMod m)
  N : (Fin d → ZMod m) → Fin (J + 1) → (Fin d → ZMod m)
  w : (Fin d → ZMod m) → Fin J → ℂ
  mono : ∀ x, Monotone fun l => nu (N x l)
  wle : ∀ x, ∑ l, ‖w x l‖ ^ s ≤ 1

/-- `C^P_N f(x) = ∑_{p ∈ P, x ∈ S_p, N ∈ ω_p} T_p^{N_{j(p)}} f(x)`. -/
def CP (P : Finset (Kafel d m)) (f : (Fin d → ZMod m) → ℂ) (N x : Fin d → ZMod m) : ℂ :=
  ∑ p ∈ P with x ∈ p.S ∧ N ∈ p.om, Tp f p (N p.j).val x

variable {J : ℕ} {s : ℝ}

/-- `Λ_P(f) = ∑_{x ∈ E} ∑_l w_l (C^P_{N_l} f - C^P_{N_{l-1}} f)`, counting measure. -/
def form (L : Lin d m J s) (P : Finset (Kafel d m)) (f : (Fin d → ZMod m) → ℂ) : ℂ :=
  ∑ x ∈ L.E, ∑ l : Fin J, L.w x l * (CP P f (L.N x l.succ) x - CP P f (L.N x l.castSucc) x)

/-- `w_p(x)^s = ∑_{l : N_l(x) ∈ ω_p or N_{l-1}(x) ∈ ω_p} |w_l(x)|^s`. -/
def gest (L : Lin d m J s) (p : Kafel d m) (x : Fin d → ZMod m) : ℝ :=
  ∑ l : Fin J with L.N x l.succ ∈ p.om ∨ L.N x l.castSucc ∈ p.om, ‖L.w x l‖ ^ s

/-- `d(p) ≤ δ`. -/
def DensLE (L : Lin d m J s) (p : Kafel d m) (δ : ℝ) : Prop :=
  ∀ p', p ≤ p' → ∑ x ∈ p'.S ∩ L.E, gest L p' x ≤ δ ^ s * p'.S.card

theorem DensLE.mono {L : Lin d m J s} {p p' : Kafel d m} {δ : ℝ} (h : DensLE L p δ)
    (hp : p ≤ p') : DensLE L p' δ := fun q hq => h q (hp.trans hq)

/-! ## Convexity, trees, size -/

/-- `p ≤ q ≤ p'`, `p, p' ∈ P` implies `q ∈ P`. -/
def Wypukly (P : Finset (Kafel d m)) : Prop := ∀ p ∈ P, ∀ p' ∈ P, ∀ q, p ≤ q → q ≤ p' → q ∈ P

/-- A tree `(Tr, pT, ξ)`; `pT ∈ Tr` is not required. -/
def Drzewo (Tr : Finset (Kafel d m)) (pT : Kafel d m) (ξ : Fin d → ZMod m) : Prop :=
  Wypukly Tr ∧ (∀ p ∈ Tr, p ≤ pT) ∧ ξ ∈ pT.om

theorem Drzewo.mem_om {Tr : Finset (Kafel d m)} {pT : Kafel d m} {ξ : Fin d → ZMod m}
    (h : Drzewo Tr pT ξ) {p : Kafel d m} (hp : p ∈ Tr) : ξ ∈ p.om := (h.2.1 p hp).2 h.2.2

/-- `Δ_j^{ξ,-} f`: the sum over `γ` agreeing with `ξ` at the positions `> j`, with `γ_j < ξ_j`. -/
def Dminus (f : (Fin d → ZMod m) → ℂ) (ξ : Fin d → ZMod m) (j : Fin d) (x : Fin d → ZMod m) : ℂ :=
  ∑ γ with (∀ k, j < k → γ k = ξ k) ∧ (γ j).val < (ξ j).val, hatF f γ * chF d m γ x

/-- `Δ_j^{ξ,+} f`: the sum over `γ` agreeing with `ξ` at the positions `> j`, with `γ_j > ξ_j`. -/
def Dplus (f : (Fin d → ZMod m) → ℂ) (ξ : Fin d → ZMod m) (j : Fin d) (x : Fin d → ZMod m) : ℂ :=
  ∑ γ with (∀ k, j < k → γ k = ξ k) ∧ (ξ j).val < (γ j).val, hatF f γ * chF d m γ x

open Classical in
/-- The levels `j` for which the full pair `P_j^ξ(x)` lies in `P` and is `≤ p₀`; the formulation
does not require `2 ≤ m`, see `mem_poziomy`. -/
def poziomy (P : Finset (Kafel d m)) (p₀ : Kafel d m) (ξ x : Fin d → ZMod m) : Finset (Fin d) :=
  Finset.univ.filter fun j => ∃ p ∈ P, p ≤ p₀ ∧ p.j = j ∧ p.h = 0 ∧ x ∈ p.S ∧ ξ ∈ p.om

theorem mem_poziomy (hm : 2 ≤ m) {P : Finset (Kafel d m)} {p₀ : Kafel d m}
    {ξ x : Fin d → ZMod m} {j : Fin d} :
    j ∈ poziomy P p₀ ξ x ↔ pelny hm j x ξ ∈ P ∧ pelny hm j x ξ ≤ p₀ := by
  simp only [poziomy, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, hle, rfl, hh, hx, hξ⟩
    have e := eq_pelny p hh hx hξ
    rw [← e]
    exact ⟨hp, hle⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, h2, rfl, rfl, mem_pelny_S.2 fun _ _ => rfl, mem_pelny_om.2 fun _ _ => rfl⟩

/-- `s_1(P) ≤ σ`, `s_2^-(P) ≤ σ` and `s_2^+(P) ≤ σ`. -/
def SizeLE (q : ℝ) (P : Finset (Kafel d m)) (f : (Fin d → ZMod m) → ℂ) (σ : ℝ) : Prop :=
  (∀ p ∈ P, ∑ x ∈ p.Sst, ‖locf f p x‖ ^ q ≤ σ ^ q * p.Sst.card) ∧
  (∀ (p₀ : Kafel d m) (ξ : Fin d → ZMod m), ξ ∈ p₀.om →
    ∑ x ∈ p₀.S, (∑ j ∈ poziomy P p₀ ξ x, ‖Dminus f ξ j x‖ ^ 2) ^ (q / 2) ≤ σ ^ q * p₀.S.card) ∧
  (∀ (p₀ : Kafel d m) (ξ : Fin d → ZMod m), ξ ∈ p₀.om →
    ∑ x ∈ p₀.S, (∑ j ∈ poziomy P p₀ ξ x, ‖Dplus f ξ j x‖ ^ 2) ^ (q / 2) ≤ σ ^ q * p₀.S.card)

end CompactVariation

#print axioms CompactVariation.Kafel.ext_sets
#print axioms CompactVariation.Kafel.comparable
#print axioms CompactVariation.Kafel.Sst_mono
#print axioms CompactVariation.locf_eq
#print axioms CompactVariation.mem_poziomy
