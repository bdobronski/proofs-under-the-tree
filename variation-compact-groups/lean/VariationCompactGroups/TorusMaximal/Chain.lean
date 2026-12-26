import Batteries.Tactic.OpenPrivate
import VariationCompactGroups.TorusMaximal.Definitions

/-!
# One sequence of scales through all dimensions (Section 5 of `maximal-inequality`)

Also used by `variation-bounds`. The tree construction from `TorusBasis` is run successively in
dimensions `1, 2, 3, …`, and the nodes are numbered consecutively from `1`. The tree number `k`
(`k = 0, 1, …`) has dimension `k + 1` here, so `F_{k+1}` of the paper is the set `(D k).A`. The
scales are exactly as in the paper: `r_1 = 1`, `R_m = 2^{m+4} n_m r_m (2 r_m + 1)^{n_m}`,
`r_{m+1} = R_m`, also when the dimension changes (`RR_eq`, `rr_succ`, `rr_one`).

* `off k`: the number of nodes in the trees with numbers `< k`; in the paper
  `I_{k+1} = [off k + 1, off (k+1)]`.
* `tr m`, `loc m`: the tree number and the local number of the node with global number `m ≥ 1`.
* `nn m = tr m + 1`: the dimension (`n_m` in the paper); `rr m`, `RR m`: `r_m`, `R_m`.
-/

open scoped BigOperators

noncomputable section

namespace TorusMaximal

open TorusBasis

open private exists_subtree Agrees isNode_iff_sub
  Precedes.irrefl exists_index N_le_and_lt_R
  from VariationCompactGroups.TorusBasis.CharacterBasis

/-! ## A tree with shifted numbering of scales -/

/-- The right-hand side of the formula for `R_m`: `2^m · 16 n r (2r+1)^n = 2^{m+4} n r (2r+1)^n`. -/
def nextR (n m r : ℕ) : ℕ := 2 ^ m * (16 * n * r * (2 * r + 1) ^ n)

/-- The sequence `r` in a tree of dimension `n` whose nodes have global numbers
`o + 1, o + 2, …`. -/
def scaleO (n N o : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => N
  | m + 2 => nextR n (o + (m + 1)) (scaleO n N o (m + 1))

/-- Existence of a tree with scales `R_m = 2^{(o+m)+4} n r_m (2r_m+1)^n` (`m` local). The proof is
as for `TorusBasis.Construction.exists_construction`, with a different sequence of scales. -/
theorem exists_tree {n : ℕ} (hn : 1 ≤ n) (N o : ℕ) :
    ∃ D : Construction n N, ∀ m, 1 ≤ m → m ≤ D.L → D.R m = nextR n (o + m) (D.M (D.c m)) := by
  classical
  obtain ⟨T, hT, -, hmem⟩ := exists_subtree (scaleO n N o) (n - 1) [] 1
  have hnd : T.Nodup := hT.imp fun {a b} h => by
    rintro rfl
    exact Precedes.irrefl a h
  let M : List ℤ → ℕ := fun a => scaleO n N o (1 + T.idxOf a)
  have hM : Agrees (scaleO n N o) M 1 T := fun i hi => by
    simp only [M, hnd.idxOf_getElem i hi]
  have hnode : ∀ a, a ∈ T ↔ IsNode n M a := fun a => by rw [hmem M hM a, isNode_iff_sub hn]
  let c : ℕ → List ℤ := fun m => T.getD (m - 1) []
  have hc : ∀ m (_ : 1 ≤ m) (h : m ≤ T.length), c m = T[m - 1] := fun m h1 h => by
    simp only [c]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hMc : ∀ m, 1 ≤ m → m ≤ T.length → M (c m) = scaleO n N o m := fun m h1 h => by
    rw [hc m h1 h, hM (m - 1) (by omega)]
    congr 1
    omega
  have hL : 1 ≤ T.length := List.length_pos_of_mem ((hnode []).mpr .root)
  refine ⟨{
    M := M
    L := T.length
    c := c
    R := fun m => nextR n (o + m) (scaleO n N o m)
    enum := by
      refine ⟨fun m hm => ?_, fun m hm m' hm' h => ?_, fun a ha => ?_⟩
      · rw [Set.mem_ofPred_eq, ← hnode, hc m hm.1 hm.2]
        exact List.getElem_mem _
      · rw [hc m hm.1 hm.2, hc m' hm'.1 hm'.2, hnd.getElem_inj_iff] at h
        have h1 := hm.1
        have h2 := hm'.1
        omega
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hnode a).mpr ha)
        exact ⟨i + 1, ⟨by omega, by omega⟩, hc (i + 1) (by omega) (by omega)⟩
    dfs := fun m m' h1 h hL' => by
      rw [hc m h1 (by omega), hc m' (by omega) hL']
      exact List.pairwise_iff_getElem.mp hT _ _ _ _ (by omega)
    r_one := hMc 1 le_rfl hL
    R_ge := fun m h1 h => by
      rw [hMc m h1 h]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) le_rfl
    r_succ := fun m h1 h => by
      rw [hMc (m + 1) (by omega) h]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rfl }, fun m h1 h => ?_⟩
  simp only
  rw [hMc m h1 h]

/-! ## The sequence of trees -/

/-- The chosen tree of dimension `k + 1` with `r_1 = N` and numbering offset `o`. -/
def tree (k N o : ℕ) : Construction (k + 1) N := (exists_tree (Nat.succ_pos k) N o).choose

theorem tree_R (k N o : ℕ) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ (tree k N o).L) :
    (tree k N o).R m = nextR (k + 1) (o + m) ((tree k N o).M ((tree k N o).c m)) :=
  (exists_tree (Nat.succ_pos k) N o).choose_spec m h1 hL

/-- The pair (numbering offset, initial `N`) for the tree number `k`. -/
def st : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => ((st k).1 + (tree k (st k).2 (st k).1).L,
      (tree k (st k).2 (st k).1).R (tree k (st k).2 (st k).1).L)

/-- The number of nodes in the trees with numbers `< k`. -/
def off (k : ℕ) : ℕ := (st k).1

/-- The `N` of the tree number `k` (in the paper `r_{a_{k+1}}`). -/
def NN (k : ℕ) : ℕ := (st k).2

/-- The tree number `k`, of dimension `k + 1`. -/
def D (k : ℕ) : Construction (k + 1) (NN k) := tree k (NN k) (off k)

theorem off_zero : off 0 = 0 := rfl
theorem NN_zero : NN 0 = 1 := rfl
theorem off_succ (k : ℕ) : off (k + 1) = off k + (D k).L := rfl
theorem NN_succ (k : ℕ) : NN (k + 1) = (D k).R (D k).L := rfl

theorem one_le_L (k : ℕ) : 1 ≤ (D k).L := by
  obtain ⟨m, h1, h2, -⟩ := exists_index (D k) IsNode.root
  omega

theorem D_R {k m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ (D k).L) :
    (D k).R m = nextR (k + 1) (off k + m) ((D k).M ((D k).c m)) := tree_R k _ _ h1 hL

theorem one_le_NN : ∀ k, 1 ≤ NN k
  | 0 => le_rfl
  | k + 1 => by
    rw [NN_succ]
    exact (Nat.zero_le _).trans_lt
      (N_le_and_lt_R (D k) (Nat.succ_pos k) (one_le_NN k) _ (one_le_L k) le_rfl).2

theorem off_lt_succ (k : ℕ) : off k < off (k + 1) := by
  have := one_le_L k
  rw [off_succ]
  omega

theorem off_strictMono : StrictMono off := strictMono_nat_of_lt_succ off_lt_succ

theorem le_off (k : ℕ) : k ≤ off k := off_strictMono.le_apply

/-! ## Global numbering -/

theorem exists_tr (m : ℕ) : ∃ k, m ≤ off (k + 1) := ⟨m, (Nat.le_succ m).trans (le_off (m + 1))⟩

/-- The number of the tree containing the node with global number `m`. -/
def tr (m : ℕ) : ℕ := Nat.find (exists_tr m)

/-- The local number of the node with global number `m`. -/
def loc (m : ℕ) : ℕ := m - off (tr m)

/-- The dimension `n_m`. -/
def nn (m : ℕ) : ℕ := tr m + 1

/-- `r_m`. -/
def rr (m : ℕ) : ℕ := (D (tr m)).M ((D (tr m)).c (loc m))

/-- `R_m`. -/
def RR (m : ℕ) : ℕ := (D (tr m)).R (loc m)

theorem le_off_tr (m : ℕ) : m ≤ off (tr m + 1) := Nat.find_spec (exists_tr m)

theorem off_tr_lt {m : ℕ} (h : 1 ≤ m) : off (tr m) < m := by
  rcases Nat.eq_zero_or_pos (tr m) with h0 | h0
  · rw [h0, off_zero]
    exact h
  · have h1 := Nat.find_min (exists_tr m) (show tr m - 1 < Nat.find (exists_tr m) from by
      change tr m - 1 < tr m
      omega)
    rw [Nat.sub_add_cancel h0] at h1
    omega

theorem tr_eq {m k : ℕ} (h1 : off k < m) (h2 : m ≤ off (k + 1)) : tr m = k := by
  have a := off_tr_lt (by omega : 1 ≤ m)
  have b := le_off_tr m
  have c1 : k < tr m + 1 := off_strictMono.lt_iff_lt.mp (h1.trans_le b)
  have c2 : tr m < k + 1 := off_strictMono.lt_iff_lt.mp (a.trans_le h2)
  omega

theorem tr_mono {m m' : ℕ} (h : m ≤ m') : tr m ≤ tr m' :=
  Nat.find_min' (exists_tr m) (h.trans (le_off_tr m'))

theorem nn_mono {m m' : ℕ} (h : m ≤ m') : nn m ≤ nn m' := Nat.succ_le_succ (tr_mono h)

theorem tr_lt {m d : ℕ} (h1 : 1 ≤ m) (h : m ≤ off d) : tr m < d :=
  off_strictMono.lt_iff_lt.mp ((off_tr_lt h1).trans_le h)

theorem loc_spec {m : ℕ} (h : 1 ≤ m) :
    1 ≤ loc m ∧ loc m ≤ (D (tr m)).L ∧ off (tr m) + loc m = m := by
  have h1 := off_tr_lt h
  have h2 := le_off_tr m
  rw [off_succ] at h2
  unfold loc
  omega

theorem loc_eq {m k : ℕ} (h1 : off k < m) (h2 : m ≤ off (k + 1)) : loc m = m - off k := by
  rw [loc, tr_eq h1 h2]

/-- `R_m = 2^{m+4} n_m r_m (2 r_m + 1)^{n_m}` (`nextR n m r = 2^m · 16 n r (2r+1)^n`). -/
theorem RR_eq {m : ℕ} (h : 1 ≤ m) : RR m = nextR (nn m) m (rr m) := by
  obtain ⟨h1, h2, h3⟩ := loc_spec h
  rw [RR, D_R h1 h2, h3]
  rfl

/-- `r_1 = 1`. -/
theorem rr_one : rr 1 = 1 := by
  have h1 : tr 1 = 0 := tr_eq (by rw [off_zero]; omega) (le_off 1)
  have h2 : loc 1 = 1 := by rw [loc, h1, off_zero]
  rw [rr, h1, h2, (D 0).r_one, NN_zero]

/-- `r_{m+1} = R_m`, also when the dimension changes. -/
theorem rr_succ {m : ℕ} (h : 1 ≤ m) : rr (m + 1) = RR m := by
  obtain ⟨h1, h2, h3⟩ := loc_spec h
  rcases h2.lt_or_eq with hlt | heq
  · have ht : tr (m + 1) = tr m := tr_eq (by omega) (by rw [off_succ]; omega)
    have hl : loc (m + 1) = loc m + 1 := by rw [loc, ht]; omega
    rw [rr, ht, hl, (D (tr m)).r_succ _ h1 hlt, RR]
  · have hm : m = off (tr m + 1) := by rw [off_succ]; omega
    have ht : tr (m + 1) = tr m + 1 :=
      tr_eq (by omega) (by have := off_lt_succ (tr m + 1); omega)
    have hl : loc (m + 1) = 1 := by rw [loc, ht]; omega
    rw [rr, ht, hl, (D (tr m + 1)).r_one, NN_succ, RR, heq]

theorem rr_lt_RR {m : ℕ} (h : 1 ≤ m) : rr m < RR m := by
  obtain ⟨h1, h2, -⟩ := loc_spec h
  exact (N_le_and_lt_R (D (tr m)) (Nat.succ_pos _) (one_le_NN _) _ h1 h2).2

theorem one_le_rr {m : ℕ} (h : 1 ≤ m) : 1 ≤ rr m := by
  obtain ⟨h1, h2, -⟩ := loc_spec h
  exact (one_le_NN _).trans
    (N_le_and_lt_R (D (tr m)) (Nat.succ_pos _) (one_le_NN _) _ h1 h2).1

theorem RR_pos {m : ℕ} (h : 1 ≤ m) : 0 < RR m := (Nat.zero_le _).trans_lt (rr_lt_RR h)

theorem rr_mono {m m' : ℕ} (h : 1 ≤ m) (hm : m ≤ m') : rr m ≤ rr m' := by
  induction m', hm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [rr_succ (h.trans hk)]
    exact ih.trans (rr_lt_RR (h.trans hk)).le

/-- `R_{m+1} ≥ 2 R_m`, also when the dimension changes. -/
theorem two_mul_RR_le {m : ℕ} (h : 1 ≤ m) : 2 * RR m ≤ RR (m + 1) := by
  rw [RR_eq (Nat.le_succ_of_le h), rr_succ h, nextR]
  have e1 : 2 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have e2 : 1 ≤ (2 * RR m + 1) ^ nn (m + 1) := Nat.one_le_pow _ _ (by omega)
  have e3 : RR m ≤ 16 * nn (m + 1) * RR m :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (Nat.succ_pos _))
  exact Nat.mul_le_mul e1 (e3.trans (Nat.le_mul_of_pos_right _ e2))

/-- The first node of the tree `k` has `r = N_k`. -/
theorem rr_off_succ (k : ℕ) : rr (off k + 1) = NN k := by
  have ht : tr (off k + 1) = k := tr_eq (by omega) (off_lt_succ k)
  have hl : loc (off k + 1) = 1 := by rw [loc, ht]; omega
  rw [rr, ht, hl, (D k).r_one]

theorem tr_off_succ (k : ℕ) : tr (off (k + 1)) = k := tr_eq (off_lt_succ k) le_rfl

/-- The set `A` of the tree `k` lies in the cube whose radius is the `r` of its last node. -/
theorem absMax_le_of_mem {k : ℕ} {x : Fin (k + 1) → ℤ} (hx : x ∈ (D k).A) :
    absMax x ≤ rr (off (k + 1)) := by
  have h := (D k).absMax_le_of_mem_A (Nat.succ_pos k) (one_le_NN k) hx
  have h1 := one_le_L k
  have hl : loc (off (k + 1)) = (D k).L := by rw [loc, tr_off_succ, off_succ]; omega
  simp only [Construction.r, show (D k).L ≠ 0 by omega, ite_false] at h
  rw [rr, tr_off_succ, hl]
  exact_mod_cast h

end TorusMaximal
