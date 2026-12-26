import Batteries.Tactic.OpenPrivate
import VariationCompactGroups.TorusMaximal.Chain

/-!
# Positive part: the sequence of trees with denominators

Reference: `variation-compact-groups.tex`, Part II, §E4.
A generalization of `TorusMaximal.Chain` with `q_k` and `t_k`.

The tree with index `k` (`k = 0, 1, …`) has dimension `k + 1`, so it corresponds to tree `k + 1`
of the paper. We take `q_{k+1} = (k+1)!` and `t_{k+1} = (k+1)!^{k+1}`.

* `Dr k : TorusBasis.Construction (k + 1) (NNq k)`: the tree with INTEGER parameters
  (`q r_m`, `q R_m`);
* `rI m`, `RI m : ℕ`: the integer parameters of the node with global number `m ≥ 1`;
* `rr m`, `RR m : ℝ`: the physical radii `r_m = rI m / (tr m + 1)!`, `R_m = RI m / (tr m + 1)!`;
* `off k`: the number of nodes in the trees with indices `< k`
  (`I_{k+1} = [off k + 1, off (k + 1)]`);
* `tr m`, `loc m`: the tree index and the local number of the node `m`; `nn m = tr m + 1`: the
  dimension `n_m`.

Relations from the paper: `r_1 = 1` (`rr_one`), `R_m = 2^{m+4} n_m r_m t (2 q r_m + 1)^{n_m}`
(`RR_eq`, equality in place of `≥`), `r_{m+1} = R_m` also when the tree changes (`rr_succ`).
-/

open scoped BigOperators Nat

noncomputable section

namespace CompactVariation

open TorusBasis

open private exists_subtree Agrees isNode_iff_sub
  Precedes.irrefl exists_index N_le_and_lt_R
  from VariationCompactGroups.TorusBasis.CharacterBasis

/-! ## A tree with a factor `t` and shifted numbering of scales -/

/-- The sequence `q r` in a tree of dimension `n` with factor `t`, with global numbers
`o + 1, o + 2, …`. -/
def scaleT (t n N o : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => N
  | m + 2 => t * TorusMaximal.nextR n (o + (m + 1)) (scaleT t n N o (m + 1))

/-- Existence of a tree with scales `R_m = t · 2^{(o+m)+4} n r_m (2r_m+1)^n` (`m` local). The proof
is as for `TorusMaximal.exists_tree`, with the additional factor `t`. -/
theorem exists_treeT {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) (N o : ℕ) :
    ∃ D : Construction n N, ∀ m, 1 ≤ m → m ≤ D.L →
      D.R m = t * TorusMaximal.nextR n (o + m) (D.M (D.c m)) := by
  classical
  obtain ⟨T, hT, -, hmem⟩ := exists_subtree (scaleT t n N o) (n - 1) [] 1
  have hnd : T.Nodup := hT.imp fun {a b} h => by
    rintro rfl
    exact Precedes.irrefl a h
  let M : List ℤ → ℕ := fun a => scaleT t n N o (1 + T.idxOf a)
  have hM : Agrees (scaleT t n N o) M 1 T := fun i hi => by
    simp only [M, hnd.idxOf_getElem i hi]
  have hnode : ∀ a, a ∈ T ↔ IsNode n M a := fun a => by rw [hmem M hM a, isNode_iff_sub hn]
  let c : ℕ → List ℤ := fun m => T.getD (m - 1) []
  have hc : ∀ m (_ : 1 ≤ m) (h : m ≤ T.length), c m = T[m - 1] := fun m h1 h => by
    simp only [c]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hMc : ∀ m, 1 ≤ m → m ≤ T.length → M (c m) = scaleT t n N o m := fun m h1 h => by
    rw [hc m h1 h, hM (m - 1) (by omega)]
    congr 1
    omega
  have hL : 1 ≤ T.length := List.length_pos_of_mem ((hnode []).mpr .root)
  refine ⟨{
    M := M
    L := T.length
    c := c
    R := fun m => t * TorusMaximal.nextR n (o + m) (scaleT t n N o m)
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
      exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) le_rfl).trans
        (Nat.le_mul_of_pos_left _ ht)
    r_succ := fun m h1 h => by
      rw [hMc (m + 1) (by omega) h]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rfl }, fun m h1 h => ?_⟩
  simp only
  rw [hMc m h1 h]

/-! ## The sequence of trees -/

theorem one_le_tq (k : ℕ) : 1 ≤ (k + 1)! ^ (k + 1) := Nat.one_le_pow _ _ (Nat.factorial_pos _)

/-- The chosen tree of dimension `k + 1` with `q r_1 = N`, factor `t = (k+1)!^{k+1}` and numbering
shift `o`. -/
def treeT (k N o : ℕ) : Construction (k + 1) N :=
  (exists_treeT (one_le_tq k) (Nat.succ_pos k) N o).choose

theorem treeT_R (k N o : ℕ) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ (treeT k N o).L) :
    (treeT k N o).R m =
      (k + 1)! ^ (k + 1) * TorusMaximal.nextR (k + 1) (o + m) ((treeT k N o).M ((treeT k N o).c m)) :=
  (exists_treeT (one_le_tq k) (Nat.succ_pos k) N o).choose_spec m h1 hL

/-- The pair (numbering shift, initial `N`) for the tree with index `k`. The factor `k + 2` is
`q_{k+2} / q_{k+1} = (k+2)! / (k+1)!`. -/
def stq : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => ((stq k).1 + (treeT k (stq k).2 (stq k).1).L,
      (k + 2) * (treeT k (stq k).2 (stq k).1).R (treeT k (stq k).2 (stq k).1).L)

/-- The number of nodes in the trees with indices `< k`. -/
def off (k : ℕ) : ℕ := (stq k).1

/-- The `N` of the tree with index `k`; in the paper `q_{k+1} r_{a_{k+1}}`. -/
def NNq (k : ℕ) : ℕ := (stq k).2

/-- The tree with index `k`, of dimension `k + 1`, with integer parameters. -/
def Dr (k : ℕ) : Construction (k + 1) (NNq k) := treeT k (NNq k) (off k)

theorem off_zero : off 0 = 0 := rfl
theorem NNq_zero : NNq 0 = 1 := rfl
theorem off_succ (k : ℕ) : off (k + 1) = off k + (Dr k).L := rfl
theorem NNq_succ (k : ℕ) : NNq (k + 1) = (k + 2) * (Dr k).R (Dr k).L := rfl

theorem one_le_L (k : ℕ) : 1 ≤ (Dr k).L := by
  obtain ⟨m, h1, h2, -⟩ := exists_index (Dr k) IsNode.root
  omega

theorem Dr_R {k m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ (Dr k).L) :
    (Dr k).R m = (k + 1)! ^ (k + 1) * TorusMaximal.nextR (k + 1) (off k + m) ((Dr k).M ((Dr k).c m)) :=
  treeT_R k _ _ h1 hL

theorem one_le_NNq : ∀ k, 1 ≤ NNq k
  | 0 => le_rfl
  | k + 1 => by
    rw [NNq_succ]
    exact Nat.mul_pos (by omega) ((Nat.zero_le _).trans_lt
      (N_le_and_lt_R (Dr k) (Nat.succ_pos k) (one_le_NNq k) _ (one_le_L k) le_rfl).2)

theorem off_lt_succ (k : ℕ) : off k < off (k + 1) := by
  have := one_le_L k
  rw [off_succ]
  omega

theorem off_strictMono : StrictMono off := strictMono_nat_of_lt_succ off_lt_succ

theorem le_off (k : ℕ) : k ≤ off k := off_strictMono.le_apply

/-! ## Global numbering -/

theorem exists_tr (m : ℕ) : ∃ k, m ≤ off (k + 1) := ⟨m, (Nat.le_succ m).trans (le_off (m + 1))⟩

/-- The index of the tree containing the node with global number `m`. -/
def tr (m : ℕ) : ℕ := Nat.find (exists_tr m)

/-- The local number of the node with global number `m`. -/
def loc (m : ℕ) : ℕ := m - off (tr m)

/-- The dimension `n_m`. -/
abbrev nn (m : ℕ) : ℕ := tr m + 1

/-- The integer parameter `q r_m`. -/
def rI (m : ℕ) : ℕ := (Dr (tr m)).M ((Dr (tr m)).c (loc m))

/-- The integer parameter `q R_m`. -/
def RI (m : ℕ) : ℕ := (Dr (tr m)).R (loc m)

/-- The physical radius `r_m`. -/
def rr (m : ℕ) : ℝ := (rI m : ℝ) / ((tr m + 1)! : ℕ)

/-- The physical radius `R_m`. -/
def RR (m : ℕ) : ℝ := (RI m : ℝ) / ((tr m + 1)! : ℕ)

theorem factR_pos (n : ℕ) : (0 : ℝ) < (n ! : ℕ) := by exact_mod_cast n.factorial_pos

theorem fact_mul_rr (m : ℕ) : (((tr m + 1)! : ℕ) : ℝ) * rr m = rI m :=
  mul_div_cancel₀ _ (factR_pos _).ne'

theorem fact_mul_RR (m : ℕ) : (((tr m + 1)! : ℕ) : ℝ) * RR m = RI m :=
  mul_div_cancel₀ _ (factR_pos _).ne'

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
    1 ≤ loc m ∧ loc m ≤ (Dr (tr m)).L ∧ off (tr m) + loc m = m := by
  have h1 := off_tr_lt h
  have h2 := le_off_tr m
  rw [off_succ] at h2
  unfold loc
  omega

theorem loc_eq {m k : ℕ} (h1 : off k < m) (h2 : m ≤ off (k + 1)) : loc m = m - off k := by
  rw [loc, tr_eq h1 h2]

theorem tr_off_succ (k : ℕ) : tr (off (k + 1)) = k := tr_eq (off_lt_succ k) le_rfl

theorem tr_off_add_one (k : ℕ) : tr (off k + 1) = k :=
  tr_eq (Nat.lt_succ_self _) (off_lt_succ k)

/-! ## Radii -/

theorem RI_eq {m : ℕ} (h : 1 ≤ m) :
    RI m = (tr m + 1)! ^ (tr m + 1) * TorusMaximal.nextR (tr m + 1) m (rI m) := by
  obtain ⟨h1, h2, h3⟩ := loc_spec h
  rw [RI, Dr_R h1 h2, h3]
  rfl

/-- `R_m = 2^{m+4} n_m r_m t (2 q r_m + 1)^{n_m}`, where `q = n_m!`, `t = (n_m!)^{n_m}`. -/
theorem RR_eq {m : ℕ} (h : 1 ≤ m) :
    RR m = 2 ^ (m + 4) * (nn m : ℝ) * rr m * (((nn m)! : ℕ) : ℝ) ^ nn m *
      (2 * (((nn m)! : ℕ) : ℝ) * rr m + 1) ^ nn m := by
  have hq := (factR_pos (nn m)).ne'
  have h1 : (RI m : ℝ) = (((nn m)! : ℕ) : ℝ) ^ nn m *
      (2 ^ m * (16 * (nn m : ℝ) * rI m * (2 * (rI m : ℝ) + 1) ^ nn m)) := by
    rw [RI_eq h, TorusMaximal.nextR]
    push_cast
    ring
  refine mul_left_cancel₀ hq ?_
  rw [fact_mul_RR, h1, mul_assoc 2 (((nn m)! : ℕ) : ℝ) (rr m), fact_mul_rr, ← fact_mul_rr m]
  ring

theorem one_le_rI {m : ℕ} (h : 1 ≤ m) : 1 ≤ rI m := by
  obtain ⟨h1, h2, -⟩ := loc_spec h
  exact (one_le_NNq _).trans
    (N_le_and_lt_R (Dr (tr m)) (Nat.succ_pos _) (one_le_NNq _) _ h1 h2).1

theorem rr_pos {m : ℕ} (h : 1 ≤ m) : 0 < rr m :=
  div_pos (by exact_mod_cast one_le_rI h) (factR_pos _)

theorem sixteen_mul_rI_le {m : ℕ} (h : 1 ≤ m) : 16 * rI m ≤ RI m := by
  have e : RI m = ((tr m + 1)! ^ (tr m + 1) * 2 ^ m * (tr m + 1) *
      (2 * rI m + 1) ^ (tr m + 1)) * (16 * rI m) := by
    rw [RI_eq h, TorusMaximal.nextR]
    ring
  rw [e]
  refine Nat.le_mul_of_pos_left _ ?_
  have := Nat.factorial_pos (tr m + 1)
  positivity

theorem two_mul_rr_le {m : ℕ} (h : 1 ≤ m) : 2 * rr m ≤ RR m := by
  have h1 : (16 : ℝ) * rI m ≤ RI m := by exact_mod_cast sixteen_mul_rI_le h
  have h2 : (0 : ℝ) ≤ rI m := Nat.cast_nonneg _
  rw [rr, RR, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (factR_pos _).le

theorem rr_lt_RR {m : ℕ} (h : 1 ≤ m) : rr m < RR m := by
  have h1 := two_mul_rr_le h
  have h2 := rr_pos h
  linarith

theorem RR_pos {m : ℕ} (h : 1 ≤ m) : 0 < RR m := (rr_pos h).trans (rr_lt_RR h)

/-- The first node of tree `k` has `q r = N_k`. -/
theorem rI_off_add_one (k : ℕ) : rI (off k + 1) = NNq k := by
  have ht := tr_off_add_one k
  have hl : loc (off k + 1) = 1 := by rw [loc, ht]; omega
  rw [rI, ht, hl, (Dr k).r_one]

theorem rr_off_succ (k : ℕ) : rr (off k + 1) = (NNq k : ℝ) / ((k + 1)! : ℕ) := by
  rw [rr, rI_off_add_one, tr_off_add_one]

/-- `r_1 = 1`. -/
theorem rr_one : rr 1 = 1 := by
  have h := rr_off_succ 0
  rw [off_zero, NNq_zero] at h
  simpa using h

/-- `r_{m+1} = R_m`, also when the tree changes. -/
theorem rr_succ {m : ℕ} (h : 1 ≤ m) : rr (m + 1) = RR m := by
  obtain ⟨h1, h2, h3⟩ := loc_spec h
  rcases h2.lt_or_eq with hlt | heq
  · have ht : tr (m + 1) = tr m := tr_eq (by omega) (by rw [off_succ]; omega)
    have hl : loc (m + 1) = loc m + 1 := by rw [loc, ht]; omega
    rw [rr, rI, ht, hl, (Dr (tr m)).r_succ _ h1 hlt, RR, RI]
  · have hm : m = off (tr m + 1) := by rw [off_succ]; omega
    have h4 : rr (m + 1) = rr (off (tr m + 1) + 1) := by rw [← hm]
    have h5 : ((tr m + 1 + 1)! : ℕ) = (tr m + 2) * (tr m + 1)! := Nat.factorial_succ _
    have h6 : ((tr m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [h4, rr_off_succ, NNq_succ, h5, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ h6,
      RR, RI, heq]

theorem rr_mono {m m' : ℕ} (h : 1 ≤ m) (hm : m ≤ m') : rr m ≤ rr m' := by
  induction m', hm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [rr_succ (h.trans hk)]
    exact ih.trans (rr_lt_RR (h.trans hk)).le

theorem one_le_rr {m : ℕ} (h : 1 ≤ m) : 1 ≤ rr m := by
  rw [← rr_one]
  exact rr_mono le_rfl h

/-- `R_{m+1} ≥ 2 R_m`, also when the tree changes. -/
theorem two_mul_RR_le {m : ℕ} (h : 1 ≤ m) : 2 * RR m ≤ RR (m + 1) := by
  rw [← rr_succ h]
  exact two_mul_rr_le (Nat.le_succ_of_le h)

/-- `r_m ≥ m`; in particular `r_{a_k} → ∞`. -/
theorem le_rr {m : ℕ} (h : 1 ≤ m) : (m : ℝ) ≤ rr m := by
  induction m, h using Nat.le_induction with
  | base => rw [rr_one, Nat.cast_one]
  | succ k hk ih =>
    have h1 := two_mul_rr_le hk
    have h2 := one_le_rr hk
    rw [rr_succ hk]
    push_cast
    linarith

/-- The choice of `R_m` in the paper: `η_m t (2 q r_m + 1)^{n_m} = 2^{-m} / 4`, where
`η_m = 4 n_m r_m / R_m`. -/
theorem eta_eq {m : ℕ} (h : 1 ≤ m) :
    4 * (nn m : ℝ) * rr m / RR m * ((((nn m)! : ℕ) : ℝ) ^ nn m *
      (2 * (((nn m)! : ℕ) : ℝ) * rr m + 1) ^ nn m) = (2 ^ m)⁻¹ / 4 := by
  have hR := (RR_pos h).ne'
  have hr := rr_pos h
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_mul_eq_mul_div, div_eq_iff hR, RR_eq h, pow_add]
  field_simp
  ring

/-! ## The sets `A` of the trees -/

theorem one_le_NNq' (k : ℕ) : k + 1 ≤ NNq k ∧ (k + 1)! * (k + 1) ≤ NNq k := by
  have h1 := le_rr (Nat.le_add_left 1 (off k))
  rw [rr_off_succ, le_div_iff₀ (factR_pos _)] at h1
  have h2 : (off k + 1) * (k + 1)! ≤ NNq k := by exact_mod_cast h1
  have h3 := le_off k
  have h4 : (k + 1) * (k + 1)! ≤ NNq k := (Nat.mul_le_mul_right _ (by omega)).trans h2
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans h4, by rwa [mul_comm]⟩

theorem finite_A_Dr (k : ℕ) : (Dr k).A.Finite := (Dr k).finite_A (Nat.succ_pos k) (one_le_NNq k)

/-- The set `A` of tree `k` contains the integer cube of radius `N_k`. -/
theorem mem_A_of_abs_le {k : ℕ} {x : Fin (k + 1) → ℤ} (h : ∀ i, |x i| ≤ (NNq k : ℤ)) :
    x ∈ (Dr k).A := (Dr k).mem_A_of_abs_le (Nat.succ_pos k) (one_le_NNq k) h

/-- The set `A` of tree `k` lies in the cube of radius `q r` of the last node. -/
theorem absMax_le_rI_of_mem {k : ℕ} {x : Fin (k + 1) → ℤ} (hx : x ∈ (Dr k).A) :
    absMax x ≤ rI (off (k + 1)) := by
  have h := (Dr k).absMax_le_of_mem_A (Nat.succ_pos k) (one_le_NNq k) hx
  have h1 := one_le_L k
  have hl : loc (off (k + 1)) = (Dr k).L := by rw [loc, tr_off_succ, off_succ]; omega
  simp only [Construction.r, show (Dr k).L ≠ 0 by omega, ite_false] at h
  rw [rI, tr_off_succ, hl]
  exact_mod_cast h

/-- The same in physical radii: `|x| ≤ q r_{b_{k+1}}`. -/
theorem absMax_le_of_mem {k : ℕ} {x : Fin (k + 1) → ℤ} (hx : x ∈ (Dr k).A) :
    (absMax x : ℝ) ≤ (((k + 1)! : ℕ) : ℝ) * rr (off (k + 1)) := by
  have h := fact_mul_rr (off (k + 1))
  rw [tr_off_succ] at h
  rw [h]
  exact_mod_cast absMax_le_rI_of_mem hx

/-- The set `A` of tree `k`, scaled by `q_{k+2} / q_{k+1} = k + 2`, fits in the cube of radius
`N_{k+1}`; hence `F_{k+1} ⊆ F_{k+2}`. -/
theorem mul_absMax_le_NNq {k : ℕ} {x : Fin (k + 1) → ℤ} (hx : x ∈ (Dr k).A) :
    (k + 2) * absMax x ≤ NNq (k + 1) := by
  have h1 := one_le_L k
  have h := (Dr k).absMax_le_of_mem_A (Nat.succ_pos k) (one_le_NNq k) hx
  simp only [Construction.r, show (Dr k).L ≠ 0 by omega, ite_false] at h
  have h2 : absMax x ≤ (Dr k).M ((Dr k).c (Dr k).L) := by exact_mod_cast h
  have h3 := (N_le_and_lt_R (Dr k) (Nat.succ_pos k) (one_le_NNq k) _ h1 le_rfl).2
  rw [NNq_succ]
  exact Nat.mul_le_mul_left _ (h2.trans h3.le)

/-- **Lemma E.4 in physical radii** (the basis of (E4.2)): if `|x| < q R_m`, and `m` is the root
of its tree or `|x| > q r_{m-1}`, then `x ∈ A ↔ x ∈ H_m`. -/
theorem mem_A_iff_mem_H {m : ℕ} (h1 : 1 ≤ m) (x : Fin (tr m + 1) → ℤ)
    (hR : (absMax x : ℝ) < (((tr m + 1)! : ℕ) : ℝ) * RR m)
    (hlo : loc m = 1 ∨ (((tr m + 1)! : ℕ) : ℝ) * rr (m - 1) < absMax x) :
    x ∈ (Dr (tr m)).A ↔ x ∈ (Dr (tr m)).H (loc m) := by
  obtain ⟨hl1, hl2, hl3⟩ := loc_spec h1
  refine (Dr (tr m)).mem_A_iff_mem_H (Nat.succ_pos _) (one_le_NNq _) hl1 hl2 x ?_ ?_
  · rcases Nat.eq_or_lt_of_le hl1 with h | h
    · rw [← h]
      simp only [Construction.r, Nat.sub_self, ite_true]
      have : (0 : ℤ) ≤ (absMax x : ℤ) := Int.natCast_nonneg _
      omega
    · have h2 := hlo.resolve_left (by omega)
      have ht : tr (m - 1) = tr m := tr_eq (by omega) (by have := le_off_tr m; omega)
      have hl : loc (m - 1) = loc m - 1 := by rw [loc, ht]; omega
      have h3 := fact_mul_rr (m - 1)
      rw [ht] at h3
      rw [h3, rI, ht, hl] at h2
      simp only [Construction.r, show loc m - 1 ≠ 0 by omega, ite_false]
      exact_mod_cast h2
  · rw [fact_mul_RR] at hR
    exact_mod_cast hR

end CompactVariation

#print axioms CompactVariation.RR_eq
#print axioms CompactVariation.rr_succ
#print axioms CompactVariation.eta_eq
#print axioms CompactVariation.mem_A_iff_mem_H
