import CharacterBasis.Basic

/-!
# The tree construction

Section 3 of the paper: the data of the construction (`Construction`), Lemma 3.2
(`Construction.mem_A_iff_mem_H`) and the existence of the construction for all `n, N ≥ 1`
(`Construction.exists_construction`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

noncomputable section

namespace CharacterBasis

/-! ## The construction of Section 3 and Lemma 3.2 (`lem:comb`)

Lemma 3.2 is proved here for ARBITRARY data satisfying the conditions of the construction of
Section 3, collected in the structure `Construction n N` (`Construction.mem_A_iff_mem_H`). Such
data exist for all `n, N ≥ 1` (`Construction.exists_construction`), so the lemma is not vacuous;
the combined version with no assumptions on the data is `Construction.exists_construction_spec`.

The sequence `(c_1, …, c_k)` of the paper is the list `[c_1, …, c_k] : List ℤ`. Coordinates of
points and lists are numbered from `0`, so `x_{i+1}` of the paper is `x ⟨i, _⟩`. Nodes are numbered
from `1` to `L`, as in the paper. -/

section Tree

/-- Nodes of the tree: the root `∅` is a node, and a node `c` of length less than `n - 1` has
children `(c, j)`, `|j| ≤ M_c`. (`M` is a function on all sequences, but its values off the nodes
do not matter.) -/
inductive IsNode (n : ℕ) (M : List ℤ → ℕ) : List ℤ → Prop
  | root : IsNode n M []
  | child {c : List ℤ} {j : ℤ} : IsNode n M c → c.length + 1 < n → |j| ≤ (M c : ℤ) →
      IsNode n M (c ++ [j])

/-- `Precedes a b`: in the depth-first traversal of the tree `a` is visited before `b`. In
accordance with the paper ("first a node, then the subtrees of its children `(c,j)`, taken in
decreasing order of `j`"):
* either `b` is a proper descendant of `a` (a node comes before its subtree);
* or for some common ancestor `d` and `j > j'` the node `a` lies in the subtree of the child
  `(d, j)`, and `b` in the subtree of the child `(d, j')`.
Here `p <+: q` means "`p` is a prefix of `q`", i.e. `q` lies in the subtree of `p`. -/
def Precedes (a b : List ℤ) : Prop :=
  (a <+: b ∧ a ≠ b) ∨ ∃ (d : List ℤ) (j j' : ℤ), j' < j ∧ d ++ [j] <+: a ∧ d ++ [j'] <+: b

/-- The data of the construction of Section 3 for fixed `n, N`: the numbers `M_c`, the enumeration
`c_1, …, c_L` of all nodes in depth-first order, the numbers `R_m` and the conditions (3.1), in
which `r_m = M_{c_m}`. The values `c m`, `R m` for `m` outside `{1, …, L}` do not matter. -/
structure Construction (n N : ℕ) where
  /-- The numbers `M_c`. -/
  M : List ℤ → ℕ
  /-- The number of nodes. -/
  L : ℕ
  /-- The enumeration of the nodes `c_1, …, c_L`. -/
  c : ℕ → List ℤ
  /-- The numbers `R_1, …, R_L`. -/
  R : ℕ → ℕ
  /-- `c_1, …, c_L` are all the nodes, each exactly once. -/
  enum : Set.BijOn c (Set.Icc 1 L) {a | IsNode n M a}
  /-- The nodes are numbered in depth-first order. -/
  dfs : ∀ m m', 1 ≤ m → m < m' → m' ≤ L → Precedes (c m) (c m')
  /-- (3.1): `r_1 = N`. -/
  r_one : M (c 1) = N
  /-- (3.1): `R_m ≥ 2^m · 16 n r_m (2 r_m + 1)^n` for `1 ≤ m ≤ L`. -/
  R_ge : ∀ m, 1 ≤ m → m ≤ L → 2 ^ m * (16 * n * M (c m) * (2 * M (c m) + 1) ^ n) ≤ R m
  /-- (3.1): `r_{m+1} = R_m`. For `m = L` there is no node `c_{L+1}`, so the condition concerns
`m < L`. -/
  r_succ : ∀ m, 1 ≤ m → m < L → M (c (m + 1)) = R m

/-- `|x| = max_i |x_i|` for `x ∈ ℤ^n` (Conventions). -/
def absMax {n : ℕ} (x : Fin n → ℤ) : ℕ := Finset.univ.sup fun i => (x i).natAbs

/-- The initial segment `x_{≤ i} = (x_1, …, x_i)` of a point `x ∈ ℤ^n`, as a sequence
(Conventions). -/
def pre {n : ℕ} (x : Fin n → ℤ) (i : ℕ) : List ℤ := (List.ofFn x).take i

namespace Construction

variable {n N : ℕ} (D : Construction n N)

/-- `r_m = M_{c_m}` for `m ≥ 1` and `r_0 = -1`, as in Lemma 3.2. -/
def r (m : ℕ) : ℤ := if m = 0 then -1 else D.M (D.c m)

/-- (3.2): `A = {x ∈ ℤ^n : |x_{i+1}| ≤ M_{x_{≤ i}} for i = 0, …, n-1}`. -/
def A : Set (Fin n → ℤ) :=
  {x | ∀ (i : ℕ) (hi : i < n), |x ⟨i, hi⟩| ≤ (D.M (pre x i) : ℤ)}

/-- (3.3): for `c = c_m` of length `k` the set `H_m` is the union of
`{x : ∃ 1 ≤ i ≤ k, x_{<i} = c_{<i}, -M_{c_{<i}} ≤ x_i < c_i}` and
`{x : x_{≤k} = c, |x_{k+1}| ≤ r_m}`.
(`i` of the paper is `i + 1` here. The conditions `i < n` and `k < n` are needed only to write
down the coordinate; for a node `c` they always hold, since `k ≤ n - 1`.) -/
def H (m : ℕ) : Set (Fin n → ℤ) :=
  {x | ∃ (i : ℕ) (hi : i < (D.c m).length) (hn : i < n),
      pre x i = (D.c m).take i ∧
      -(D.M ((D.c m).take i) : ℤ) ≤ x ⟨i, hn⟩ ∧ x ⟨i, hn⟩ < (D.c m)[i]} ∪
  {x | pre x (D.c m).length = D.c m ∧
      ∃ hk : (D.c m).length < n, |x ⟨(D.c m).length, hk⟩| ≤ D.r m}

private lemma take_of_append_prefix {d a : List ℤ} {j : ℤ} (h : d ++ [j] <+: a) :
    a.take d.length = d ∧ a[d.length]? = some j := by
  obtain ⟨t, rfl⟩ := h
  simp

private lemma take_pre (x : Fin n → ℤ) {i j : ℕ} (h : j ≤ i) : (pre x i).take j = pre x j := by
  simp [pre, List.take_take, h]

lemma length_pre (x : Fin n → ℤ) {i : ℕ} (h : i ≤ n) : (pre x i).length = i := by
  simp [pre, h]

lemma getElem?_pre (x : Fin n → ℤ) {i t : ℕ} (h : t < i) (ht : t < n) :
    (pre x i)[t]? = some (x ⟨t, ht⟩) := by
  simp [pre, h, ht]

private lemma pre_succ (x : Fin n → ℤ) {i : ℕ} (h : i < n) :
    pre x (i + 1) = pre x i ++ [x ⟨i, h⟩] := by
  simp [pre, List.take_add_one, h]

lemma abs_le_absMax (x : Fin n → ℤ) (i : Fin n) : |x i| ≤ (absMax x : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)

lemma exists_abs_eq_absMax (hn : 1 ≤ n) (x : Fin n → ℤ) :
    ∃ i, |x i| = (absMax x : ℤ) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    fun i => (x i).natAbs
  exact ⟨i, by rw [Int.abs_eq_natAbs, absMax, hi]⟩

/-- A node has length at most `n - 1`, and its coordinates satisfy
`|c_{i+1}| ≤ M_{c_{≤ i}}`. -/
lemma isNode_spec {M : List ℤ → ℕ} (hn : 1 ≤ n) {a : List ℤ} (h : IsNode n M a) :
    a.length < n ∧ ∀ (i : ℕ) (hi : i < a.length), |a[i]| ≤ (M (a.take i) : ℤ) := by
  induction h with
  | root => exact ⟨hn, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @child c j _ hlen hj ih =>
    refine ⟨by simpa using hlen, fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi : i < c.length + 1)) with h | rfl
    · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
      exact ih.2 i h
    · simpa using hj

/-- "The conditions with smaller indices guarantee that `x_{≤ i}` is a node" (remark after
(3.2)). -/
private lemma isNode_pre {M : List ℤ → ℕ} (x : Fin n → ℤ) : ∀ {i : ℕ}, i < n →
    (∀ (t : ℕ) (_ : t < i) (ht : t < n), |x ⟨t, ht⟩| ≤ (M (pre x t) : ℤ)) → IsNode n M (pre x i)
  | 0, _, _ => by simpa [pre] using IsNode.root
  | i + 1, hi, h => by
    rw [pre_succ x (Nat.lt_of_succ_lt hi)]
    refine .child (isNode_pre x (Nat.lt_of_succ_lt hi) fun t ht => h t (Nat.lt_succ_of_lt ht)) ?_
      (h i (Nat.lt_succ_self i) _)
    rwa [length_pre x (Nat.lt_of_succ_lt hi).le]

/-- `N ≤ r_m` and `r_m < R_m`; in the paper: "to every node `c` we attach an integer `M_c ≥ N`"
and "the sequence `(r_m)` is increasing". -/
lemma N_le_and_lt_R (hn : 1 ≤ n) (hN : 1 ≤ N) : ∀ m, 1 ≤ m → m ≤ D.L →
    N ≤ D.M (D.c m) ∧ D.M (D.c m) < D.R m := by
  have key : ∀ m, 1 ≤ m → m ≤ D.L → N ≤ D.M (D.c m) → D.M (D.c m) < D.R m := by
    intro m h1 hL h
    refine lt_of_lt_of_le ?_ (D.R_ge m h1 hL)
    have hpos : 0 < D.M (D.c m) := by omega
    have e1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have e2 : 1 ≤ (2 * D.M (D.c m) + 1) ^ n := Nat.one_le_pow _ _ (by omega)
    calc D.M (D.c m) < 16 * D.M (D.c m) := by omega
      _ ≤ 16 * n * D.M (D.c m) := by nlinarith
      _ ≤ 16 * n * D.M (D.c m) * (2 * D.M (D.c m) + 1) ^ n := Nat.le_mul_of_pos_right _ e2
      _ ≤ _ := Nat.le_mul_of_pos_left _ e1
  intro m h1
  induction m, h1 using Nat.le_induction with
  | base => exact fun hL => ⟨D.r_one.ge, key 1 le_rfl hL D.r_one.ge⟩
  | succ m h1 ih =>
    intro hL
    obtain ⟨a, b⟩ := ih (by omega)
    have h : N ≤ D.M (D.c (m + 1)) := by rw [D.r_succ m h1 (by omega)]; omega
    exact ⟨h, key _ (by omega) hL h⟩

/-- `R_m ≤ r_{m'}` for `m < m'`. -/
private lemma R_le_M (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) : ∀ m', m < m' → m' ≤ D.L →
    D.R m ≤ D.M (D.c m') := by
  intro m' h
  induction m', (show m + 1 ≤ m' from h) using Nat.le_induction with
  | base => exact fun hL => (D.r_succ m h1 (by omega)).ge
  | succ m' h' ih =>
    intro hL
    rw [D.r_succ m' (by omega) (by omega)]
    exact (ih h' (by omega)).trans (D.N_le_and_lt_R hn hN m' (by omega) (by omega)).2.le

/-- The sequence `(r_m)` is strictly increasing (the paper: "The sequence `(r_m)` is
increasing"). -/
theorem M_lt_M (hn : 1 ≤ n) (hN : 1 ≤ N) {m m' : ℕ} (h1 : 1 ≤ m) (h : m < m') (hL : m' ≤ D.L) :
    D.M (D.c m) < D.M (D.c m') :=
  (D.N_le_and_lt_R hn hN m h1 (by omega)).2.trans_le (D.R_le_M hn hN h1 m' h hL)

lemma exists_index {a : List ℤ} (h : IsNode n D.M a) :
    ∃ m, 1 ≤ m ∧ m ≤ D.L ∧ D.c m = a := by
  obtain ⟨m, hm, e⟩ := D.enum.surjOn h
  exact ⟨m, hm.1, hm.2, e⟩

/-- **Lemma 3.2** (`lem:comb`), for arbitrary data of the construction of Section 3 (the
existence of such data is a separate part B). Let `r_0 = -1` and `1 ≤ m ≤ L`. If
`r_{m-1} < |x| < R_m`, then `x ∈ A` if and only if `x ∈ H_m`. -/
theorem mem_A_iff_mem_H (hn : 1 ≤ n) (hN : 1 ≤ N) {m : ℕ} (h1 : 1 ≤ m) (hL : m ≤ D.L)
    (x : Fin n → ℤ) (hlo : D.r (m - 1) < (absMax x : ℤ)) (hhi : absMax x < D.R m) :
    x ∈ D.A ↔ x ∈ D.H m := by
  have hcm : IsNode n D.M (D.c m) := D.enum.mapsTo ⟨h1, hL⟩
  obtain ⟨hk, hc⟩ := isNode_spec hn hcm
  have hr : D.r m = D.M (D.c m) := by simp [r, Nat.one_le_iff_ne_zero.mp h1]
  constructor
  · -- `x ∈ A ⟹ x ∈ H_m`
    intro hx
    obtain ⟨⟨i, hi⟩, hmax⟩ := exists_abs_eq_absMax hn x
    -- the node `x_{≤ i}` has index `m' ≥ m`
    obtain ⟨m', h1', hL', hm'⟩ := D.exists_index (isNode_pre x hi fun t _ ht => hx t ht)
    have hmm : m ≤ m' := by
      by_contra hlt
      push Not at hlt
      have hle : D.M (D.c m') ≤ D.M (D.c (m - 1)) := by
        rcases eq_or_lt_of_le (show m' ≤ m - 1 by omega) with e | e
        · rw [e]
        · exact (D.M_lt_M hn hN h1' e (by omega)).le
      have h2 := hx i hi
      rw [hmax, ← hm'] at h2
      simp only [r, show m - 1 ≠ 0 by omega, ite_false] at hlo
      omega
    -- `x_{≤ i}` lies in the subtree of `c_m` or later
    have hcases : D.c m <+: pre x i ∨ ∃ (d : List ℤ) (j j' : ℤ), j' < j ∧
        d ++ [j] <+: D.c m ∧ d ++ [j'] <+: pre x i := by
      rcases eq_or_lt_of_le hmm with e | e
      · exact .inl (by rw [← hm', e])
      · rcases D.dfs m m' h1 e hL' with h | h
        · exact .inl (hm' ▸ h.1)
        · exact .inr (hm' ▸ h)
    rcases hcases with h | ⟨d, j, j', hj, h, h'⟩
    · right
      have hki : (D.c m).length ≤ i := by simpa [length_pre x hi.le] using h.length_le
      have e : pre x (D.c m).length = D.c m := by
        rw [← take_pre x hki]; exact (List.prefix_iff_eq_take.mp h).symm
      refine ⟨e, hk, ?_⟩
      have h2 := hx _ hk
      rwa [e, ← hr] at h2
    · left
      obtain ⟨e1, e2⟩ := take_of_append_prefix h
      obtain ⟨e1', e2'⟩ := take_of_append_prefix h'
      have hdi : d.length < i := by
        have := h'.length_le
        rw [length_pre x hi.le] at this
        simpa using this
      have hdn : d.length < n := hdi.trans hi
      obtain ⟨hdk, e3⟩ := List.getElem?_eq_some_iff.mp e2
      rw [getElem?_pre x hdi hdn, Option.some_inj] at e2'
      rw [take_pre x hdi.le] at e1'
      refine ⟨d.length, hdk, hdn, by rw [e1, e1'], ?_, by rw [e3, e2']; exact hj⟩
      have h2 := hx _ hdn
      rw [e1'] at h2
      rw [e1]
      exact (abs_le.mp h2).1
  · -- `x ∈ H_m ⟹ x ∈ A`
    intro hx i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      -- `x_{≤ i}` is a node; let `m'` be its index
      obtain ⟨m', h1', hL', hm'⟩ := D.exists_index (isNode_pre x hi fun t ht htn => ih t ht htn)
      rcases lt_trichotomy m' m with hlt | rfl | hgt
      · -- `x_{≤ i}` is visited before `c_m`
        have hprec := D.dfs m' m h1' hlt hL
        rw [hm'] at hprec
        rcases hprec with ⟨hp, hne⟩ | ⟨d, j, j', hj, h, h'⟩
        · -- `c_m` is a proper descendant of `x_{≤ i}`
          have e : (D.c m).take i = pre x i := by
            have := List.prefix_iff_eq_take.mp hp
            rwa [length_pre x hi.le, eq_comm] at this
          have hik : i < (D.c m).length := by
            refine lt_of_le_of_ne (by simpa [length_pre x hi.le] using hp.length_le) fun h => hne ?_
            rw [← e, h, List.take_length]
          have hci := hc i hik
          rw [e] at hci
          rcases hx with ⟨i₀, hi₀, hn₀, e₀, hlow, hup⟩ | ⟨e₀, -, -⟩
          · rcases lt_trichotomy i i₀ with h | rfl | h
            · have h2 := congrArg (fun l : List ℤ => l[i]?) e₀
              simp only [getElem?_pre x h hi, List.getElem?_take, h, ite_true,
                List.getElem?_eq_getElem hik, Option.some_inj] at h2
              rwa [h2]
            · rw [e] at hlow
              exact abs_le.mpr ⟨hlow, hup.le.trans (abs_le.mp hci).2⟩
            · exfalso
              have h2 := congrArg (fun l : List ℤ => l[i₀]?) e
              simp only [getElem?_pre x h hn₀, List.getElem?_take, h, ite_true,
                List.getElem?_eq_getElem hi₀, Option.some_inj] at h2
              omega
          · have h2 := congrArg (fun l : List ℤ => l[i]?) e₀
            simp only [getElem?_pre x hik hi, List.getElem?_eq_getElem hik,
              Option.some_inj] at h2
            rwa [h2]
        · -- the first difference gives `x > c`, while `x ∈ H_m` requires `x < c` or no difference
          exfalso
          obtain ⟨e1, e2⟩ := take_of_append_prefix h
          obtain ⟨e1', e2'⟩ := take_of_append_prefix h'
          have hdi : d.length < i := by
            have := h.length_le
            rw [length_pre x hi.le] at this
            simpa using this
          have hdn : d.length < n := hdi.trans hi
          obtain ⟨hdk, e3⟩ := List.getElem?_eq_some_iff.mp e2'
          rw [getElem?_pre x hdi hdn, Option.some_inj] at e2
          rw [take_pre x hdi.le] at e1
          rcases hx with ⟨i₀, hi₀, hn₀, e₀, -, hup⟩ | ⟨e₀, -, -⟩
          · rcases lt_trichotomy d.length i₀ with h | rfl | h
            · have h2 := congrArg (fun l : List ℤ => l[d.length]?) e₀
              simp only [getElem?_pre x h hdn, List.getElem?_take, h, ite_true, e2',
                Option.some_inj] at h2
              omega
            · omega
            · have h2 := congrArg (fun l : List ℤ => l[i₀]?) (e1.trans e1'.symm)
              simp only [getElem?_pre x h hn₀, List.getElem?_take, h, ite_true,
                List.getElem?_eq_getElem hi₀, Option.some_inj] at h2
              omega
          · have h2 := congrArg (fun l : List ℤ => l[d.length]?) e₀
            simp only [getElem?_pre x hdk hdn, e2', Option.some_inj] at h2
            omega
      · -- `x_{≤ i} = c_m`
        have hki : (D.c m').length = i := by rw [hm', length_pre x hi.le]
        rcases hx with ⟨i₀, hi₀, hn₀, e₀, -, hup⟩ | ⟨-, hk', hle⟩
        · exfalso
          have h2 := congrArg (fun l : List ℤ => l[i₀]?) hm'
          simp only [getElem?_pre x (hki ▸ hi₀) hn₀, List.getElem?_eq_getElem hi₀,
            Option.some_inj] at h2
          omega
        · subst hki
          rwa [← hm', ← hr]
      · -- the index of `x_{≤ i}` is greater than `m`, so `M_{x_{≤ i}} ≥ R_m > |x|`
        have h2 := D.R_le_M hn hN h1 m' hgt hL'
        rw [hm'] at h2
        have h3 := abs_le_absMax x ⟨i, hi⟩
        omega

/-! ### Sanity-check lemmas: sentences of the paper that are NOT fields of `Construction` -/

/-- Sanity check: `Precedes` is Mathlib's lexicographic order on lists with the order of the
coordinates reversed (larger `j` earlier, a prefix before its extensions). -/
theorem precedes_iff_lex (a b : List ℤ) : Precedes a b ↔ List.Lex (fun i j => j < i) a b := by
  constructor
  · rintro (⟨⟨t, rfl⟩, hne⟩ | ⟨d, j, j', hj, ⟨s, rfl⟩, ⟨t, rfl⟩⟩)
    · have ht : t ≠ [] := fun h => hne (by simp [h])
      obtain ⟨u, v, rfl⟩ := List.exists_cons_of_ne_nil ht
      induction a with
      | nil => exact .nil
      | cons w a ih => exact .cons (ih (by simp))
    · simp only [List.append_assoc]
      induction d with
      | nil => exact .rel hj
      | cons w d ih => exact .cons ih
  · intro h
    induction h with
    | @nil u v => exact .inl ⟨List.nil_prefix, by simp⟩
    | @cons w a b _ ih =>
      rcases ih with ⟨h, hne⟩ | ⟨d, j, j', hj, h, h'⟩
      · exact .inl ⟨(List.prefix_cons_inj w).mpr h, by simpa using hne⟩
      · exact .inr ⟨w :: d, j, j', hj, (List.prefix_cons_inj w).mpr h,
          (List.prefix_cons_inj w).mpr h'⟩
    | @rel u a v b h => exact .inr ⟨[], u, v, h, by simp, by simp⟩

/-- Sanity check: `c_1 = ∅`. -/
theorem c_one : D.c 1 = [] := by
  obtain ⟨m, h1, hL, hm⟩ := D.exists_index IsNode.root
  rcases eq_or_lt_of_le h1 with rfl | h
  · exact hm
  · rcases D.dfs 1 m le_rfl h hL with ⟨hp, -⟩ | ⟨d, j, j', -, -, hp⟩
    · rw [hm] at hp; exact List.prefix_nil.mp hp
    · rw [hm] at hp; simpa using List.prefix_nil.mp hp

/-- Sanity check: `M_c ≥ N` for every node `c` (in the paper a condition imposed on `M_c`; here
it follows from (3.1)). -/
theorem N_le_M (hn : 1 ≤ n) (hN : 1 ≤ N) {a : List ℤ} (ha : IsNode n D.M a) : N ≤ D.M a := by
  obtain ⟨m, h1, hL, rfl⟩ := D.exists_index ha
  exact (D.N_le_and_lt_R hn hN m h1 hL).1

/-- Sanity check: `[-N,N]^n ∩ ℤ^n ⊂ A` (the sentence after (3.2)). -/
theorem mem_A_of_abs_le (hn : 1 ≤ n) (hN : 1 ≤ N) {x : Fin n → ℤ} (hx : ∀ i, |x i| ≤ (N : ℤ)) :
    x ∈ D.A := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have h := D.N_le_M hn hN (isNode_pre x hi fun t ht htn => ih t ht htn)
    have h2 := hx ⟨i, hi⟩
    omega

/-- Sanity check: `A ⊂ {|x| ≤ r_L}` (the sentence after (3.2)); in particular `A` is finite. -/
theorem absMax_le_of_mem_A (hn : 1 ≤ n) (hN : 1 ≤ N) {x : Fin n → ℤ} (hx : x ∈ D.A) :
    (absMax x : ℤ) ≤ D.r D.L := by
  obtain ⟨⟨i, hi⟩, hmax⟩ := exists_abs_eq_absMax hn x
  obtain ⟨m, h1, hL, hm⟩ := D.exists_index (isNode_pre x hi fun t _ ht => hx t ht)
  have h2 := hx i hi
  rw [hmax, ← hm] at h2
  have h3 : D.M (D.c m) ≤ D.M (D.c D.L) := by
    rcases eq_or_lt_of_le hL with e | e
    · rw [e]
    · exact (D.M_lt_M hn hN h1 e le_rfl).le
  simp only [r, show D.L ≠ 0 by omega, ite_false]
  omega

private lemma isNode_one_iff {M : List ℤ → ℕ} {a : List ℤ} : IsNode 1 M a ↔ a = [] := by
  constructor
  · rintro (_ | ⟨_, h, _⟩)
    · rfl
    · omega
  · rintro rfl
    exact .root

/-- Consistency check for `n = 1`: the only node is the root, `r_1 = N`. This is NOT part B,
which requires the construction for all `n`. -/
def ofOne (N : ℕ) : Construction 1 N where
  M := fun _ => N
  L := 1
  c := fun _ => []
  R := fun _ => 2 * (16 * 1 * N * (2 * N + 1))
  enum := by
    refine ⟨fun _ _ => isNode_one_iff.mpr rfl, fun a ha b hb _ => ?_, fun a ha => ?_⟩
    · have h1 := ha.1; have h2 := ha.2; have h3 := hb.1; have h4 := hb.2
      omega
    · exact ⟨1, ⟨le_rfl, le_rfl⟩, (isNode_one_iff.mp ha).symm⟩
  dfs := fun m m' h1 h hL => by omega
  r_one := rfl
  R_ge := fun m h1 hL => by
    obtain rfl : m = 1 := by omega
    simp
  r_succ := fun m h1 hL => by omega

/-! ### Part B: existence of the construction

In the paper the numbers `r_m, R_m` are chosen successively, and (3.1) admits any `R_m`
satisfying the inequality. Here we take EQUALITY in (3.1): `R_m = 2^m · 16 n r_m (2 r_m + 1)^n`.
Then `r_m` depends only on `m` (and `n, N`), not on the shape of the tree: it is the sequence
`scale n N m`. We build the tree as a finite list of nodes in depth-first order; the node with
index `m` receives `M_c = scale n N m`. -/

/-- The right-hand side of the inequality in (3.1) for the index `m` and `r_m = r`. -/
def nextScale (n m r : ℕ) : ℕ := 2 ^ m * (16 * n * r * (2 * r + 1) ^ n)

/-- The sequence `r_1 = N`, `r_{m+1} = 2^m · 16 n r_m (2 r_m + 1)^n` (the value for `m = 0` is
irrelevant). -/
def scale (n N : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => N
  | m + 2 => nextScale n (m + 1) (scale n N (m + 1))

private lemma scale_succ (n N : ℕ) {m : ℕ} (h : 1 ≤ m) :
    scale n N (m + 1) = nextScale n m (scale n N m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rfl

/-- `Sub M d c a`: `a` lies in the subtree of `c`, at most `d` levels below. -/
private def Sub (M : List ℤ → ℕ) : ℕ → List ℤ → List ℤ → Prop
  | 0, c, a => a = c
  | d + 1, c, a => a = c ∨ ∃ j : ℤ, |j| ≤ (M c : ℤ) ∧ Sub M d (c ++ [j]) a

lemma Sub.refl (M : List ℤ → ℕ) (d : ℕ) (c : List ℤ) : Sub M d c c := by
  cases d with
  | zero => rfl
  | succ d => exact .inl rfl

private lemma Sub.isNode {M : List ℤ → ℕ} {n : ℕ} : ∀ {d : ℕ} {c a : List ℤ}, IsNode n M c →
    c.length + d < n → Sub M d c a → IsNode n M a
  | 0, _, _, hc, _, h => by
    have h : _ = _ := h
    exact h ▸ hc
  | d + 1, c, a, hc, hd, h => by
    rcases h with rfl | ⟨j, hj, h⟩
    · exact hc
    · have hl : (c ++ [j]).length + d < n := by
        simp only [List.length_append, List.length_singleton]
        omega
      exact Sub.isNode (.child hc (by omega) hj) hl h

private lemma Sub.snoc {M : List ℤ → ℕ} {j : ℤ} : ∀ {d : ℕ} {c a : List ℤ}, Sub M d c a →
    a.length < c.length + d → |j| ≤ (M a : ℤ) → Sub M d c (a ++ [j])
  | 0, c, a, h, hl, _ => by
    have h : a = c := h
    subst h
    omega
  | d + 1, c, a, h, hl, hj => by
    rcases h with rfl | ⟨i, hi, h⟩
    · exact .inr ⟨j, hj, Sub.refl M d _⟩
    · refine .inr ⟨i, hi, Sub.snoc h ?_ hj⟩
      simp only [List.length_append, List.length_singleton]
      omega

/-- The nodes are exactly the elements of the subtree of the root of depth `n - 1`. -/
private lemma isNode_iff_sub {M : List ℤ → ℕ} {n : ℕ} (hn : 1 ≤ n) (a : List ℤ) :
    IsNode n M a ↔ Sub M (n - 1) [] a := by
  constructor
  · intro h
    induction h with
    | root => exact Sub.refl _ _ _
    | child _ hl hj ih => exact ih.snoc (by simp only [List.length_nil]; omega) hj
  · exact Sub.isNode .root (by simp only [List.length_nil]; omega)

private lemma Precedes.irrefl (a : List ℤ) : ¬ Precedes a a := by
  rintro (⟨-, h⟩ | ⟨d, j, j', hj, h, h'⟩)
  · exact h rfl
  · have e := (take_of_append_prefix h).2.symm.trans (take_of_append_prefix h').2
    rw [Option.some_inj] at e
    omega

/-- The list `T` starts at the index `m`: its `i`-th element has `M = ρ (m + i)`. -/
private def Agrees (ρ : ℕ → ℕ) (M : List ℤ → ℕ) (m : ℕ) (T : List (List ℤ)) : Prop :=
  ∀ (i : ℕ) (h : i < T.length), M T[i] = ρ (m + i)

private lemma Agrees.append {ρ : ℕ → ℕ} {M : List ℤ → ℕ} {m : ℕ} {S T : List (List ℤ)}
    (h : Agrees ρ M m (S ++ T)) : Agrees ρ M m S ∧ Agrees ρ M (m + S.length) T := by
  constructor
  · intro i hi
    have h2 := h i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at h2
  · intro i hi
    have h2 := h (S.length + i) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at h2
    simpa [add_assoc] using h2

/-- Children visited in the order of the decreasing list `js`: the concatenation of the lists for
their subtrees. -/
private lemma exists_children (ρ : ℕ → ℕ) (d : ℕ) (c : List ℤ)
    (ih : ∀ (c : List ℤ) (m : ℕ), ∃ T : List (List ℤ), T.Pairwise Precedes ∧
      (∀ a ∈ T, c <+: a) ∧ ∀ M, Agrees ρ M m T → ∀ a, a ∈ T ↔ Sub M d c a) :
    ∀ (js : List ℤ), js.Pairwise (fun i j => j < i) → ∀ m : ℕ, ∃ T : List (List ℤ),
      T.Pairwise Precedes ∧ (∀ a ∈ T, ∃ j ∈ js, c ++ [j] <+: a) ∧
      ∀ M, Agrees ρ M m T → ∀ a, a ∈ T ↔ ∃ j ∈ js, Sub M d (c ++ [j]) a
  | [], _, m => ⟨[], .nil, by simp, by simp⟩
  | j :: js, hjs, m => by
    obtain ⟨hj, hjs⟩ := List.pairwise_cons.mp hjs
    obtain ⟨S, hS1, hS2, hS3⟩ := ih (c ++ [j]) m
    obtain ⟨T, hT1, hT2, hT3⟩ := exists_children ρ d c ih js hjs (m + S.length)
    refine ⟨S ++ T, List.pairwise_append.mpr ⟨hS1, hT1, fun a ha b hb => ?_⟩, fun a ha => ?_,
      fun M hM a => ?_⟩
    · obtain ⟨j', hj', hb'⟩ := hT2 b hb
      exact .inr ⟨c, j, j', hj j' hj', hS2 a ha, hb'⟩
    · rcases List.mem_append.mp ha with ha | ha
      · exact ⟨j, List.mem_cons_self, hS2 a ha⟩
      · obtain ⟨j', hj', h⟩ := hT2 a ha
        exact ⟨j', List.mem_cons_of_mem _ hj', h⟩
    · obtain ⟨hMS, hMT⟩ := hM.append
      rw [List.mem_append, hS3 M hMS a, hT3 M hMT a]
      simp only [List.mem_cons, exists_eq_or_imp]

/-- The integers `j` with `|j| ≤ s` in decreasing order, from `s` to `-s`. -/
private def descending (s : ℕ) : List ℤ :=
  (List.range (2 * s + 1)).map fun k : ℕ => (s : ℤ) - (k : ℤ)

private lemma mem_descending {s : ℕ} {j : ℤ} : j ∈ descending s ↔ |j| ≤ (s : ℤ) := by
  simp only [descending, List.mem_map, List.mem_range, abs_le]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro h
    exact ⟨((s : ℤ) - j).toNat, by omega, by omega⟩

private lemma pairwise_descending (s : ℕ) : (descending s).Pairwise (fun i j => j < i) := by
  rw [descending, List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => by omega

/-- The subtree of the node `c` with index `m` and remaining depth `d` as a list in depth-first
order, with `M_{c_m} = ρ m`. -/
private lemma exists_subtree (ρ : ℕ → ℕ) : ∀ (d : ℕ) (c : List ℤ) (m : ℕ),
    ∃ T : List (List ℤ), T.Pairwise Precedes ∧ (∀ a ∈ T, c <+: a) ∧
      ∀ M, Agrees ρ M m T → ∀ a, a ∈ T ↔ Sub M d c a
  | 0, c, m => ⟨[c], List.pairwise_singleton _ _, by simp, fun M _ a => by simp [Sub]⟩
  | d + 1, c, m => by
    obtain ⟨T, hT1, hT2, hT3⟩ := exists_children ρ d c (exists_subtree ρ d) (descending (ρ m))
      (pairwise_descending _) (m + 1)
    refine ⟨[c] ++ T, List.pairwise_append.mpr ⟨List.pairwise_singleton _ _, hT1, ?_⟩, ?_, ?_⟩
    · intro a ha b hb
      obtain rfl := List.mem_singleton.mp ha
      obtain ⟨j, -, hp⟩ := hT2 b hb
      refine .inl ⟨(List.prefix_append _ _).trans hp, ?_⟩
      rintro rfl
      have := hp.length_le
      simp at this
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · rw [List.mem_singleton.mp ha]
      · obtain ⟨j, -, hp⟩ := hT2 a ha
        exact (List.prefix_append _ _).trans hp
    · intro M hM a
      obtain ⟨hMc, hMT⟩ := hM.append
      have h0 : M c = ρ m := by simpa using hMc 0 (by simp)
      rw [List.mem_append, List.mem_singleton, hT3 M hMT a]
      simp only [mem_descending, Sub, h0]

/-- **Existence of the construction of Section 3** (part B): for all `n ≥ 1` and `N` there exist
data `Construction n N`. (The assumption `N ≥ 1` of the paper is not needed here.) In the proof
`R_m = 2^m · 16 n r_m (2 r_m + 1)^n`. -/
theorem exists_construction {n : ℕ} (hn : 1 ≤ n) (N : ℕ) : Nonempty (Construction n N) := by
  classical
  obtain ⟨T, hT, -, hmem⟩ := exists_subtree (scale n N) (n - 1) [] 1
  have hnd : T.Nodup := hT.imp fun {a b} h => by
    rintro rfl
    exact Precedes.irrefl a h
  let M : List ℤ → ℕ := fun a => scale n N (1 + T.idxOf a)
  have hM : Agrees (scale n N) M 1 T := fun i hi => by
    simp only [M, hnd.idxOf_getElem i hi]
  have hnode : ∀ a, a ∈ T ↔ IsNode n M a := fun a => by rw [hmem M hM a, isNode_iff_sub hn]
  let c : ℕ → List ℤ := fun m => T.getD (m - 1) []
  have hc : ∀ m (_ : 1 ≤ m) (h : m ≤ T.length), c m = T[m - 1] := fun m h1 h => by
    simp only [c]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hMc : ∀ m, 1 ≤ m → m ≤ T.length → M (c m) = scale n N m := fun m h1 h => by
    rw [hc m h1 h, hM (m - 1) (by omega)]
    congr 1
    omega
  have hL : 1 ≤ T.length := List.length_pos_of_mem ((hnode []).mpr .root)
  exact ⟨{
    M := M
    L := T.length
    c := c
    R := fun m => nextScale n m (scale n N m)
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
      exact le_rfl
    r_succ := fun m h1 h => by
      rw [hMc (m + 1) (by omega) h, scale_succ n N h1] }⟩

/-- `A` is finite ("in particular `A` is finite", after (3.2)). -/
theorem finite_A {n N : ℕ} (D : Construction n N) (hn : 1 ≤ n) (hN : 1 ≤ N) : D.A.Finite := by
  refine (Set.Finite.pi' fun _ : Fin n => Set.finite_Icc (-D.r D.L) (D.r D.L)).subset
    fun x hx i => ?_
  exact abs_le.mp ((abs_le_absMax x i).trans (D.absMax_le_of_mem_A hn hN hx))

/-- **Section 3, unconditional version.** For all `n, N ≥ 1` there is a construction for which:
* Lemma 3.2 holds for all `1 ≤ m ≤ L`;
* `A` is finite;
* `[-N,N]^n ∩ ℤ^n ⊂ A`. -/
theorem exists_construction_spec {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∃ D : Construction n N,
      (∀ m, 1 ≤ m → m ≤ D.L → ∀ x : Fin n → ℤ, D.r (m - 1) < (absMax x : ℤ) →
        absMax x < D.R m → (x ∈ D.A ↔ x ∈ D.H m)) ∧
      D.A.Finite ∧
      ∀ x : Fin n → ℤ, (∀ i, |x i| ≤ (N : ℤ)) → x ∈ D.A := by
  obtain ⟨D⟩ := exists_construction hn N
  exact ⟨D, fun m h1 hL x hlo hhi => D.mem_A_iff_mem_H hn hN h1 hL x hlo hhi,
    D.finite_A hn hN, fun x hx => D.mem_A_of_abs_le hn hN hx⟩

end Construction

end Tree

end CharacterBasis
