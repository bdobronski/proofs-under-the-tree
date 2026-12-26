import CharacterBasis.Basis

/-!
# Enumeration by blocks and the passage to a basis

This module was written by OpenAI Codex. The other modules of this project were written by Claude
(Anthropic).

It contains the part of Section 6 of the paper on the enumeration and on the basis, in an abstract
form. Given an increasing sequence of finite sets `F k` and an injective ranking on every difference
`F (k+1) \ F k`, the elements are listed block by block (`enumerate`). The ranking of a block may be
unrelated to the rankings of the earlier ones. This part involves neither `p` nor a normed space.
The analytic part takes the bounds for full blocks and for cuts as hypotheses.

The main proof uses `enumerate` and `basis_of_bound`. The lemmas `cut_bound`, `prefix_bound` and
`common_order` are a variant for operators on a Banach space and are not used in it.
-/

open Filter Topology
noncomputable section
namespace CharacterBasisGroups

variable {ι : Type*} [DecidableEq ι]

/-- Every initial segment of the enumeration `e` consists of a set `F k` and an initial segment of
the next block. The ranking matters only on the new part of each set. -/
def Prefixes (F : ℕ → Finset ι) (rank : ℕ → ι → ℕ) (e : ℕ ≃ ι) : Prop :=
  ∀ l, ∃ k, e l ∈ F (k+1) \ F k ∧
    (Finset.range (l+1)).map e.toEmbedding =
      F k ∪ (F (k+1) \ F k).filter (fun x => rank k x ≤ rank k (e l))

/-- A block enumeration exists for every increasing exhaustion by finite sets, starting from the
empty set, with injective rankings of the blocks. -/
theorem enumerate [Infinite ι] (F : ℕ → Finset ι) (rank : ℕ → ι → ℕ)
    (h0 : F 0 = ∅) (hmono : ∀ k, F k ⊆ F (k+1))
    (hcov : ∀ x, ∃ k, x ∈ F k)
    (hr : ∀ k, Set.InjOn (rank k) ↑(F (k+1) \ F k)) :
    ∃ e, Prefixes F rank e := by
  classical
  have hm : ∀ {i j : ℕ}, i ≤ j → F i ⊆ F j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ j _ ih => exact ih.trans (hmono j)
  let b := fun x => Nat.find (hcov x)
  have hb (x : ι) : x ∈ F (b x) := Nat.find_spec (hcov x)
  have hpos (x : ι) : 0 < b x := by
    by_contra! h
    have := hm h (hb x)
    simp [h0] at this
  let k := fun x => b x - 1
  have hk (x : ι) : x ∈ F (k x + 1) \ F (k x) := by
    have hp := hpos x
    refine Finset.mem_sdiff.mpr ⟨?_, fun hx => ?_⟩
    · simpa only [k, Nat.sub_add_cancel hp] using hb x
    · have h : b x ≤ k x := Nat.find_min' (hcov x) hx
      unfold k at h
      omega
  have idx (x : ι) (j : ℕ) (hx : x ∈ F (j+1) \ F j) : k x = j := by
    obtain ⟨ha,hb'⟩ := Finset.mem_sdiff.mp hx
    have h : b x ≤ j+1 := Nat.find_min' (hcov x) ha
    have h' : ¬ b x ≤ j := fun hle => hb' (hm hle (hb x))
    unfold k
    omega
  let key : ι → ℕ ×ₗ ℕ := fun x => toLex (k x, rank (k x) x)
  have hi : Function.Injective key := by
    intro x y he
    have heq : (k x, rank (k x) x) = (k y, rank (k y) y) := toLex.injective he
    obtain ⟨h1,h2⟩ := Prod.mk.inj heq
    rw [h1] at h2
    exact hr (k y) (h1 ▸ hk x) (hk y) h2
  obtain ⟨e, he⟩ := CharacterBasis.exists_block_enumeration key hi F h0 hmono hcov
  refine ⟨e, fun l => ?_⟩
  obtain ⟨j,hj,hpref⟩ := he l
  refine ⟨j,hj,hpref.trans ?_⟩
  congr 1
  refine Finset.filter_congr fun x hx => ?_
  simp [key, Prod.Lex.toLex_le_toLex, idx x j hx, idx (e l) j hj]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The projection given by vectors `v` and coordinate functionals `c`. -/
def proj (v : ι → E) (c : ι → E →L[ℂ] ℂ) (A : Finset ι) : E →L[ℂ] E :=
  ∑ i ∈ A, (c i).smulRight (v i)

omit [DecidableEq ι] in
theorem proj_apply (v : ι → E) (c : ι → E →L[ℂ] ℂ) (A : Finset ι) (f : E) :
    proj v c A f = ∑ i ∈ A, c i f • v i := by simp [proj]

omit [DecidableEq ι] in
/-- It is enough to have an operator `Q` which makes the cut on a single block. Nothing is assumed
about the values of `Q` on the vectors outside this block. -/
theorem cut_bound (v : ι → E) (c : ι → E →L[ℂ] ℂ)
    (A : Finset ι) (r : ι → ℕ) (a : ι) (Q : E →L[ℂ] E)
    {s : ℝ} (hs : ‖Q‖ ≤ s)
    (hQ : ∀ i ∈ A, Q (v i) = if r i ≤ r a then v i else 0) :
    ‖proj v c (A.filter fun i => r i ≤ r a)‖ ≤ s * ‖proj v c A‖ := by
  have he : proj v c (A.filter fun i => r i ≤ r a) = Q ∘L proj v c A := by
    refine ContinuousLinearMap.ext fun f => ?_
    rw [ContinuousLinearMap.comp_apply, proj_apply, proj_apply, Finset.sum_filter, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, hQ i hi]
    split <;> simp
  rw [he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

/-- A cut costs at most `s` times the norm of the difference of two consecutive full projections; no
losses accumulate. -/
theorem prefix_bound {F : ℕ → Finset ι} {rank : ℕ → ι → ℕ} {e : ℕ ≃ ι}
    (hen : Prefixes F rank e) (hmono : ∀ k, F k ⊆ F (k+1))
    (v : ι → E) (c : ι → E →L[ℂ] ℂ) {C s : ℝ} (hs : 0 ≤ s)
    (hF : ∀ k, ‖proj v c (F k)‖ ≤ C)
    (hcut : ∀ k, ∀ a ∈ F (k+1) \ F k,
      ‖proj v c ((F (k+1) \ F k).filter fun x => rank k x ≤ rank k a)‖ ≤
        s * ‖proj v c (F (k+1) \ F k)‖) (j : ℕ) :
    ‖proj v c ((Finset.range j).map e.toEmbedding)‖ ≤ C * (1 + 2*s) := by
  have hC := (norm_nonneg _).trans (hF 0)
  cases j with
  | zero => simp [proj]; positivity
  | succ l =>
    obtain ⟨k,ha,hpre⟩ := hen l
    let B := (F (k+1) \ F k).filter fun x => rank k x ≤ rank k (e l)
    have hd : Disjoint (F k) B := Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 hx
    have hsum : proj v c (F k ∪ B) = proj v c (F k) + proj v c B :=
      Finset.sum_union hd
    have hsub : proj v c (F (k+1) \ F k) = proj v c (F (k+1)) - proj v c (F k) :=
      eq_sub_iff_add_eq.mpr (Finset.sum_sdiff (hmono k))
    have hnorm : ‖proj v c (F (k+1) \ F k)‖ ≤ C + C := by
      rw [hsub]
      exact (norm_sub_le _ _).trans (add_le_add (hF _) (hF _))
    rw [hpre, hsum]
    exact (norm_add_le _ _).trans ((add_le_add (hF k)
      ((hcut k _ ha).trans (mul_le_mul_of_nonneg_left hnorm hs))).trans (le_of_eq (by ring)))

/-- If the vectors `v` span a dense subspace and are biorthogonal to `c`, then uniformly bounded
partial sums give a Schauder basis with these vectors and functionals. -/
theorem basis_of_bound (v : ι → E) (c : ι → E →L[ℂ] ℂ)
    (hc : ∀ i j, c i (v j) = if i = j then 1 else 0)
    (hd : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤)
    (e : ℕ ≃ ι) {K : ℝ} (hb : ∀ j, ‖proj v c ((Finset.range j).map e.toEmbedding)‖ ≤ K) :
    ∃ b : SchauderBasis ℂ E, b.basis = (fun j => v (e j)) ∧ b.coord = (fun j => c (e j)) := by
  let S := fun j => proj v c ((Finset.range j).map e.toEmbedding)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb 0)
  have hpoly : ∀ g ∈ Submodule.span ℂ (Set.range v), ∀ᶠ j in atTop, S j g = g := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,rfl⟩ := hx
      filter_upwards [eventually_gt_atTop (e.symm y)] with j hj
      simp [S, proj_apply, hc, ite_smul, hj]
    | zero => simp
    | add x y _ _ hx hy =>
      filter_upwards [hx, hy] with j h1 h2
      rw [map_add, h1, h2]
    | smul a x _ hx =>
      filter_upwards [hx] with j h1
      rw [map_smul, h1]
  refine ⟨⟨fun j => v (e j), fun j => c (e j), ?_, ?_⟩, rfl, rfl⟩
  · intro i j
    simp [hc, Pi.single_apply]
  · intro f
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    change Tendsto (fun m => ∑ j ∈ Finset.range m, c (e j) f • v (e j)) atTop (𝓝 f)
    suffices h : Tendsto (fun j => S j f) atTop (𝓝 f) by
      simpa only [S, proj_apply, Finset.sum_map, Equiv.coe_toEmbedding] using h
    have hf : f ∈ closure (Submodule.span ℂ (Set.range v) : Set E) :=
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr hd) f
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / (K + 1)) (by positivity)
    filter_upwards [hpoly g hg] with j hj
    rw [dist_eq_norm] at hfg ⊢
    have h1 : ‖S j (f-g)‖ ≤ K * ‖f-g‖ := (S j).le_of_opNorm_le (hb j) _
    have h2 := (lt_div_iff₀ (by positivity : 0 < K + 1)).mp hfg
    have heq : S j f - f = S j (f-g) - (f-g) := by
      rw [map_sub, hj]
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans_lt (by linarith)

universe uE

/-- One enumeration, chosen before the space and the constants. It can be used for every `L^p` with
the same sets `F k` and the same rankings. -/
theorem common_order [Infinite ι] (F : ℕ → Finset ι) (rank : ℕ → ι → ℕ)
    (h0 : F 0 = ∅) (hmono : ∀ k, F k ⊆ F (k+1))
    (hcov : ∀ x, ∃ k, x ∈ F k)
    (hr : ∀ k, Set.InjOn (rank k) ↑(F (k+1) \ F k)) :
    ∃ e : ℕ ≃ ι, ∀ (X : Type uE) [NormedAddCommGroup X] [NormedSpace ℂ X]
      (v : ι → X) (c : ι → X →L[ℂ] ℂ) (C s : ℝ), 0 ≤ s →
      (∀ i j, c i (v j) = if i = j then 1 else 0) →
      (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ →
      (∀ k, ‖proj v c (F k)‖ ≤ C) →
      (∀ k, ∀ a ∈ F (k+1) \ F k,
        ‖proj v c ((F (k+1) \ F k).filter fun x => rank k x ≤ rank k a)‖ ≤
          s * ‖proj v c (F (k+1) \ F k)‖) →
      (∀ j, ‖proj v c ((Finset.range j).map e.toEmbedding)‖ ≤ C * (1 + 2*s)) ∧
        ∃ b : SchauderBasis ℂ X, b.basis = (fun j => v (e j)) ∧ b.coord = (fun j => c (e j)) := by
  obtain ⟨e, he⟩ := enumerate F rank h0 hmono hcov hr
  refine ⟨e, ?_⟩
  intro X _ _ v c C s hs hc hd hF hcut
  have h := prefix_bound he hmono v c hs hF hcut
  exact ⟨h, basis_of_bound v c hc hd e h⟩

end CharacterBasisGroups
