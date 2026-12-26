import VariationCompactGroups.CompactVariation.Interface

/-!
# The Hardy–Littlewood maximal function on `ℤ/m`

Paper: `variation-compact-groups.tex`, Part I, §1:
`B(u, ρ) = {v : |u - v| ≤ ρ}`, `M_s a(u) = sup_{ρ ≥ 0} ⟨|a|^s⟩^{1/s}_{B(u,ρ)}` (average with
respect to counting measure), and the fact from (Z4) "boundedness of the Hardy–Littlewood maximal
function on `ℤ/m` with a constant independent of `m`", PROVED here.

* `kula u ρ`: the ball `B(u, ρ)`; `card_kula_le`: doubling with a constant independent of `m`;
* `maks g u`: the maximum of the averages of `g` over balls; `Ms s f u = (maks ‖f‖^s u)^{1/s}`;
* `pokrycie`: greedy choice of a disjoint subfamily (any family with a rank);
* `mocny_typ`: weak type `(1,1)` and boundedness on `L^∞` give strong type `t > 1` (finite `X`);
* `HL`: `∑_u (M_s f u)^q ≤ C ∑_u ‖f u‖^q` for `0 < s < q`, `C` depends only on `s, q`.
-/

open MeasureTheory Finset
open scoped ENNReal

noncomputable section

namespace CompactVariation

/-! ## Distance from zero -/

section Abs

variable {m : ℕ} [NeZero m]

private theorem absZ_intCast_le (k : ℤ) : absZ (k : ZMod m) ≤ k.natAbs :=
  ZMod.natAbs_min_of_le_div_two m _ k (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

omit [NeZero m] in
private theorem absZ_zero : absZ (0 : ZMod m) = 0 := by simp [absZ]

omit [NeZero m] in
private theorem absZ_add_le (a b : ZMod m) : absZ (a + b) ≤ absZ a + absZ b :=
  (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

private theorem absZ_neg (t : ZMod m) : absZ (-t) = absZ t := by
  have h : ∀ t : ZMod m, absZ (-t) ≤ absZ t := by
    intro t
    have e : -t = ((-t.valMinAbs : ℤ) : ZMod m) := by rw [Int.cast_neg, ZMod.coe_valMinAbs]
    rw [e]
    refine (absZ_intCast_le _).trans (le_of_eq ?_)
    rw [Int.natAbs_neg]
    rfl
  refine le_antisymm (h t) ?_
  simpa using h (-t)

private theorem absZ_sub_comm (u v : ZMod m) : absZ (u - v) = absZ (v - u) := by
  rw [← neg_sub, absZ_neg]

private theorem absZ_le_half (t : ZMod m) : absZ t ≤ m / 2 := ZMod.natAbs_valMinAbs_le t

/-! ## Balls -/

/-- The ball `B(u, ρ) = {v : |u - v| ≤ ρ}` in `ℤ/m`. -/
def kula (u : ZMod m) (ρ : ℝ) : Finset (ZMod m) :=
  Finset.univ.filter fun v => (absZ (u - v) : ℝ) ≤ ρ

theorem mem_kula {u v : ZMod m} {ρ : ℝ} : v ∈ kula u ρ ↔ (absZ (u - v) : ℝ) ≤ ρ := by
  simp [kula]

theorem self_mem_kula (u : ZMod m) {ρ : ℝ} (hρ : 0 ≤ ρ) : u ∈ kula u ρ := by
  rw [mem_kula, sub_self, absZ_zero, Nat.cast_zero]
  exact hρ

theorem kula_nonempty (u : ZMod m) {ρ : ℝ} (hρ : 0 ≤ ρ) : (kula u ρ).Nonempty :=
  ⟨u, self_mem_kula u hρ⟩

theorem card_kula_pos (u : ZMod m) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < (kula u ρ).card :=
  Finset.card_pos.2 (kula_nonempty u hρ)

theorem kula_mono (u : ZMod m) {ρ σ : ℝ} (h : ρ ≤ σ) : kula u ρ ⊆ kula u σ := fun _ hv =>
  mem_kula.2 ((mem_kula.1 hv).trans h)

theorem kula_floor (u : ZMod m) {ρ : ℝ} (hρ : 0 ≤ ρ) : kula u ρ = kula u (⌊ρ⌋₊ : ℕ) := by
  ext v
  rw [mem_kula, mem_kula, Nat.cast_le, Nat.le_floor_iff hρ]

theorem kula_eq_univ (u : ZMod m) {ρ : ℝ} (h : ((m / 2 : ℕ) : ℝ) ≤ ρ) :
    kula u ρ = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => mem_kula.2 ((Nat.cast_le.2 (absZ_le_half _)).trans h)

/-- The cardinality of a ball does not depend on its centre. -/
theorem card_kula_eq (u v : ZMod m) (ρ : ℝ) : (kula u ρ).card = (kula v ρ).card := by
  refine Finset.card_equiv (Equiv.addRight (v - u)) fun w => ?_
  rw [mem_kula, mem_kula, Equiv.coe_addRight, show v - (w + (v - u)) = u - w by ring]

/-- **Doubling**: `|B(u, σ)| ≤ (2k+1) |B(v, ρ)|` when `σ ≤ k ρ`. -/
theorem card_kula_le (u v : ZMod m) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) (hσ : σ ≤ k * ρ) :
    (kula u σ).card ≤ (2 * k + 1) * (kula v ρ).card := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊ρ⌋₊ := ⟨_, rfl⟩
  have hnρ : (n : ℝ) ≤ ρ := hn ▸ Nat.floor_le hρ
  have hρn : ρ < (n : ℝ) + 1 := hn ▸ Nat.lt_floor_add_one ρ
  have hsub : kula u σ ⊆ (Finset.Icc (-(k : ℤ)) k).biUnion fun j =>
      kula (u - ((j * (2 * n + 1) : ℤ) : ZMod m)) ρ := by
    intro w hw
    rw [mem_kula] at hw
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (u - w).valMinAbs := ⟨_, rfl⟩
    have htw : (t : ZMod m) = u - w := by rw [ht, ZMod.coe_valMinAbs]
    have hta : t.natAbs ≤ k * (n + 1) := by
      have h1 : (t.natAbs : ℝ) ≤ ((k * (n + 1) : ℕ) : ℝ) := by
        push_cast
        have h2 : (t.natAbs : ℝ) ≤ σ := by
          rw [ht]
          exact hw
        have h3 : (k : ℝ) * ρ ≤ k * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hρn.le (Nat.cast_nonneg k)
        linarith
      exact_mod_cast h1
    have h1 : t ≤ (k : ℤ) * n + k := by
      have : (t.natAbs : ℤ) ≤ (k : ℤ) * (n + 1) := by exact_mod_cast hta
      rw [mul_add, mul_one] at this
      omega
    have h2 : -((k : ℤ) * n + k) ≤ t := by
      have : (t.natAbs : ℤ) ≤ (k : ℤ) * (n + 1) := by exact_mod_cast hta
      rw [mul_add, mul_one] at this
      omega
    have hd : (0 : ℤ) < 2 * n + 1 := by positivity
    have hkn : (0 : ℤ) ≤ (k : ℤ) * n := by positivity
    obtain ⟨j, hj⟩ : ∃ j : ℤ, j = (t + n) / (2 * n + 1) := ⟨_, rfl⟩
    have hmod := Int.mul_ediv_add_emod (t + n) (2 * n + 1)
    have hm1 := Int.emod_nonneg (t + n) hd.ne'
    have hm2 := Int.emod_lt_of_pos (t + n) hd
    rw [← hj] at hmod
    have hjl : -(k : ℤ) ≤ j := by
      rw [hj, Int.le_ediv_iff_mul_le hd]
      have e : -(k : ℤ) * (2 * n + 1) = -(2 * ((k : ℤ) * n) + k) := by ring
      omega
    have hju : j ≤ k := by
      have : j < (k : ℤ) + 1 := by
        rw [hj, Int.ediv_lt_iff_lt_mul hd]
        have e : ((k : ℤ) + 1) * (2 * n + 1) = 2 * ((k : ℤ) * n) + k + 2 * n + 1 := by ring
        omega
      omega
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨hjl, hju⟩, mem_kula.2 ?_⟩
    have e : u - ((j * (2 * n + 1) : ℤ) : ZMod m) - w =
        ((t - j * (2 * n + 1) : ℤ) : ZMod m) := by
      rw [Int.cast_sub t, htw]
      ring
    rw [e]
    refine le_trans (Nat.cast_le.2 ((absZ_intCast_le _).trans ?_)) hnρ
    have e2 : j * (2 * n + 1) = (2 * n + 1) * j := by ring
    omega
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
  rw [Finset.sum_congr rfl fun j _ => card_kula_eq _ v ρ, Finset.sum_const, Int.card_Icc,
    smul_eq_mul]
  congr 1
  omega

/-! ## Averages and the maximal function -/

/-- The average of `g` over the set `S` (counting measure); equal to `0` for `S = ∅`. -/
def srednia (g : ZMod m → ℝ) (S : Finset (ZMod m)) : ℝ := (S.card : ℝ)⁻¹ * ∑ v ∈ S, g v

omit [NeZero m] in
theorem srednia_nonneg {g : ZMod m → ℝ} (hg : ∀ v, 0 ≤ g v) (S : Finset (ZMod m)) : 0 ≤ srednia g S :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hg v)

omit [NeZero m] in
theorem srednia_mono {g h : ZMod m → ℝ} (hgh : ∀ v, g v ≤ h v) (S : Finset (ZMod m)) :
    srednia g S ≤ srednia h S :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hgh v) (by positivity)

theorem srednia_const_kula (c : ℝ) (u : ZMod m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    srednia (fun _ => c) (kula u ρ) = c := by
  have h : ((kula u ρ).card : ℝ) ≠ 0 := by exact_mod_cast (card_kula_pos u hρ).ne'
  rw [srednia, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ h]

/-- The maximum of the averages of `g` over balls centred at `u`. -/
def maks (g : ZMod m → ℝ) (u : ZMod m) : ℝ :=
  (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun n : ℕ => srednia g (kula u n)

theorem srednia_le_maks (g : ZMod m → ℝ) (u : ZMod m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    srednia g (kula u ρ) ≤ maks g u := by
  have e : kula u ρ = kula u ((min ⌊ρ⌋₊ m : ℕ) : ℝ) := by
    rw [kula_floor u hρ]
    rcases le_total ⌊ρ⌋₊ m with h | h
    · rw [min_eq_left h]
    · have h2 : m / 2 ≤ m := Nat.div_le_self m 2
      rw [min_eq_right h, kula_eq_univ u (ρ := (⌊ρ⌋₊ : ℕ)) (Nat.cast_le.2 (h2.trans h)),
        kula_eq_univ u (ρ := (m : ℕ)) (Nat.cast_le.2 h2)]
  rw [e]
  exact Finset.le_sup' (fun n : ℕ => srednia g (kula u n))
    (Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _)))

theorem maks_le {g : ZMod m → ℝ} {u : ZMod m} {B : ℝ} (h : ∀ n : ℕ, srednia g (kula u n) ≤ B) :
    maks g u ≤ B := Finset.sup'_le _ _ fun n _ => h n

theorem maks_nonneg {g : ZMod m → ℝ} (hg : ∀ v, 0 ≤ g v) (u : ZMod m) : 0 ≤ maks g u :=
  (srednia_nonneg hg _).trans (srednia_le_maks g u le_rfl)

theorem maks_add_le (g h : ZMod m → ℝ) (u : ZMod m) :
    maks (fun v => g v + h v) u ≤ maks g u + maks h u := by
  refine maks_le fun n => ?_
  have e : srednia (fun v => g v + h v) (kula u n) = srednia g (kula u n) + srednia h (kula u n) := by
    simp only [srednia, Finset.sum_add_distrib, mul_add]
  rw [e]
  exact add_le_add (srednia_le_maks g u (Nat.cast_nonneg n)) (srednia_le_maks h u (Nat.cast_nonneg n))

theorem maks_le_of_le {g : ZMod m → ℝ} {B : ℝ} (h : ∀ v, g v ≤ B) (u : ZMod m) : maks g u ≤ B :=
  maks_le fun n => (srednia_mono h _).trans_eq (srednia_const_kula B u (Nat.cast_nonneg n))

end Abs

/-! ## Greedy covering and weak type -/

/-- From a family of nonempty sets with a rank one can choose a pairwise disjoint subfamily such
that every set of the family meets a chosen set of no smaller rank. -/
theorem pokrycie {ι X : Type*} (B : ι → Finset X) (rk : ι → ℕ) (S : Finset ι)
    (hne : ∀ i ∈ S, (B i).Nonempty) :
    ∃ T ⊆ S, (T : Set ι).PairwiseDisjoint B ∧
      ∀ i ∈ S, ∃ j ∈ T, rk i ≤ rk j ∧ ¬ Disjoint (B i) (B j) := by
  classical
  induction S using Finset.strongInduction with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image S rk hS
    obtain ⟨S', hS'⟩ : ∃ S' : Finset ι, S' = S.filter fun i => Disjoint (B i) (B j) := ⟨_, rfl⟩
    have hsub : S' ⊆ S := hS' ▸ Finset.filter_subset _ _
    have hjj : ¬ Disjoint (B j) (B j) := fun h =>
      (hne j hj).ne_empty (Finset.disjoint_self_iff_empty _ |>.1 h)
    have hss : S' ⊂ S := by
      refine (Finset.ssubset_iff_of_subset hsub).2 ⟨j, hj, fun h => ?_⟩
      rw [hS', Finset.mem_filter] at h
      exact hjj h.2
    obtain ⟨T, hT, hdis, hcov⟩ := ih S' hss fun i hi => hne i (hsub hi)
    refine ⟨insert j T, Finset.insert_subset hj (hT.trans hsub), ?_, fun i hi => ?_⟩
    · rw [Finset.coe_insert]
      refine hdis.insert fun i hi _ => ?_
      have h := hT (Finset.mem_coe.1 hi)
      rw [hS', Finset.mem_filter] at h
      exact h.2.symm
    · by_cases hd : Disjoint (B i) (B j)
      · have hi' : i ∈ S' := by
          rw [hS', Finset.mem_filter]
          exact ⟨hi, hd⟩
        obtain ⟨k, hk, h1, h2⟩ := hcov i hi'
        exact ⟨k, Finset.mem_insert_of_mem hk, h1, h2⟩
      · exact ⟨j, Finset.mem_insert_self _ _, hmax i hi, hd⟩

/-- **Weak type `(1,1)`** of the maximal function on `ℤ/m`, constant `5`. -/
theorem maks_slaby {m : ℕ} [NeZero m] {g : ZMod m → ℝ} (hg : ∀ v, 0 ≤ g v) {l : ℝ} (hl : 0 < l) :
    l * ((Finset.univ.filter fun u => l < maks g u).card : ℝ) ≤ 5 * ∑ v, g v := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (ZMod m), S = Finset.univ.filter fun u => l < maks g u :=
    ⟨_, rfl⟩
  rw [← hS]
  have hex : ∀ u, ∃ n : ℕ, u ∈ S → l < srednia g (kula u n) := by
    intro u
    by_cases hu : u ∈ S
    · rw [hS, Finset.mem_filter] at hu
      obtain ⟨n, -, hn⟩ := (Finset.lt_sup'_iff _).1 hu.2
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose n hn using hex
  obtain ⟨T, hT, hdis, hcov⟩ := pokrycie (fun u => kula u (n u : ℝ)) n S
    fun u _ => kula_nonempty u (Nat.cast_nonneg _)
  have hsub : S ⊆ T.biUnion fun j => kula j (2 * (n j : ℝ)) := by
    intro i hi
    obtain ⟨j, hj, hle, hnd⟩ := hcov i hi
    obtain ⟨w, hwi, hwj⟩ := Finset.not_disjoint_iff.1 hnd
    rw [mem_kula, Nat.cast_le] at hwi hwj
    refine Finset.mem_biUnion.2 ⟨j, hj, mem_kula.2 ?_⟩
    have h1 : absZ (j - i) ≤ absZ (j - w) + absZ (i - w) := by
      rw [show j - i = (j - w) + (w - i) by ring, absZ_sub_comm i w]
      exact absZ_add_le _ _
    have h2 : absZ (j - i) ≤ 2 * n j := by omega
    exact_mod_cast h2
  have hcard : (S.card : ℝ) ≤ ∑ j ∈ T, 5 * ((kula j (n j : ℝ)).card : ℝ) := by
    have h : S.card ≤ ∑ j ∈ T, 5 * (kula j (n j : ℝ)).card := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun j _ => ?_))
      exact card_kula_le j j (Nat.cast_nonneg _) 2 (le_of_eq (by norm_num))
    exact_mod_cast h
  have hball : ∀ j ∈ T, l * ((kula j (n j : ℝ)).card : ℝ) ≤ ∑ v ∈ kula j (n j : ℝ), g v := by
    intro j hj
    have hc : (0 : ℝ) < (kula j (n j : ℝ)).card := by
      exact_mod_cast card_kula_pos j (Nat.cast_nonneg _)
    have h := hn j (hT hj)
    rw [srednia, inv_mul_eq_div, lt_div_iff₀ hc] at h
    exact h.le
  calc l * (S.card : ℝ) ≤ l * ∑ j ∈ T, 5 * ((kula j (n j : ℝ)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard hl.le
    _ = 5 * ∑ j ∈ T, l * ((kula j (n j : ℝ)).card : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 5 * ∑ j ∈ T, ∑ v ∈ kula j (n j : ℝ), g v :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hball) (by norm_num)
    _ = 5 * ∑ v ∈ T.biUnion fun j => kula j (n j : ℝ), g v := by
        rw [Finset.sum_biUnion hdis]
    _ ≤ 5 * ∑ v, g v :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hg v)
          (by norm_num)

/-! ## From weak type to strong type -/

private theorem lintegral_Ioo_rpow {α A : ℝ} (hα : -1 < α) (hA : 0 ≤ A) :
    ∫⁻ x in Set.Ioo 0 A, ENNReal.ofReal (x ^ α) = ENNReal.ofReal (A ^ (α + 1) / (α + 1)) := by
  have hint : IntegrableOn (fun x : ℝ => x ^ α) (Set.Ioc 0 A) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hA).1
      (intervalIntegral.intervalIntegrable_rpow' hα)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 A)] fun x : ℝ => x ^ α := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
    exact Real.rpow_nonneg hx.1.le _
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hA, integral_rpow (Or.inl hα),
    Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero]

/-- **Strong type from weak type** on a finite set: a subadditive operator on nonnegative
functions, bounded on `L^∞` with constant `1` and of weak type `(1,1)` with constant `K`, is of
strong type `t > 1`. -/
theorem mocny_typ {X : Type*} [Fintype X] (M : (X → ℝ) → X → ℝ) {K t : ℝ} (hK : 0 ≤ K)
    (ht : 1 < t) (h0 : ∀ g : X → ℝ, (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ M g x)
    (hsub : ∀ g h : X → ℝ, (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ h x) → ∀ x,
      M (fun y => g y + h y) x ≤ M g x + M h x)
    (hbd : ∀ (g : X → ℝ) (B : ℝ), (∀ x, 0 ≤ g x) → (∀ x, g x ≤ B) → ∀ x, M g x ≤ B)
    (hweak : ∀ g : X → ℝ, (∀ x, 0 ≤ g x) → ∀ l : ℝ, 0 < l →
      l * ((Finset.univ.filter fun x => l < M g x).card : ℝ) ≤ K * ∑ x, g x)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x, M f x ^ t ≤ t * 2 ^ t * K / (t - 1) * ∑ x, f x ^ t := by
  classical
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have hN : ∀ x, 0 ≤ M f x := h0 f hf
  have hL : ∀ x, ENNReal.ofReal (M f x ^ t) = ∫⁻ l in Set.Ioi (0 : ℝ),
      (Set.Iio (M f x)).indicator (fun l => ENNReal.ofReal (t * l ^ (t - 1))) l := by
    intro x
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.Iio_inter_Ioi]
    simp_rw [ENNReal.ofReal_mul ht0.le]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioo_rpow (by linarith) (hN x),
      ← ENNReal.ofReal_mul ht0.le, sub_add_cancel, mul_div_cancel₀ _ ht0.ne']
  have hR : ∀ y, ∫⁻ l in Set.Ioi (0 : ℝ),
      (Set.Iio (2 * f y)).indicator (fun l => ENNReal.ofReal (2 * K * t * f y * l ^ (t - 2))) l =
        ENNReal.ofReal (2 * K * t * f y * ((2 * f y) ^ (t - 1) / (t - 1))) := by
    intro y
    have hc : 0 ≤ 2 * K * t * f y := mul_nonneg (by positivity) (hf y)
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.Iio_inter_Ioi]
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_Ioo_rpow (by linarith) (mul_nonneg zero_le_two (hf y))]
    rw [show t - 2 + 1 = t - 1 by ring]
  have hpt : ∀ l ∈ Set.Ioi (0 : ℝ),
      (∑ x, (Set.Iio (M f x)).indicator (fun l => ENNReal.ofReal (t * l ^ (t - 1))) l) ≤
        ∑ y, (Set.Iio (2 * f y)).indicator
          (fun l => ENNReal.ofReal (2 * K * t * f y * l ^ (t - 2))) l := by
    intro l (hl : 0 < l)
    obtain ⟨g, hg⟩ : ∃ g : X → ℝ, g = fun y => if l < 2 * f y then f y else 0 := ⟨_, rfl⟩
    obtain ⟨h, hh⟩ : ∃ h : X → ℝ, h = fun y => if l < 2 * f y then 0 else f y := ⟨_, rfl⟩
    have hg0 : ∀ y, 0 ≤ g y := fun y => by
      rw [hg]
      dsimp only
      split_ifs
      exacts [hf y, le_rfl]
    have hh0 : ∀ y, 0 ≤ h y := fun y => by
      rw [hh]
      dsimp only
      split_ifs
      exacts [le_rfl, hf y]
    have hhl : ∀ y, h y ≤ l / 2 := fun y => by
      rw [hh]
      dsimp only
      split_ifs
      · linarith
      · linarith
    have hfgh : f = fun y => g y + h y := by
      funext y
      rw [hg, hh]
      dsimp only
      split_ifs <;> simp
    have hcard : (Finset.univ.filter fun x => l < M f x).card ≤
        (Finset.univ.filter fun x => l / 2 < M g x).card := by
      refine Finset.card_le_card fun x hx => ?_
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have h1 : M f x ≤ M g x + M h x := by
        conv_lhs => rw [hfgh]
        exact hsub g h hg0 hh0 x
      have h2 := hbd h (l / 2) hh0 hhl x
      linarith [hx.2]
    have hw : l * ((Finset.univ.filter fun x => l < M f x).card : ℝ) ≤ 2 * K * ∑ y, g y := by
      have h1 := hweak g hg0 (l / 2) (by positivity)
      have h2 : l / 2 * ((Finset.univ.filter fun x => l < M f x).card : ℝ) ≤ K * ∑ y, g y :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hcard) (by positivity)).trans h1
      linarith
    have eL : (∑ x, (Set.Iio (M f x)).indicator (fun l => ENNReal.ofReal (t * l ^ (t - 1))) l) =
        ENNReal.ofReal (((Finset.univ.filter fun x => l < M f x).card : ℝ) *
          (t * l ^ (t - 1))) := by
      simp only [Set.indicator_apply, Set.mem_Iio]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have eR : (∑ y, (Set.Iio (2 * f y)).indicator
          (fun l => ENNReal.ofReal (2 * K * t * f y * l ^ (t - 2))) l) =
        ENNReal.ofReal (∑ y, 2 * K * t * g y * l ^ (t - 2)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (by positivity) (hg0 y)) (Real.rpow_nonneg hl.le _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Set.indicator_apply, hg]
      simp only [Set.mem_Iio]
      split_ifs <;> simp
    rw [eL, eR]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : l ^ (t - 1) = l ^ (t - 2) * l := by
      rw [show t - 1 = (t - 2) + 1 by ring, Real.rpow_add_one hl.ne']
    have e2 : ∑ y, 2 * K * t * g y * l ^ (t - 2) = (t * l ^ (t - 2)) * (2 * K * ∑ y, g y) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e1, e2]
    calc ((Finset.univ.filter fun x => l < M f x).card : ℝ) * (t * (l ^ (t - 2) * l))
        = (t * l ^ (t - 2)) * (l * ((Finset.univ.filter fun x => l < M f x).card : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (mul_nonneg ht0.le (Real.rpow_nonneg hl.le _))
  have hsum : ∑ x, ENNReal.ofReal (M f x ^ t) ≤
      ∑ y, ENNReal.ofReal (2 * K * t * f y * ((2 * f y) ^ (t - 1) / (t - 1))) := by
    simp_rw [hL, ← hR]
    rw [← lintegral_finsetSum _ fun x _ => Measurable.indicator (by fun_prop) measurableSet_Iio,
      ← lintegral_finsetSum _ fun x _ => Measurable.indicator (by fun_prop) measurableSet_Iio]
    exact setLIntegral_mono' measurableSet_Ioi hpt
  have hnn : ∀ y, 0 ≤ 2 * K * t * f y * ((2 * f y) ^ (t - 1) / (t - 1)) := fun y =>
    mul_nonneg (mul_nonneg (by positivity) (hf y))
      (div_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two (hf y)) _) ht1.le)
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => Real.rpow_nonneg (hN x) _,
    ← ENNReal.ofReal_sum_of_nonneg fun y _ => hnn y,
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun y _ => hnn y)] at hsum
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e1 : (2 * f y) ^ (t - 1) = 2 ^ (t - 1) * f y ^ (t - 1) := Real.mul_rpow zero_le_two (hf y)
  have e2 : f y ^ t = f y ^ (t - 1) * f y := by
    have h := Real.rpow_add_one' (hf y) (y := t - 1) (by linarith)
    rwa [sub_add_cancel] at h
  have e3 : (2 : ℝ) ^ t = 2 ^ (t - 1) * 2 := by
    have h := Real.rpow_add_one (two_ne_zero' ℝ) (t - 1)
    rwa [sub_add_cancel] at h
  rw [e1, e2, e3]
  field_simp

/-! ## `M_s` -/

section Ms

variable {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E] {s : ℝ}

/-- **`M_s f(u) = sup_{ρ ≥ 0} ⟨‖f‖^s⟩^{1/s}_{B(u,ρ)}`** (the supremum is a maximum over the radii
`0, …, m`). -/
def Ms (s : ℝ) (f : ZMod m → E) (u : ZMod m) : ℝ := maks (fun v => ‖f v‖ ^ s) u ^ (1 / s)

theorem maks_rpow_nonneg (f : ZMod m → E) (u : ZMod m) : 0 ≤ maks (fun v => ‖f v‖ ^ s) u :=
  maks_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _) u

theorem Ms_nonneg (s : ℝ) (f : ZMod m → E) (u : ZMod m) : 0 ≤ Ms s f u :=
  Real.rpow_nonneg (maks_rpow_nonneg f u) _

/-- The average over any ball centred at `u` is `≤ M_s`. -/
theorem le_Ms (hs : 0 < s) (f : ZMod m → E) (u : ZMod m) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (((kula u ρ).card : ℝ)⁻¹ * ∑ v ∈ kula u ρ, ‖f v‖ ^ s) ^ (1 / s) ≤ Ms s f u :=
  Real.rpow_le_rpow (srednia_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)
    (srednia_le_maks (fun v => ‖f v‖ ^ s) u hρ) (one_div_nonneg.2 hs.le)

/-- To bound `M_s` it suffices to bound the averages over balls. -/
theorem Ms_le (hs : 0 < s) {f : ZMod m → E} {u : ZMod m} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n : ℕ, (((kula u n).card : ℝ)⁻¹ * ∑ v ∈ kula u n, ‖f v‖ ^ s) ^ (1 / s) ≤ B) :
    Ms s f u ≤ B := by
  have h1 : maks (fun v => ‖f v‖ ^ s) u ≤ B ^ s := by
    refine maks_le fun n => ?_
    have h0 : 0 ≤ srednia (fun v => ‖f v‖ ^ s) (kula u n) :=
      srednia_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) (h n) hs.le
    change (srednia (fun v => ‖f v‖ ^ s) (kula u n) ^ (1 / s)) ^ s ≤ B ^ s at h2
    rwa [one_div, Real.rpow_inv_rpow h0 hs.ne'] at h2
  have h3 := Real.rpow_le_rpow (maks_rpow_nonneg f u) h1 (one_div_nonneg.2 hs.le)
  rwa [one_div, Real.rpow_rpow_inv hB hs.ne', ← one_div] at h3

theorem Ms_mono {F : Type*} [SeminormedAddCommGroup F] (hs : 0 < s) {f : ZMod m → E}
    {g : ZMod m → F} (h : ∀ v, ‖f v‖ ≤ ‖g v‖) (u : ZMod m) : Ms s f u ≤ Ms s g u :=
  Real.rpow_le_rpow (maks_rpow_nonneg f u)
    (maks_le fun n => (srednia_mono (fun v => Real.rpow_le_rpow (norm_nonneg _) (h v) hs.le) _).trans
      (srednia_le_maks _ u (Nat.cast_nonneg n))) (one_div_nonneg.2 hs.le)

/-- Minkowski's inequality for `M_s`, `s ≥ 1`. -/
theorem Ms_add_le (hs : 1 ≤ s) (f g : ZMod m → E) (u : ZMod m) :
    Ms s (fun v => f v + g v) u ≤ Ms s f u + Ms s g u := by
  have hs0 : 0 < s := by linarith
  refine Ms_le hs0 (add_nonneg (Ms_nonneg _ _ _) (Ms_nonneg _ _ _)) fun n => ?_
  refine le_trans ?_ (add_le_add (le_Ms hs0 f u (Nat.cast_nonneg n))
    (le_Ms hs0 g u (Nat.cast_nonneg n)))
  have hc : (0 : ℝ) ≤ ((kula u n).card : ℝ)⁻¹ := by positivity
  have hnn : ∀ h : ZMod m → E, 0 ≤ ∑ v ∈ kula u n, ‖h v‖ ^ s := fun h =>
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.mul_rpow hc (hnn _), Real.mul_rpow hc (hnn _), Real.mul_rpow hc (hnn _), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc _)
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg (kula u n) hs (fun v _ => norm_nonneg (f v))
    fun v _ => norm_nonneg (g v))
  refine Real.rpow_le_rpow (hnn _) (Finset.sum_le_sum fun v _ => ?_) (one_div_nonneg.2 hs0.le)
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hs0.le

theorem Ms_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (hs : 0 < s) (c : 𝕜)
    (f : ZMod m → E) (u : ZMod m) : Ms s (fun v => c • f v) u = ‖c‖ * Ms s f u := by
  have key : ∀ (c : 𝕜) (f : ZMod m → E), Ms s (fun v => c • f v) u ≤ ‖c‖ * Ms s f u := by
    intro c f
    refine Ms_le hs (mul_nonneg (norm_nonneg _) (Ms_nonneg _ _ _)) fun n => ?_
    have h1 : 0 ≤ ((kula u n).card : ℝ)⁻¹ * ∑ v ∈ kula u n, ‖f v‖ ^ s :=
      srednia_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
    have e : ((kula u n).card : ℝ)⁻¹ * ∑ v ∈ kula u n, ‖c • f v‖ ^ s =
        ‖c‖ ^ s * (((kula u n).card : ℝ)⁻¹ * ∑ v ∈ kula u n, ‖f v‖ ^ s) := by
      simp_rw [norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
      ring
    rw [e, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1, one_div s,
      Real.rpow_rpow_inv (norm_nonneg _) hs.ne', ← one_div s]
    exact mul_le_mul_of_nonneg_left (le_Ms hs f u (Nat.cast_nonneg n)) (norm_nonneg _)
  refine le_antisymm (key c f) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [norm_zero, zero_mul]
    exact Ms_nonneg _ _ _
  have h := key c⁻¹ fun v => c • f v
  simp only [inv_smul_smul₀ hc, norm_inv] at h
  rwa [le_inv_mul_iff₀ (norm_pos_iff.2 hc)] at h

/-- `M_s` sees only the norms. -/
theorem Ms_norm (s : ℝ) (f : ZMod m → E) (u : ZMod m) : Ms s (fun v => ‖f v‖) u = Ms s f u := by
  simp only [Ms, norm_norm]

/-- Commutation with translations. -/
theorem Ms_shift (s : ℝ) (f : ZMod m → E) (t u : ZMod m) :
    Ms s (fun v => f (v + t)) u = Ms s f (u + t) := by
  have e : ∀ n : ℕ, srednia (fun v => ‖f (v + t)‖ ^ s) (kula u n) =
      srednia (fun v => ‖f v‖ ^ s) (kula (u + t) n) := by
    intro n
    unfold srednia
    rw [card_kula_eq u (u + t)]
    congr 1
    refine Finset.sum_equiv (Equiv.addRight t) (fun w => ?_) fun _ _ => by simp
    rw [mem_kula, mem_kula, Equiv.coe_addRight, add_sub_add_right_eq_sub]
  simp only [Ms, maks, e]

theorem Ms_const (hs : 0 < s) (c : E) (u : ZMod m) : Ms s (fun _ : ZMod m => c) u = ‖c‖ := by
  have e : maks (fun _ : ZMod m => ‖c‖ ^ s) u = ‖c‖ ^ s := by
    refine le_antisymm (maks_le_of_le (fun _ => le_rfl) u) ?_
    refine (srednia_const_kula _ u le_rfl).symm.le.trans (srednia_le_maks _ u le_rfl)
  rw [Ms, e, one_div, Real.rpow_rpow_inv (norm_nonneg _) hs.ne']

/-- Monotonicity in the exponent (power means). -/
theorem Ms_exp_mono {t : ℝ} (hs : 0 < s) (hst : s ≤ t) (f : ZMod m → E) (u : ZMod m) :
    Ms s f u ≤ Ms t f u := by
  have ht : 0 < t := hs.trans_le hst
  refine Ms_le hs (Ms_nonneg _ _ _) fun n => le_trans ?_ (le_Ms ht f u (Nat.cast_nonneg n))
  have hc0 : (0 : ℝ) < (kula u n).card := by
    exact_mod_cast card_kula_pos u (Nat.cast_nonneg n)
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (kula u n)
    (fun _ => ((kula u n).card : ℝ)⁻¹) (fun v => ‖f v‖ ^ s) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc0.ne'])
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (p := t / s) ((one_le_div hs).2 hst)
  have e : ∀ v, (‖f v‖ ^ s) ^ (t / s) = ‖f v‖ ^ t := fun v => by
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hs.ne']
  simp only [← Finset.mul_sum, e] at h
  have h0 : 0 ≤ ((kula u n).card : ℝ)⁻¹ * ∑ v ∈ kula u n, ‖f v‖ ^ s :=
    srednia_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h (one_div_nonneg.2 ht.le)
  rwa [← Real.rpow_mul h0, show t / s * (1 / t) = 1 / s by field_simp] at h2

end Ms

/-- **Hardy–Littlewood on `ℤ/m`** for `M_s`: the constant depends only on `s, q`. -/
theorem HL {s q : ℝ} (hs : 0 < s) (hsq : s < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
      (f : ZMod m → E), ∑ u, Ms s f u ^ q ≤ C * ∑ u, ‖f u‖ ^ q := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = q / s := ⟨_, rfl⟩
  have ht1 : 1 < t := ht ▸ (one_lt_div hs).2 hsq
  refine ⟨t * 2 ^ t * 5 / (t - 1),
    div_nonneg (by positivity) (by linarith), fun m _ E _ f => ?_⟩
  have h := mocny_typ (X := ZMod m) maks (K := 5) (t := t) (by norm_num) ht1
    (fun g hg u => maks_nonneg hg u) (fun g h _ _ u => maks_add_le g h u)
    (fun g B _ hB u => maks_le_of_le hB u) (fun g hg l hl => maks_slaby hg hl)
    (fun v => ‖f v‖ ^ s) (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have e1 : ∀ u, Ms s f u ^ q = maks (fun v => ‖f v‖ ^ s) u ^ t := fun u => by
    rw [Ms, ← Real.rpow_mul (maks_rpow_nonneg f u), one_div_mul_eq_div, ht]
  have e2 : ∀ u, ‖f u‖ ^ q = (‖f u‖ ^ s) ^ t := fun u => by
    rw [← Real.rpow_mul (norm_nonneg _), ht, mul_div_cancel₀ _ hs.ne']
  simp only [e1, e2]
  exact h

end CompactVariation

#print axioms CompactVariation.card_kula_le
#print axioms CompactVariation.pokrycie
#print axioms CompactVariation.mocny_typ
#print axioms CompactVariation.HL
