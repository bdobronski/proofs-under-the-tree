import VariationCompactGroups.CompactVariation.Universal
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Positive part: embedding into a universal group

Every countable abelian group embeds into `U = ℚ^(ℕ) ⊕ (ℚ/ℤ)^(ℕ)`.

Let `g : ℕ → Γ` be an exhausting sequence and `A n = ⟨g 0, …, g (n-1)⟩`. The quotient
`A (n+1) / A n` is cyclic, so it embeds into `D = ℚ × ℚ/ℤ`; by injectivity of `D` this embedding
extends to `c n : Γ → D` vanishing on `A n`. Then `φ = (c n)_n`.
-/

noncomputable section

namespace CompactVariation

universe u

/-- Every group `ℤ/k` (including `ℤ = ℤ/0`) embeds into `ℚ × ℚ/ℤ`. -/
theorem exists_zmod_emb (k : ℕ) : ∃ f : ZMod k →+ ℚ × QZ, Function.Injective f := by
  cases k with
  | zero =>
    refine ⟨(Int.castAddHom ℚ).prod (0 : ℤ →+ QZ), fun a b h => ?_⟩
    have h1 : ((show ℤ from a : ℤ) : ℚ) = ((show ℤ from b : ℤ) : ℚ) := congrArg Prod.fst h
    exact (Int.cast_injective h1 : (show ℤ from a) = (show ℤ from b))
  | succ k =>
    refine ⟨(0 : ZMod (k + 1) →+ ℚ).prod (qZ (k + 1)), fun a b h => ?_⟩
    have h1 : qZ (k + 1) a = qZ (k + 1) b := congrArg Prod.snd h
    have h2 : repQ (qZ (k + 1) a) = repQ (qZ (k + 1) b) := by rw [h1]
    have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [repQ_qZ, repQ_qZ, div_left_inj₀ hk] at h2
    exact ZMod.val_injective _ (by exact_mod_cast h2)

/-- For an element `x` of an abelian group there is a homomorphism into `ℚ × ℚ/ℤ` injective on
`⟨x⟩`. -/
theorem exists_hom_injOn_zmultiples {Q : Type u} [AddCommGroup Q] (x : Q) :
    ∃ h : Q →+ ℚ × QZ, ∀ y ∈ AddSubgroup.zmultiples x, h y = 0 → y = 0 := by
  have hc : IsAddCyclic (AddSubgroup.zmultiples x) := inferInstance
  obtain ⟨f, hf⟩ := exists_zmod_emb (Nat.card (AddSubgroup.zmultiples x))
  let e := zmodAddCyclicAddEquiv hc
  let ι : AddSubgroup.zmultiples x →+ ℚ × QZ := f.comp e.symm.toAddMonoidHom
  have hι : Function.Injective ι := hf.comp e.symm.injective
  obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom
    (Module.Baer.of_isDivisibleBy (ℚ × QZ)) (AddSubgroup.zmultiples x).subtype
    Subtype.val_injective ι
  refine ⟨h, fun y hy h0 => ?_⟩
  have h1 : ι ⟨y, hy⟩ = 0 := by
    have h2 := DFunLike.congr_fun hh ⟨y, hy⟩
    rw [AddMonoidHom.comp_apply] at h2
    rw [← h2]
    exact h0
  have h3 : (⟨y, hy⟩ : AddSubgroup.zmultiples x) = 0 := hι (by rw [h1, map_zero])
  exact congrArg Subtype.val h3

/-- Every countable abelian group is isomorphic to a subgroup of `U`. -/
theorem exists_embU (Γ : Type u) [AddCommGroup Γ] [Countable Γ] :
    ∃ φ : Γ →+ U, Function.Injective φ := by
  classical
  obtain ⟨g, hg⟩ := exists_surjective_nat Γ
  let A : ℕ → AddSubgroup Γ := fun n => AddSubgroup.closure (g '' Set.Iio n)
  have hAmono : Monotone A := fun m n h =>
    AddSubgroup.closure_mono (Set.image_mono (Set.Iio_subset_Iio h))
  have hgA : ∀ k, g k ∈ A (k + 1) := fun k =>
    AddSubgroup.subset_closure ⟨k, Nat.lt_succ_self k, rfl⟩
  have hc : ∀ n, ∃ c : Γ →+ ℚ × QZ,
      (∀ y ∈ A n, c y = 0) ∧ ∀ y ∈ A (n + 1), c y = 0 → y ∈ A n := by
    intro n
    obtain ⟨h, hh⟩ := exists_hom_injOn_zmultiples (QuotientAddGroup.mk' (A n) (g n))
    refine ⟨h.comp (QuotientAddGroup.mk' (A n)), fun y hy => ?_, fun y hy h0 => ?_⟩
    · have h1 : QuotientAddGroup.mk' (A n) y = 0 := (QuotientAddGroup.eq_zero_iff y).2 hy
      rw [AddMonoidHom.comp_apply, h1, map_zero]
    · have h1 : A (n + 1) ≤ (AddSubgroup.zmultiples (QuotientAddGroup.mk' (A n) (g n))).comap
          (QuotientAddGroup.mk' (A n)) := by
        refine (AddSubgroup.closure_le _).2 ?_
        rintro _ ⟨k, hk, rfl⟩
        rw [SetLike.mem_coe, AddSubgroup.mem_comap]
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Set.mem_Iio.1 hk) with hk' | rfl
        · have h2 : g k ∈ A n := AddSubgroup.subset_closure ⟨k, hk', rfl⟩
          have h3 : QuotientAddGroup.mk' (A n) (g k) = 0 := (QuotientAddGroup.eq_zero_iff _).2 h2
          rw [h3]
          exact zero_mem _
        · exact AddSubgroup.mem_zmultiples _
      have h2 := hh _ (h1 hy) h0
      exact (QuotientAddGroup.eq_zero_iff y).1 h2
  choose c hc0 hc1 using hc
  have hex : ∀ y : Γ, ∃ n, y ∈ A n := fun y => by
    obtain ⟨k, rfl⟩ := hg y
    exact ⟨k + 1, hgA k⟩
  have hfin : ∀ y : Γ, (Function.support fun n => c n y).Finite := fun y => by
    obtain ⟨m, hm⟩ := hex y
    refine (Set.finite_Iio m).subset fun n hn => ?_
    by_contra h
    exact hn (hc0 n y (hAmono (not_lt.1 h) hm))
  have hfin1 : ∀ y : Γ, (Function.support fun n => (c n y).1).Finite := fun y =>
    (hfin y).subset fun n hn h => hn (by
      change c n y = 0 at h
      change (c n y).1 = 0
      rw [h]
      rfl)
  have hfin2 : ∀ y : Γ, (Function.support fun n => (c n y).2).Finite := fun y =>
    (hfin y).subset fun n hn h => hn (by
      change c n y = 0 at h
      change (c n y).2 = 0
      rw [h]
      rfl)
  let φ : Γ → U := fun y =>
    (Finsupp.ofSupportFinite (fun n => (c n y).1) (hfin1 y),
      Finsupp.ofSupportFinite (fun n => (c n y).2) (hfin2 y))
  have hadd : ∀ y z, φ (y + z) = φ y + φ z := fun y z => by
    refine Prod.ext (Finsupp.ext fun n => ?_) (Finsupp.ext fun n => ?_)
    · change (c n (y + z)).1 = (c n y).1 + (c n z).1
      rw [map_add]
      rfl
    · change (c n (y + z)).2 = (c n y).2 + (c n z).2
      rw [map_add]
      rfl
  refine ⟨AddMonoidHom.mk' φ hadd, (injective_iff_map_eq_zero _).2 fun y hy => ?_⟩
  have hcy : ∀ n, c n y = 0 := fun n => by
    have hy' : φ y = 0 := hy
    refine Prod.ext ?_ ?_
    · exact DFunLike.congr_fun (congrArg Prod.fst hy') n
    · exact DFunLike.congr_fun (congrArg Prod.snd hy') n
  have hdown : ∀ n, y ∈ A n → y = 0 := by
    intro n
    induction n with
    | zero =>
      intro h
      have h0 : A 0 = ⊥ := by
        have he : Set.Iio (0 : ℕ) = ∅ := by
          ext k
          simp
        simp only [A, he, Set.image_empty, AddSubgroup.closure_empty]
      rwa [h0, AddSubgroup.mem_bot] at h
    | succ n ih => exact fun h => ih (hc1 n y h (hcy n))
  obtain ⟨n, hn⟩ := hex y
  exact hdown n hn

end CompactVariation

#print axioms CompactVariation.exists_embU
