import VariationCompactGroups.CompactVariation.Interface
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Positive part: the universal group (without the sets `F`)

`U = ℚ^(ℕ) ⊕ (ℚ/ℤ)^(ℕ)`. The model `Md d = ℤ^d × (ℤ/d!)^d` embeds in `U` by
`(y, w) ↦ (y_i / d!, w_i / d!)`, and the key `keyU` induces on the image the same order as `codeZ`.

The sets `F k` (images of the sets `A` of the sequence of trees) are in `CompactVariation.Sets`.
-/

open scoped Nat

noncomputable section

namespace CompactVariation

/-- `ℚ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℚ)

/-- The universal group `ℚ^(ℕ) ⊕ (ℚ/ℤ)^(ℕ)`. -/
abbrev U := (ℕ →₀ ℚ) × (ℕ →₀ QZ)

/-! ## The representative in `[0, 1)` -/

/-- The representative in `[0, 1)` of a class in `ℚ/ℤ`. -/
def repQ (u : QZ) : ℚ := (AddCircle.equivIco (1 : ℚ) 0 u : ℚ)

theorem repQ_nonneg (u : QZ) : 0 ≤ repQ u := (AddCircle.equivIco (1 : ℚ) 0 u).property.1

theorem repQ_lt_one (u : QZ) : repQ u < 1 := by
  have h : repQ u < 0 + 1 := (AddCircle.equivIco (1 : ℚ) 0 u).property.2
  rwa [zero_add] at h

theorem coe_repQ (u : QZ) : ((repQ u : ℚ) : QZ) = u := AddCircle.coe_equivIco

theorem repQ_coe {q : ℚ} (h0 : 0 ≤ q) (h1 : q < 1) : repQ (q : QZ) = q := by
  unfold repQ
  rw [AddCircle.equivIco_coe_eq (p := (1 : ℚ)) (a := 0) (x := q) ⟨h0, by rwa [zero_add]⟩]

theorem repQ_injective : Function.Injective repQ := fun u v h => by
  rw [← coe_repQ u, ← coe_repQ v, h]

/-! ## Components of the embeddings -/

/-- Extension by zeros of a sequence of length `d` to a finitely supported sequence. -/
def rozsz {A : Type*} [AddCommMonoid A] (d : ℕ) : (Fin d → A) →+ (ℕ →₀ A) where
  toFun f := Finsupp.onFinset (Finset.range d) (fun i => if h : i < d then f ⟨i, h⟩ else 0)
    (fun i hi => by
      by_contra h
      rw [Finset.mem_range] at h
      exact hi (dite_eq_right h))
  map_zero' := by
    ext i
    simp [Finsupp.onFinset_apply]
  map_add' f g := by
    ext i
    simp only [Finsupp.onFinset_apply, add_apply, Pi.add_apply]
    split_ifs <;> simp

theorem rozsz_apply {A : Type*} [AddCommMonoid A] (d : ℕ) (f : Fin d → A) (i : ℕ) :
    rozsz d f i = if h : i < d then f ⟨i, h⟩ else 0 := rfl

/-- `y ↦ y / m`, `ℤ → ℚ`. -/
def divZ (m : ℕ) : ℤ →+ ℚ :=
  AddMonoidHom.mk' (fun y : ℤ => (y : ℚ) / m) fun a b => by push_cast; ring

theorem divZ_apply (m : ℕ) (y : ℤ) : divZ m y = (y : ℚ) / m := rfl

/-- `y ↦ y / m mod 1`, `ℤ → ℚ/ℤ`. -/
def divQZ (m : ℕ) : ℤ →+ QZ :=
  AddMonoidHom.mk' (fun y : ℤ => (((y : ℚ) / m : ℚ) : QZ)) fun a b => by
    rw [← AddCircle.coe_add]
    congr 1
    push_cast
    ring

/-- `w ↦ w / m`, `ℤ/m → ℚ/ℤ`. -/
def qZ (m : ℕ) [NeZero m] : ZMod m →+ QZ :=
  ZMod.lift m ⟨divQZ m, by
    change ((((m : ℤ) : ℚ) / m : ℚ) : QZ) = 0
    have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
    rw [Int.cast_natCast, div_self hm]
    exact AddCircle.coe_period 1⟩

theorem qZ_intCast (m : ℕ) [NeZero m] (y : ℤ) : qZ m (y : ZMod m) = (((y : ℚ) / m : ℚ) : QZ) :=
  ZMod.lift_coe m _ y

theorem qZ_apply (m : ℕ) [NeZero m] (w : ZMod m) :
    qZ m w = (((w.val : ℚ) / m : ℚ) : QZ) := by
  have h : ((w.val : ℤ) : ZMod m) = w := by simp
  have h1 := qZ_intCast m (w.val : ℤ)
  rw [h] at h1
  simpa using h1

theorem repQ_qZ (m : ℕ) [NeZero m] (w : ZMod m) : repQ (qZ m w) = (w.val : ℚ) / m := by
  have hm : (0 : ℚ) < m := by exact_mod_cast NeZero.pos m
  rw [qZ_apply]
  refine repQ_coe (by positivity) ?_
  rw [div_lt_one hm]
  exact_mod_cast w.val_lt

/-! ## The embedding of the model -/

/-- `(y, w) ↦ (y_i / d!, w_i / d!)`. -/
def emb (d : ℕ) : Md d →+ U :=
  ((rozsz d).comp ((divZ (d !)).compLeft (Fin d))).prodMap
    ((rozsz d).comp ((qZ (d !)).compLeft (Fin d)))

theorem emb_fst (d : ℕ) (y : Md d) (i : ℕ) :
    (emb d y).1 i = if h : i < d then (y.1 ⟨i, h⟩ : ℚ) / (d ! : ℕ) else 0 := rfl

theorem emb_snd (d : ℕ) (y : Md d) (i : ℕ) :
    (emb d y).2 i = if h : i < d then qZ (d !) (y.2 ⟨i, h⟩) else 0 := rfl

theorem emb_fst_fin (d : ℕ) (y : Md d) (i : Fin d) :
    (emb d y).1 i = (y.1 i : ℚ) / (d ! : ℕ) := by
  rw [emb_fst, dite_eq_left i.isLt]

theorem emb_snd_fin (d : ℕ) (y : Md d) (i : Fin d) : (emb d y).2 i = qZ (d !) (y.2 i) := by
  rw [emb_snd, dite_eq_left i.isLt]

theorem repQ_emb_snd (d : ℕ) (y : Md d) (i : Fin d) :
    repQ ((emb d y).2 i) = ((y.2 i).val : ℚ) / (d ! : ℕ) := by
  rw [emb_snd_fin, repQ_qZ]

theorem factorial_pos_rat (d : ℕ) : (0 : ℚ) < (d ! : ℕ) := by exact_mod_cast d.factorial_pos

theorem emb_injective (d : ℕ) : Function.Injective (emb d) := by
  intro y z h
  have hd := factorial_pos_rat d
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h1 : (emb d y).1 i = (emb d z).1 i := by rw [h]
    rw [emb_fst_fin, emb_fst_fin, div_left_inj₀ hd.ne'] at h1
    exact_mod_cast h1
  · have h1 : repQ ((emb d y).2 i) = repQ ((emb d z).2 i) := by rw [h]
    rw [repQ_emb_snd, repQ_emb_snd, div_left_inj₀ hd.ne'] at h1
    exact ZMod.val_injective _ (by exact_mod_cast h1)

/-- Every rational number with denominator dividing `N` has the form `k / N`. -/
theorem num_mul_div (q : ℚ) {N : ℕ} (hN : N ≠ 0) (h : q.den ∣ N) :
    ((q.num * ((N / q.den : ℕ) : ℤ) : ℤ) : ℚ) / N = q := by
  obtain ⟨c, rfl⟩ := h
  have hN' : ((q.den * c : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hN
  rw [Nat.mul_div_cancel_left _ q.den_pos, div_eq_iff hN']
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

/-- Every element of `U` lies in the image of all sufficiently large models. -/
theorem exists_emb_one (u : U) : ∃ d₀, ∀ d ≥ d₀, ∃ y : Md d, emb d y = u := by
  let n1 := u.1.support.sup id
  let n2 := u.2.support.sup id
  let e1 := u.1.support.sup fun i => (u.1 i).den
  let e2 := u.2.support.sup fun i => (repQ (u.2 i)).den
  refine ⟨n1 + n2 + e1 + e2 + 1, fun d hd => ?_⟩
  have hz1 : ∀ i, ¬ i < d → u.1 i = 0 := fun i hi => by
    by_contra h
    have h1 : i ≤ n1 := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
    omega
  have hz2 : ∀ i, ¬ i < d → u.2 i = 0 := fun i hi => by
    by_contra h
    have h1 : i ≤ n2 := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
    omega
  have hd1 : ∀ i, (u.1 i).den ∣ d ! := fun i => by
    by_cases h : u.1 i = 0
    · rw [h]
      simp
    · refine Nat.dvd_factorial (Rat.den_pos _) ?_
      have h1 : (u.1 i).den ≤ e1 :=
        Finset.le_sup (f := fun i => (u.1 i).den) (Finsupp.mem_support_iff.2 h)
      omega
  have hd2 : ∀ i, (repQ (u.2 i)).den ∣ d ! := fun i => by
    by_cases h : u.2 i = 0
    · have h0 : repQ (0 : QZ) = 0 := repQ_coe le_rfl one_pos
      rw [h, h0]
      simp
    · refine Nat.dvd_factorial (Rat.den_pos _) ?_
      have h1 : (repQ (u.2 i)).den ≤ e2 :=
        Finset.le_sup (f := fun i => (repQ (u.2 i)).den) (Finsupp.mem_support_iff.2 h)
      omega
  refine ⟨(fun i => (u.1 i).num * ((d ! / (u.1 i).den : ℕ) : ℤ), fun i =>
    (((repQ (u.2 i)).num * ((d ! / (repQ (u.2 i)).den : ℕ) : ℤ) : ℤ) : ZMod (d !))), ?_⟩
  refine Prod.ext (Finsupp.ext fun i => ?_) (Finsupp.ext fun i => ?_)
  · rw [emb_fst]
    split_ifs with h
    · exact num_mul_div (u.1 i) d.factorial_ne_zero (hd1 i)
    · exact (hz1 i h).symm
  · rw [emb_snd]
    split_ifs with h
    · rw [qZ_intCast, num_mul_div (repQ (u.2 i)) d.factorial_ne_zero (hd2 i), coe_repQ]
    · exact (hz2 i h).symm

theorem exists_emb (S : Finset U) : ∃ d₀, ∀ d ≥ d₀, ∀ u ∈ S, ∃ y : Md d, emb d y = u := by
  choose f hf using exists_emb_one
  exact ⟨S.sup f, fun d hd u hu => hf u d ((Finset.le_sup hu).trans hd)⟩

/-! ## The key -/

/-- The type of keys: first the free part, then the representatives of the torsion part,
lexicographically. -/
abbrev KeyU := Lex (Lex (ℕ → ℚ) × Lex (ℕ → ℚ))

def keyU (u : U) : KeyU := toLex (toLex fun i => u.1 i, toLex fun i => repQ (u.2 i))

theorem keyU_injective : Function.Injective keyU := by
  intro u v h
  have h0 := toLex.injective h
  have h1 := toLex.injective (congrArg Prod.fst h0)
  have h2 := toLex.injective (congrArg Prod.snd h0)
  exact Prod.ext (Finsupp.ext fun i => congrFun h1 i)
    (Finsupp.ext fun i => repQ_injective (congrFun h2 i))

theorem lex_lt_iff {ι β : Type*} [LinearOrder ι] [LinearOrder β] (f g : ι → β) :
    toLex f < toLex g ↔ ∃ i, (∀ j, j < i → f j = g j) ∧ f i < g i := Iff.rfl

theorem keyU_emb_lt {d : ℕ} {y z : Md d} (h : codeZ y < codeZ z) :
    keyU (emb d y) < keyU (emb d z) := by
  have hd := factorial_pos_rat d
  unfold codeZ at h
  rw [lex_lt_iff] at h
  obtain ⟨i, hi, hlt⟩ := h
  unfold keyU
  rw [Prod.Lex.toLex_lt_toLex]
  induction i using Fin.addCases with
  | left i =>
    left
    rw [Fin.append_left, Fin.append_left] at hlt
    refine (lex_lt_iff _ _).2 ⟨(i : ℕ), fun j hj => ?_, ?_⟩
    · have hjd : j < d := hj.trans i.isLt
      have h1 := hi (Fin.castAdd d ⟨j, hjd⟩) (by
        rw [Fin.lt_def]
        simpa using hj)
      rw [Fin.append_left, Fin.append_left] at h1
      rw [emb_fst, emb_fst, dite_eq_left hjd, dite_eq_left hjd, h1]
    · rw [emb_fst_fin, emb_fst_fin]
      exact div_lt_div_of_pos_right (by exact_mod_cast hlt) hd
  | right i =>
    right
    rw [Fin.append_right, Fin.append_right] at hlt
    have h1 : y.1 = z.1 := funext fun j => by
      have h2 := hi (Fin.castAdd d j) (by
        rw [Fin.lt_def]
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega)
      rwa [Fin.append_left, Fin.append_left] at h2
    refine ⟨?_, (lex_lt_iff _ _).2 ⟨(i : ℕ), fun j hj => ?_, ?_⟩⟩
    · refine congrArg toLex (funext fun j => ?_)
      rw [emb_fst, emb_fst, h1]
    · have hjd : j < d := hj.trans i.isLt
      have h2 := hi (Fin.natAdd d ⟨j, hjd⟩) (by
        rw [Fin.lt_def]
        simpa using hj)
      rw [Fin.append_right, Fin.append_right] at h2
      have h3 : y.2 ⟨j, hjd⟩ = z.2 ⟨j, hjd⟩ := ZMod.val_injective _ (by exact_mod_cast h2)
      rw [emb_snd, emb_snd, dite_eq_left hjd, dite_eq_left hjd, h3]
    · rw [repQ_emb_snd, repQ_emb_snd]
      exact div_lt_div_of_pos_right (by exact_mod_cast hlt) hd

theorem keyU_emb_le (d : ℕ) (y z : Md d) :
    keyU (emb d y) ≤ keyU (emb d z) ↔ codeZ y ≤ codeZ z := by
  constructor
  · intro h
    by_contra h'
    exact absurd h (not_le.2 (keyU_emb_lt (not_le.1 h')))
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (keyU_emb_lt h).le
    · rw [codeZ_injective h]

end CompactVariation

#print axioms CompactVariation.emb_injective
#print axioms CompactVariation.exists_emb
#print axioms CompactVariation.keyU_injective
#print axioms CompactVariation.keyU_emb_le
