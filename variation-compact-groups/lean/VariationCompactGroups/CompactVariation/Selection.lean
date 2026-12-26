import VariationCompactGroups.CompactVariation.Tiles
import VariationCompactGroups.GroupBasis.Finite
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Order.Preorder.Finite

/-!
# Positive part: packets and selection of trees

Paper: `variation-compact-groups.tex`, Part I, §5:
Lemmas 5.1 (packets), 5.2 (selection of trees by size), 5.3 (selection of trees by density).

Model: `Γ = G = (ℤ/m)^d`, counting measure. The packets of Lemma 5.1 appear here in the form of the
"atom" `1_A χ_{γ₀} E_t(f χ̄_{γ₀})`, where `E_t` is the average over a cell of fixed digits `k < t`
(`atom`, `atom_proj`, `atom_orth`). Bessel's inequality: `bessel`.

Main theorems: `wybor` (Lemma 5.2) and `wybor_gest` (Lemma 5.3).
-/

open scoped ENNReal ComplexConjugate
open Function

noncomputable section

namespace CompactVariation

namespace Wybor

variable {d m : ℕ} [NeZero m]

/-! ## Cells and averages -/

/-- The cell of the point `x`: the points with the same digits at the positions `k < t`. -/
def kom (t : ℕ) (x : Fin d → ZMod m) : Finset (Fin d → ZMod m) :=
  Finset.univ.filter fun y => ∀ k : Fin d, (k : ℕ) < t → y k = x k

theorem mem_kom {t : ℕ} {x y : Fin d → ZMod m} :
    y ∈ kom t x ↔ ∀ k : Fin d, (k : ℕ) < t → y k = x k := by simp [kom]

theorem mem_kom_self (t : ℕ) (x : Fin d → ZMod m) : x ∈ kom t x := mem_kom.2 fun _ _ => rfl

theorem mem_kom_comm {t : ℕ} {x y : Fin d → ZMod m} : y ∈ kom t x ↔ x ∈ kom t y := by
  simp only [mem_kom]
  exact ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩

theorem kom_eq {t : ℕ} {x y : Fin d → ZMod m} (h : y ∈ kom t x) : kom t y = kom t x := by
  ext z
  rw [mem_kom] at h
  simp only [mem_kom]
  exact forall₂_congr fun k hk => by rw [h k hk]

/-- The average over a cell (`E_t`). -/
def sr (t : ℕ) (g : (Fin d → ZMod m) → ℂ) (x : Fin d → ZMod m) : ℂ :=
  ((kom t x).card : ℂ)⁻¹ * ∑ y ∈ kom t x, g y

/-- `φ` depends only on the digits at the positions `k < t`. -/
def Mierz {α : Sort*} (t : ℕ) (φ : (Fin d → ZMod m) → α) : Prop :=
  ∀ x, ∀ y ∈ kom t x, φ y = φ x

theorem Mierz.mono {α : Sort*} {t t' : ℕ} {φ : (Fin d → ZMod m) → α} (h : Mierz t φ)
    (ht : t ≤ t') : Mierz t' φ := fun x y hy =>
  h x y (mem_kom.2 fun k hk => mem_kom.1 hy k (hk.trans_le ht))

theorem mierz_sr (t : ℕ) (g : (Fin d → ZMod m) → ℂ) : Mierz t (sr t g) := fun x y hy => by
  unfold sr
  rw [kom_eq hy]

theorem sum_mul_sr {t : ℕ} {φ : (Fin d → ZMod m) → ℂ} (hφ : Mierz t φ)
    (g : (Fin d → ZMod m) → ℂ) : ∑ x, φ x * sr t g x = ∑ x, φ x * g x := by
  have h1 : ∀ x, φ x * sr t g x =
      ∑ y, if y ∈ kom t x then φ y * ((kom t y).card : ℂ)⁻¹ * g y else 0 := by
    intro x
    rw [sr, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hφ x y hy, kom_eq hy]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl fun x _ => if_congr (mem_kom_comm (x := x) (y := y)) rfl rfl,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h0 : ((kom t y).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨y, mem_kom_self _ _⟩)
  field_simp

/-! ## Characters on cells -/

theorem sum_kom_chF {t : ℕ} {δ : Fin d → ZMod m} {k : Fin d} (hk : t ≤ (k : ℕ)) (hδ : δ k ≠ 0)
    (x : Fin d → ZMod m) : ∑ y ∈ kom t x, chF d m δ y = 0 := by
  have h1 : ∑ y ∈ kom t x, chF d m δ (y + Pi.single k 1) = ∑ y ∈ kom t x, chF d m δ y := by
    refine Finset.sum_equiv (Equiv.addRight (Pi.single k (1 : ZMod m))) (fun y => ?_)
      (fun y _ => rfl)
    simp only [mem_kom, Equiv.coe_addRight, Pi.add_apply]
    refine forall₂_congr fun k' hk' => ?_
    have : k' ≠ k := fun h => by
      subst h
      omega
    rw [Pi.single_eq_of_ne this, add_zero]
  have h2 : chF d m δ (Pi.single k 1) = GroupBasis.charZ m (δ k) 1 :=
    GroupBasis.charF_single (mm := fun _ : Fin d => m) δ k 1
  have h3 : ∀ y, chF d m δ (y + Pi.single k 1) = chF d m δ y * GroupBasis.charZ m (δ k) 1 := fun y => by
    rw [← h2]
    exact GroupBasis.charF_add_right (mm := fun _ : Fin d => m) δ y _
  simp only [h3, ← Finset.sum_mul] at h1
  have h4 : (∑ y ∈ kom t x, chF d m δ y) * (GroupBasis.charZ m (δ k) 1 - 1) = 0 := by
    rw [mul_sub, mul_one, h1, sub_self]
  exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 (GroupBasis.charZ_one_ne_one hδ))

theorem norm_chF (γ x : Fin d → ZMod m) : ‖chF d m γ x‖ = 1 :=
  GroupBasis.norm_charF (mm := fun _ : Fin d => m) γ x

theorem conj_mul_chF (γ x : Fin d → ZMod m) : conj (chF d m γ x) * chF d m γ x = 1 := by
  rw [Complex.conj_mul', norm_chF]
  norm_num

theorem conj_chF_mul (γ γ' x : Fin d → ZMod m) :
    conj (chF d m γ x) * chF d m γ' x = chF d m (γ' - γ) x := by
  unfold chF
  rw [GroupBasis.conj_charF, ← GroupBasis.charF_add_left, neg_add_eq_sub]

/-! ## Atoms (packets) and Bessel's inequality -/

/-- `1_A χ_{γ₀} E_t(f χ̄_{γ₀})`. -/
def atom (A : Finset (Fin d → ZMod m)) (t : ℕ) (γ₀ : Fin d → ZMod m)
    (f : (Fin d → ZMod m) → ℂ) (x : Fin d → ZMod m) : ℂ :=
  if x ∈ A then chF d m γ₀ x * sr t (fun y => f y * conj (chF d m γ₀ y)) x else 0

theorem atom_proj {A : Finset (Fin d → ZMod m)} {t : ℕ} (hA : Mierz t fun x => x ∈ A)
    (γ₀ : Fin d → ZMod m) (f : (Fin d → ZMod m) → ℂ) :
    ∑ x, conj (atom A t γ₀ f x) * f x = ((∑ x, ‖atom A t γ₀ f x‖ ^ 2 : ℝ) : ℂ) := by
  set h : (Fin d → ZMod m) → ℂ := fun y => f y * conj (chF d m γ₀ y) with hh
  set φ : (Fin d → ZMod m) → ℂ := fun x => if x ∈ A then conj (sr t h x) else 0 with hφdef
  have hφ : Mierz t φ := fun x y hy => by
    have e1 : (y ∈ A) = (x ∈ A) := hA x y hy
    have e2 : sr t h y = sr t h x := mierz_sr t h x y hy
    simp only [hφdef, e1, e2]
  have h1 : ∀ x, conj (atom A t γ₀ f x) * f x = φ x * h x := fun x => by
    simp only [atom, hφdef, ← hh]
    split_ifs
    · rw [map_mul, hh]
      ring
    · simp
  have h2 : ∀ x, φ x * sr t h x = ((‖atom A t γ₀ f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    simp only [atom, hφdef, ← hh]
    split_ifs
    · rw [Complex.conj_mul', norm_mul, norm_chF, one_mul]
      push_cast
      rfl
    · simp
  rw [Finset.sum_congr rfl fun x _ => h1 x, ← sum_mul_sr hφ, Finset.sum_congr rfl fun x _ => h2 x]
  push_cast
  rfl

theorem atom_orth {A A' : Finset (Fin d → ZMod m)} {t t' : ℕ} (ht : t ≤ t')
    (hA : Mierz t fun x => x ∈ A) (hA' : Mierz t' fun x => x ∈ A') {γ₀ γ₀' : Fin d → ZMod m}
    (h : Disjoint A A' ∨ ∃ k : Fin d, t' ≤ (k : ℕ) ∧ γ₀ k ≠ γ₀' k) (f : (Fin d → ZMod m) → ℂ) :
    ∑ x, conj (atom A t γ₀ f x) * atom A' t' γ₀' f x = 0 := by
  rcases h with h | ⟨k, hk, hne⟩
  · refine Finset.sum_eq_zero fun x _ => ?_
    unfold atom
    by_cases hx : x ∈ A
    · rw [ite_eq_right (Finset.disjoint_left.1 h hx), mul_zero]
    · rw [ite_eq_right hx, map_zero, zero_mul]
  · set g : (Fin d → ZMod m) → ℂ := fun y => f y * conj (chF d m γ₀ y)
    set g' : (Fin d → ZMod m) → ℂ := fun y => f y * conj (chF d m γ₀' y)
    set φ : (Fin d → ZMod m) → ℂ := fun x =>
      if x ∈ A ∧ x ∈ A' then conj (sr t g x) * sr t' g' x else 0 with hφdef
    have hφ : Mierz t' φ := fun x y hy => by
      have e1 : (y ∈ A) = (x ∈ A) := hA.mono ht x y hy
      have e2 : (y ∈ A') = (x ∈ A') := hA' x y hy
      have e3 : sr t g y = sr t g x := (mierz_sr t g).mono ht x y hy
      have e4 : sr t' g' y = sr t' g' x := mierz_sr t' g' x y hy
      simp only [hφdef, e1, e2, e3, e4]
    have h1 : ∀ x, conj (atom A t γ₀ f x) * atom A' t' γ₀' f x = φ x * chF d m (γ₀' - γ₀) x := by
      intro x
      rw [← conj_chF_mul]
      simp only [atom, hφdef]
      by_cases hx : x ∈ A
      · by_cases hx' : x ∈ A'
        · rw [ite_eq_left hx, ite_eq_left hx', ite_eq_left ⟨hx, hx'⟩, map_mul]
          change conj (chF d m γ₀ x) * conj (sr t g x) * (chF d m γ₀' x * sr t' g' x) = _
          ring
        · rw [ite_eq_right hx', ite_eq_right (fun h : x ∈ A ∧ x ∈ A' => hx' h.2), mul_zero, zero_mul]
      · rw [ite_eq_right hx, ite_eq_right (fun h : x ∈ A ∧ x ∈ A' => hx h.1), map_zero, zero_mul,
          zero_mul]
    rw [Finset.sum_congr rfl fun x _ => h1 x, ← sum_mul_sr hφ]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : (γ₀' - γ₀) k ≠ 0 := by
      rw [Pi.sub_apply]
      exact sub_ne_zero.2 hne.symm
    rw [sr, sum_kom_chF hk h0, mul_zero, mul_zero]

theorem pitagoras {I : Type*} (s : Finset I) (g : I → (Fin d → ZMod m) → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ x, conj (g i x) * g j x = 0) :
    ∑ x, ‖∑ i ∈ s, g i x‖ ^ 2 = ∑ i ∈ s, ∑ x, ‖g i x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.conj_mul']
  simp only [map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_single i (fun j hj hne => h i hi j hj hne.symm) fun h' => absurd hi h'

/-- Bessel's inequality for orthogonal projections `g i` of a function `f`. -/
theorem bessel {I : Type*} (s : Finset I) (g : I → (Fin d → ZMod m) → ℂ)
    (f : (Fin d → ZMod m) → ℂ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ x, conj (g i x) * g j x = 0)
    (hproj : ∀ i ∈ s, ∑ x, conj (g i x) * f x = ((∑ x, ‖g i x‖ ^ 2 : ℝ) : ℂ)) :
    ∑ i ∈ s, ∑ x, ‖g i x‖ ^ 2 ≤ ∑ x, ‖f x‖ ^ 2 := by
  set B : ℝ := ∑ i ∈ s, ∑ x, ‖g i x‖ ^ 2 with hB
  set G : (Fin d → ZMod m) → ℂ := fun x => ∑ i ∈ s, g i x with hG
  have h1 : ∑ x, ‖G x‖ ^ 2 = B := pitagoras s g horth
  have h2 : ∑ x, conj (G x) * f x = (B : ℂ) := by
    simp only [hG, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl hproj, hB]
    push_cast
    rfl
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have h3 : B ≤ ∑ x, ‖G x‖ * ‖f x‖ := by
    calc B = ‖(B : ℂ)‖ := (Complex.norm_of_nonneg hB0).symm
      _ = ‖∑ x, conj (G x) * f x‖ := by rw [h2]
      _ ≤ ∑ x, ‖conj (G x) * f x‖ := norm_sum_le _ _
      _ = ∑ x, ‖G x‖ * ‖f x‖ := by simp only [norm_mul, RCLike.norm_conj]
  have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖G x‖) fun x => ‖f x‖
  rw [h1] at h4
  have h5 : B ^ 2 ≤ B * ∑ x, ‖f x‖ ^ 2 := (pow_le_pow_left₀ hB0 h3 2).trans h4
  rcases hB0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact Finset.sum_nonneg fun _ _ => by positivity
  · rw [pow_two] at h5
    exact le_of_mul_le_mul_left h5 h0

/-! ## Fourier sums over intervals of frequencies -/

/-- `∑_{γ ∈ ω_t(γ₀)} f̂(γ) χ_γ = χ_{γ₀} E_t(f χ̄_{γ₀})`. -/
theorem suma_om (t : ℕ) (γ₀ : Fin d → ZMod m) (f : (Fin d → ZMod m) → ℂ) (x : Fin d → ZMod m) :
    ∑ γ ∈ Finset.univ.filter (fun γ : Fin d → ZMod m => ∀ k : Fin d, t ≤ (k : ℕ) → γ k = γ₀ k),
        hatF f γ * chF d m γ x =
      chF d m γ₀ x * sr t (fun y => f y * conj (chF d m γ₀ y)) x := by
  classical
  set T : Fin d → Finset (ZMod m) := fun k => if (k : ℕ) < t then Finset.univ else {0} with hT
  set P : ℂ := ∏ k : Fin d, if (k : ℕ) < t then (m : ℂ) else 1 with hP
  have hA : ∑ γ ∈ Finset.univ.filter
        (fun γ : Fin d → ZMod m => ∀ k : Fin d, t ≤ (k : ℕ) → γ k = γ₀ k),
        hatF f γ * chF d m γ x =
      ∑ α ∈ Fintype.piFinset T, hatF f (γ₀ + α) * chF d m (γ₀ + α) x := by
    refine Finset.sum_equiv (Equiv.subRight γ₀) (fun γ => ?_) (fun γ _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Equiv.subRight_apply, hT]
      refine forall_congr' fun k => ?_
      by_cases hk : (k : ℕ) < t
      · rw [ite_eq_left hk]
        exact ⟨fun _ => Finset.mem_univ _, fun _ h => absurd hk (not_lt.2 h)⟩
      · rw [ite_eq_right hk, Finset.mem_singleton, Pi.sub_apply, sub_eq_zero]
        exact ⟨fun h => h (not_lt.1 hk), fun h _ => h⟩
    · simp only [Equiv.subRight_apply, add_sub_cancel]
  have hsum : ∀ u : Fin d → ZMod m, ∑ α ∈ Fintype.piFinset T, chF d m α u =
      if (∀ k : Fin d, (k : ℕ) < t → u k = 0) then P else 0 := by
    intro u
    unfold chF GroupBasis.charF
    refine ((Finset.prod_univ_sum T fun k a => GroupBasis.charZ m a (u k)).symm).trans ?_
    have hk : ∀ k : Fin d, ∑ a ∈ T k, GroupBasis.charZ m a (u k) =
        if (k : ℕ) < t then (if u k = 0 then (m : ℂ) else 0) else 1 := by
      intro k
      simp only [hT]
      split_ifs with h1 h2
      · simp only [GroupBasis.charZ_comm _ (u k)]
        rw [GroupBasis.sum_charZ, ite_eq_left h2]
      · simp only [GroupBasis.charZ_comm _ (u k)]
        rw [GroupBasis.sum_charZ, ite_eq_right h2]
      · rw [Finset.sum_singleton, GroupBasis.charZ_zero_left]
    rw [Finset.prod_congr rfl fun k _ => hk k]
    split_ifs with h
    · rw [hP]
      refine Finset.prod_congr rfl fun k _ => ?_
      split_ifs with h1 h2
      · rfl
      · exact absurd (h k h1) h2
      · rfl
    · rw [not_forall] at h
      obtain ⟨k, hk'⟩ := h
      rw [Classical.not_imp] at hk'
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [ite_eq_left hk'.1, ite_eq_right hk'.2]
  have hcard : P * ((kom t x).card : ℂ) = (m : ℂ) ^ d := by
    have hkom : kom t x = Fintype.piFinset fun k : Fin d =>
        if (k : ℕ) < t then ({x k} : Finset (ZMod m)) else Finset.univ := by
      ext y
      rw [mem_kom, Fintype.mem_piFinset]
      refine forall_congr' fun k => ?_
      by_cases hk : (k : ℕ) < t
      · rw [ite_eq_left hk, Finset.mem_singleton]
        exact ⟨fun h => h hk, fun h _ => h⟩
      · rw [ite_eq_right hk]
        exact ⟨fun _ => Finset.mem_univ _, fun _ h => absurd h hk⟩
    rw [hkom, Fintype.card_piFinset, Nat.cast_prod, hP, ← Finset.prod_mul_distrib]
    have : ∀ k : Fin d, (if (k : ℕ) < t then (m : ℂ) else 1) *
        (((if (k : ℕ) < t then ({x k} : Finset (ZMod m)) else Finset.univ).card : ℕ) : ℂ) = m := by
      intro k
      split_ifs <;> simp [ZMod.card]
    rw [Finset.prod_congr rfl fun k _ => this k, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hc0 : ((kom t x).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨x, mem_kom_self _ _⟩)
  have hchar : ∀ α y : Fin d → ZMod m,
      chF d m α x * conj (chF d m α y) = chF d m α (x - y) := by
    intro α y
    have h1 : chF d m α x = chF d m α (x - y) * chF d m α y := by
      unfold chF
      rw [← GroupBasis.charF_add_right, sub_add_cancel]
    rw [h1, mul_assoc, mul_comm (chF d m α y), conj_mul_chF, mul_one]
  have hterm : ∀ α : Fin d → ZMod m, hatF f (γ₀ + α) * chF d m (γ₀ + α) x =
      ∑ y, ((m : ℂ) ^ d)⁻¹ * (f y * conj (chF d m γ₀ y)) * chF d m γ₀ x * chF d m α (x - y) := by
    intro α
    have hadd : ∀ z, chF d m (γ₀ + α) z = chF d m γ₀ z * chF d m α z := fun z => by
      unfold chF
      exact GroupBasis.charF_add_left _ _ _
    rw [hatF, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hchar α y, hadd, hadd, map_mul]
    ring
  have hind : ∀ y : Fin d → ZMod m,
      (∀ k : Fin d, (k : ℕ) < t → (x - y) k = 0) ↔ y ∈ kom t x := by
    intro y
    rw [mem_kom]
    refine forall₂_congr fun k _ => ?_
    rw [Pi.sub_apply, sub_eq_zero]
    exact eq_comm
  rw [hA, Finset.sum_congr rfl fun α _ => hterm α, Finset.sum_comm]
  have h5 : ∀ y : Fin d → ZMod m, ∑ α ∈ Fintype.piFinset T,
        ((m : ℂ) ^ d)⁻¹ * (f y * conj (chF d m γ₀ y)) * chF d m γ₀ x * chF d m α (x - y) =
      if y ∈ kom t x then
        ((m : ℂ) ^ d)⁻¹ * P * chF d m γ₀ x * (f y * conj (chF d m γ₀ y)) else 0 := by
    intro y
    rw [← Finset.mul_sum, hsum]
    simp only [hind]
    split_ifs
    · ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun y _ => h5 y, Finset.sum_ite_mem, Finset.univ_inter,
    ← Finset.mul_sum, sr, ← hcard]
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, zero_mul] at hcard
    exact pow_ne_zero d hm0 hcard.symm
  field_simp

/-! ## Arcs -/

/-- Every nonempty arc is an arc at the smallest possible level. -/
theorem arc_min (h i : ℕ) (hne : (arc m h i).Nonempty) : ∃ h' i', h' ≤ h ∧
    arc m h' i' = arc m h i ∧ (h' = 0 ∨ 2 ≤ (arc m (h' - 1) (i' / 2)).card) := by
  induction h generalizing i with
  | zero => exact ⟨0, i, le_rfl, rfl, Or.inl rfl⟩
  | succ h ih =>
    by_cases hc : 2 ≤ (arc m h (i / 2)).card
    · refine ⟨h + 1, i, le_rfl, rfl, Or.inr ?_⟩
      rwa [Nat.add_sub_cancel]
    · have hsub : arc m (h + 1) i ⊆ arc m h (i / 2) := by
        intro u hu
        rw [mem_arc] at hu ⊢
        rw [← idx_add_div h 1 u, hu, pow_one]
      have heq : arc m (h + 1) i = arc m h (i / 2) :=
        Finset.eq_of_subset_of_card_le hsub
          (le_trans (by omega) (Finset.card_pos.2 hne))
      obtain ⟨h', i', hle, he, hmin⟩ := ih (i / 2) (heq ▸ hne)
      exact ⟨h', i', hle.trans (Nat.le_succ _), he.trans heq.symm, hmin⟩

theorem exists_zmien (p : Kafel d m) (h i : ℕ) (hne : (arc m h i).Nonempty) :
    ∃ p' : Kafel d m, p'.j = p.j ∧ p'.z = p.z ∧ p'.n = p.n ∧ p'.h ≤ h ∧
      arc m p'.h p'.i = arc m h i := by
  obtain ⟨h', i', hle, he, hmin⟩ := arc_min h i hne
  exact ⟨⟨p.two_le, p.j, h', i', p.z, p.n, p.hz, p.hn, he ▸ hne, hmin⟩, rfl, rfl, rfl, hle, he⟩

theorem card_arc_eq (h i : ℕ) (hi : i < 2 ^ h) :
    (arc m h i).card = ((i + 1) * m + 2 ^ h - 1) / 2 ^ h - (i * m + 2 ^ h - 1) / 2 ^ h := by
  have hN : 0 < 2 ^ h := by positivity
  have hm : 0 < m := NeZero.pos m
  have hc : ∀ a u : ℕ, (a + 2 ^ h - 1) / 2 ^ h ≤ u ↔ a ≤ u * 2 ^ h := by
    intro a u
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hN, Nat.succ_mul]
    omega
  have hidx : ∀ u : ℕ, u * 2 ^ h / m = i ↔
      (i * m + 2 ^ h - 1) / 2 ^ h ≤ u ∧ u < ((i + 1) * m + 2 ^ h - 1) / 2 ^ h := by
    intro u
    rw [hc, ← not_le, hc, not_le, Nat.div_eq_iff hm, Nat.add_mul, Nat.one_mul]
    omega
  have hlast : ((i + 1) * m + 2 ^ h - 1) / 2 ^ h ≤ m := by
    rw [hc, mul_comm m]
    exact Nat.mul_le_mul_right _ hi
  rw [← Nat.card_Ico]
  refine Finset.card_nbij' (fun u => u.val) (fun n => (n : ZMod m)) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_coe, mem_arc] at hu
    rw [Finset.mem_coe, Finset.mem_Ico]
    exact (hidx _).1 hu
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_Ico] at hn
    have hnm : n < m := hn.2.trans_le hlast
    rw [Finset.mem_coe, mem_arc, idx, ZMod.val_cast_of_lt hnm]
    exact (hidx _).2 hn
  · intro u _
    exact ZMod.natCast_zmod_val u
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_Ico] at hn
    exact ZMod.val_cast_of_lt (hn.2.trans_le hlast)

/-- The lengths of nonempty arcs of one level differ by at most a factor of two. -/
theorem card_arc_le {h i i' : ℕ} (hne : (arc m h i).Nonempty) :
    (arc m h i').card ≤ 2 * (arc m h i).card := by
  have hN : 0 < 2 ^ h := by positivity
  have key : ∀ k, k < 2 ^ h →
      m / 2 ^ h ≤ (arc m h k).card ∧ (arc m h k).card ≤ m / 2 ^ h + 1 := by
    intro k hk
    rw [card_arc_eq h k hk]
    have e : (k + 1) * m + 2 ^ h - 1 = (k * m + 2 ^ h - 1) + m := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [e, Nat.add_div hN]
    generalize (k * m + 2 ^ h - 1) / 2 ^ h = A
    generalize m / 2 ^ h = B
    split_ifs <;> omega
  have hi : i < 2 ^ h := by
    obtain ⟨u, hu⟩ := hne
    rw [← mem_arc.1 hu]
    exact idx_lt _ _
  have h1 := Finset.card_pos.2 hne
  rcases lt_or_ge i' (2 ^ h) with hi' | hi'
  · have h2 := key i hi
    have h3 := key i' hi'
    omega
  · have : arc m h i' = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
      rw [mem_arc] at hu
      have := idx_lt h u
      omega
    rw [this, Finset.card_empty]
    exact Nat.zero_le _

/-- The numbers of the arcs forming `S*`. -/
def nb (h i : ℕ) (c : Fin 3) : ℕ := ![i, (i + 1) % 2 ^ h, (i + 2 ^ h - 1) % 2 ^ h] c

theorem mem_arcStar_iff_nb {h i : ℕ} {u : ZMod m} :
    u ∈ arcStar m h i ↔ ∃ c : Fin 3, idx h u = nb h i c := by
  rw [mem_arcStar]
  simp [Fin.exists_fin_succ, nb]

theorem mem_arcStar_nb {h i : ℕ} (hi : i < 2 ^ h) (c : Fin 3) {u : ZMod m} (hu : u ∈ arc m h i) :
    u ∈ arcStar m h (nb h i c) := by
  have hcase : nb h i c = i ∨ nb h i c = (i + 1) % 2 ^ h ∨
      nb h i c = (i + 2 ^ h - 1) % 2 ^ h := by
    fin_cases c <;> simp [nb]
  generalize nb h i c = k at hcase ⊢
  rw [mem_arc] at hu
  rw [mem_arcStar, hu]
  have hN : 0 < 2 ^ h := by positivity
  generalize 2 ^ h = N at hi hN hcase ⊢
  have key1 : ((i + 1) % N + N - 1) % N = i := by
    rcases lt_or_ge (i + 1) N with h1 | h1
    · rw [Nat.mod_eq_of_lt h1, show i + 1 + N - 1 = i + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    · rw [show i + 1 = N by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  have key2 : ((i + N - 1) % N + 1) % N = i := by
    rcases Nat.eq_zero_or_pos i with h1 | h1
    · rw [h1, Nat.zero_add, Nat.mod_eq_of_lt (show N - 1 < N by omega),
        show N - 1 + 1 = N by omega, Nat.mod_self]
    · rw [show i + N - 1 = (i - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show i - 1 < N by omega), show i - 1 + 1 = i by omega,
        Nat.mod_eq_of_lt hi]
  rcases hcase with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr key1.symm)
  · exact Or.inr (Or.inl key2.symm)

/-! ## The sets `pas` -/

/-- The set in the coset `x_k = z_k` (`k < j`) with digit `j` in `B`. -/
def pas (j : Fin d) (z : Fin d → ZMod m) (B : Finset (ZMod m)) : Finset (Fin d → ZMod m) :=
  Finset.univ.filter fun x => (∀ k, k < j → x k = z k) ∧ x j ∈ B

theorem mem_pas {j : Fin d} {z x : Fin d → ZMod m} {B : Finset (ZMod m)} :
    x ∈ pas j z B ↔ (∀ k, k < j → x k = z k) ∧ x j ∈ B := by simp [pas]

theorem S_eq_pas (p : Kafel d m) : p.S = pas p.j p.z (arc m p.h p.i) := rfl

theorem card_pas (j : Fin d) (z : Fin d → ZMod m) (B : Finset (ZMod m)) :
    (pas j z B).card = B.card * (pas j z {0}).card := by
  have h1 : (pas j z B).card = ∑ u ∈ B, ((pas j z B).filter fun x => x j = u).card :=
    Finset.card_eq_sum_card_fiberwise fun x hx => (mem_pas.1 hx).2
  have h2 : ∀ u ∈ B, ((pas j z B).filter fun x => x j = u).card = (pas j z {0}).card := by
    intro u hu
    refine Finset.card_nbij' (fun x => update x j 0) (fun x => update x j u) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, mem_pas] at hx
      rw [Finset.mem_coe, mem_pas]
      dsimp only
      refine ⟨fun k hk => ?_, by rw [update_self, Finset.mem_singleton]⟩
      rw [update_of_ne hk.ne]
      exact hx.1.1 k hk
    · intro x hx
      rw [Finset.mem_coe, mem_pas] at hx
      rw [Finset.mem_coe, Finset.mem_filter, mem_pas]
      dsimp only
      refine ⟨⟨fun k hk => ?_, by rwa [update_self]⟩, update_self ..⟩
      rw [update_of_ne hk.ne]
      exact hx.1 k hk
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      simp only [update_idem]
      rw [← hx.2, update_eq_self]
    · intro x hx
      rw [Finset.mem_coe, mem_pas, Finset.mem_singleton] at hx
      simp only [update_idem]
      rw [← hx.2, update_eq_self]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]

theorem mierz_pas (j : Fin d) (z : Fin d → ZMod m) (B : Finset (ZMod m)) :
    Mierz ((j : ℕ) + 1) fun x => x ∈ pas j z B := by
  intro x y hy
  rw [mem_kom] at hy
  change (y ∈ pas j z B) = (x ∈ pas j z B)
  refine propext ?_
  rw [mem_pas, mem_pas, hy j (Nat.lt_succ_self _)]
  refine and_congr_left' (forall₂_congr fun k hk => ?_)
  rw [hy k (Nat.lt_succ_of_lt hk)]

theorem mem_S_full {Q : Kafel d m} (hQ : Q.h = 0) {x : Fin d → ZMod m} :
    x ∈ Q.S ↔ ∀ k, k < Q.j → x k = Q.z k := by
  rw [Kafel.mem_S]
  refine and_iff_left ?_
  have hi : Q.i = 0 := by
    obtain ⟨u, hu⟩ := Q.hne
    rw [← mem_arc.1 hu, hQ]
    exact idx_zero _
  rw [mem_arc, hQ, hi]
  exact idx_zero _

theorem mierz_full {Q : Kafel d m} (hQ : Q.h = 0) : Mierz (Q.j : ℕ) fun x => x ∈ Q.S := by
  intro x y hy
  rw [mem_kom] at hy
  change (y ∈ Q.S) = (x ∈ Q.S)
  refine propext ?_
  rw [mem_S_full hQ, mem_S_full hQ]
  refine forall₂_congr fun k hk => ?_
  rw [hy k hk]

/-! ## Power means -/

theorem srednia {ι : Type*} (A : Finset ι) (v : ι → ℝ) (hv : ∀ x ∈ A, 0 ≤ v x) {α t : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) (ht : 0 ≤ t) (h : t ^ α * A.card < ∑ x ∈ A, v x ^ α) :
    t * A.card < ∑ x ∈ A, v x := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp at h
  by_contra hle
  rw [not_lt] at hle
  have hN : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 hne
  have hJ := (Real.concaveOn_rpow h0 h1).le_map_sum (t := A) (w := fun _ => (A.card : ℝ)⁻¹)
    (p := v) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']) hv
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  have h2 : (A.card : ℝ)⁻¹ * ∑ x ∈ A, v x ≤ t := by
    rw [inv_mul_le_iff₀ hN, mul_comm]
    exact hle
  have h3 : ((A.card : ℝ)⁻¹ * ∑ x ∈ A, v x) ^ α ≤ t ^ α :=
    Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg hv)) h2 h0
  have h4 := hJ.trans h3
  rw [inv_mul_le_iff₀ hN, mul_comm] at h4
  exact absurd h (not_lt.2 h4)

theorem sq_rpow_half (a q : ℝ) (ha : 0 ≤ a) : (a ^ 2) ^ (q / 2) = a ^ q := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  congr 1
  push_cast
  ring

/-! ## Decompositions into trees -/

/-- `P'` arises from `P` by removing lower sets. -/
def Gora (P P' : Finset (Kafel d m)) : Prop :=
  P' ⊆ P ∧ ∀ p ∈ P', ∀ p' ∈ P, p ≤ p' → p' ∈ P'

theorem Gora.wypukly {P P' : Finset (Kafel d m)} (h : Gora P P') (hP : Wypukly P) : Wypukly P' :=
  fun p hp p' hp' q hpq hqp' => h.2 p hp q (hP p (h.1 hp) p' (h.1 hp') q hpq hqp') hpq

theorem Gora.wypukly_sdiff {P P' : Finset (Kafel d m)} (h : Gora P P') (hP : Wypukly P) :
    Wypukly (P \ P') := by
  intro p hp p' hp' q hpq hqp'
  rw [Finset.mem_sdiff] at hp hp' ⊢
  have hq : q ∈ P := hP p hp.1 p' hp'.1 q hpq hqp'
  exact ⟨hq, fun hq' => hp'.2 (h.2 q hq' p' hp'.1 hqp')⟩

theorem Gora.trans {P P1 P2 : Finset (Kafel d m)} (h1 : Gora P P1) (h2 : Gora P1 P2) :
    Gora P P2 :=
  ⟨h2.1.trans h1.1, fun p hp p' hp' hle => h2.2 p hp p' (h1.2 p (h2.1 hp) p' hp' hle) hle⟩

/-- `P \ P'` is a disjoint union of trees with total size of the tops `≤ B`. -/
def Rozbior (P P' : Finset (Kafel d m)) (B : ℝ) : Prop :=
  Gora P P' ∧ ∃ (ι : Type) (_ : Fintype ι) (T : ι → Finset (Kafel d m)) (top : ι → Kafel d m)
    (ξ : ι → Fin d → ZMod m), (∀ i, Drzewo (T i) (top i) (ξ i)) ∧ Pairwise (Disjoint on T) ∧
    (∀ p, p ∈ P ∧ p ∉ P' ↔ ∃ i, p ∈ T i) ∧ ∑ i, ((top i).S.card : ℝ) ≤ B

theorem Rozbior.trans {P P1 P2 : Finset (Kafel d m)} {B1 B2 : ℝ} (h1 : Rozbior P P1 B1)
    (h2 : Rozbior P1 P2 B2) : Rozbior P P2 (B1 + B2) := by
  obtain ⟨g1, ι1, _, T1, top1, ξ1, t1, d1, c1, b1⟩ := h1
  obtain ⟨g2, ι2, _, T2, top2, ξ2, t2, d2, c2, b2⟩ := h2
  have hcross : ∀ i j, Disjoint (T1 i) (T2 j) := by
    intro i j
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact ((c1 p).2 ⟨i, hp⟩).2 ((c2 p).2 ⟨j, hp'⟩).1
  refine ⟨g1.trans g2, ι1 ⊕ ι2, inferInstance, Sum.elim T1 T2, Sum.elim top1 top2,
    Sum.elim ξ1 ξ2, ?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    exacts [t1 i, t2 i]
  · rintro (i | i) (j | j) hij
    · exact d1 fun h => hij (congrArg _ h)
    · exact hcross i j
    · exact (hcross j i).symm
    · exact d2 fun h => hij (congrArg _ h)
  · intro p
    constructor
    · rintro ⟨hp, hp2⟩
      by_cases h : p ∈ P1
      · obtain ⟨i, hi⟩ := (c2 p).1 ⟨h, hp2⟩
        exact ⟨Sum.inr i, hi⟩
      · obtain ⟨i, hi⟩ := (c1 p).1 ⟨hp, h⟩
        exact ⟨Sum.inl i, hi⟩
    · rintro ⟨i | i, hi⟩
      · have := (c1 p).2 ⟨i, hi⟩
        exact ⟨this.1, fun h => this.2 (g2.1 h)⟩
      · have := (c2 p).2 ⟨i, hi⟩
        exact ⟨g1.1 this.1, this.2⟩
  · rw [Fintype.sum_sum_type]
    exact add_le_add b1 b2

/-- Successively removing from a convex `P` the lower sets of the tops `top i` gives trees. -/
theorem z_wierzcholkow {P : Finset (Kafel d m)} (hP : Wypukly P) {ι : Type} [Fintype ι]
    (top : ι → Kafel d m) (ξ : ι → Fin d → ZMod m) (hξ : ∀ i, ξ i ∈ (top i).om) {B : ℝ}
    (hB : ∑ i, ((top i).S.card : ℝ) ≤ B) :
    ∃ P', Rozbior P P' B ∧ ∀ p, p ∈ P' ↔ p ∈ P ∧ ∀ i, ¬ p ≤ top i := by
  classical
  set P' := P.filter fun p => ∀ i, ¬ p ≤ top i with hP'
  have hmem : ∀ p, p ∈ P' ↔ p ∈ P ∧ ∀ i, ¬ p ≤ top i := fun p => by
    rw [hP', Finset.mem_filter]
  set e := Fintype.equivFin ι
  set T : ι → Finset (Kafel d m) := fun i =>
    P.filter fun p => p ≤ top i ∧ ∀ i', e i' < e i → ¬ p ≤ top i' with hT
  have hmemT : ∀ i p, p ∈ T i ↔ p ∈ P ∧ p ≤ top i ∧ ∀ i', e i' < e i → ¬ p ≤ top i' :=
    fun i p => by
      simp only [hT, Finset.mem_filter]
  refine ⟨P', ⟨⟨?_, ?_⟩, ι, inferInstance, T, top, ξ, ?_, ?_, ?_, hB⟩, hmem⟩
  · exact Finset.filter_subset _ _
  · intro p hp p' hp' hle
    exact (hmem p').2 ⟨hp', fun i h => ((hmem p).1 hp).2 i (hle.trans h)⟩
  · intro i
    refine ⟨fun p hp p' hp' q hpq hqp' => ?_, fun p hp => ((hmemT i p).1 hp).2.1, hξ i⟩
    rw [hmemT] at hp hp' ⊢
    exact ⟨hP p hp.1 p' hp'.1 q hpq hqp', hqp'.trans hp'.2.1,
      fun i' hi' h => hp.2.2 i' hi' (hpq.trans h)⟩
  · intro i j hij
    change Disjoint (T i) (T j)
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [hmemT] at hp hp'
    rcases lt_or_gt_of_ne (e.injective.ne hij) with h | h
    · exact hp'.2.2 i h hp.2.1
    · exact hp.2.2 j h hp'.2.1
  · intro p
    constructor
    · rintro ⟨hp, hp'⟩
      have hne : (Finset.univ.filter fun i => p ≤ top i).Nonempty := by
        by_contra h
        refine hp' ((hmem p).2 ⟨hp, fun i hi => h ⟨i, ?_⟩⟩)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ e hne
      rw [Finset.mem_filter] at hi
      refine ⟨i, (hmemT i p).2 ⟨hp, hi.2, fun i' hi' h => ?_⟩⟩
      exact absurd hi' (not_lt.2 (hmin i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))
    · rintro ⟨i, hi⟩
      rw [hmemT] at hi
      exact ⟨hi.1, fun h => ((hmem p).1 h).2 i hi.2.1⟩

/-! ## Step 1: the size `s₁` -/

theorem locf_eq_atom (p : Kafel d m) (f : (Fin d → ZMod m) → ℂ) (x : Fin d → ZMod m) :
    atom p.S ((p.j : ℕ) + 1) p.n f x = if x ∈ p.S then locf f p x else 0 := by
  unfold atom
  split_ifs with hx
  · have hK : x ∈ p.K := p.S_subset_K hx
    rw [← suma_om, locf, ite_eq_left hK]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Kafel.mem_om]
    exact forall_congr' fun k => imp_congr_left (by rw [Fin.lt_def, Nat.succ_le_iff])
  · rfl

theorem sum_norm_atom_S (p : Kafel d m) (f : (Fin d → ZMod m) → ℂ) :
    ∑ x, ‖atom p.S ((p.j : ℕ) + 1) p.n f x‖ ^ 2 = ∑ x ∈ p.S, ‖locf f p x‖ ^ 2 := by
  have h1 : ∀ x, ‖atom p.S ((p.j : ℕ) + 1) p.n f x‖ ^ 2 =
      if x ∈ p.S then ‖locf f p x‖ ^ 2 else 0 := fun x => by
    rw [locf_eq_atom]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_ite_mem, Finset.univ_inter]

theorem krok1 {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) (P : Finset (Kafel d m)) (hP : Wypukly P)
    {τ : ℝ} (hτ : 0 < τ) (f : (Fin d → ZMod m) → ℂ) :
    ∃ P', Rozbior P P' (6 * (τ⁻¹ ^ 2 * ∑ x, ‖f x‖ ^ 2)) ∧
      ∀ p ∈ P', ∑ x ∈ p.Sst, ‖locf f p x‖ ^ q ≤ τ ^ q * p.Sst.card := by
  classical
  set Q : Finset (Kafel d m) :=
    Finset.univ.filter fun p => τ ^ 2 * p.S.card < ∑ x ∈ p.S, ‖locf f p x‖ ^ 2 with hQ
  set M : Finset (Kafel d m) := Q.filter fun p => Maximal (· ∈ Q) p with hM
  clear_value M
  clear_value Q
  -- sum over the tops from Bessel's inequality
  have hbes : ∑ p ∈ M, (p.S.card : ℝ) ≤ τ⁻¹ ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
    have horth : ∀ p ∈ M, ∀ p' ∈ M, p ≠ p' → (p.j : ℕ) ≤ p'.j →
        ∑ x, conj (atom p.S ((p.j : ℕ) + 1) p.n f x) *
          atom p'.S ((p'.j : ℕ) + 1) p'.n f x = 0 := by
      intro p hp p' hp' hne hj
      refine atom_orth (by omega) (mierz_pas _ _ _) (mierz_pas _ _ _) ?_ f
      by_contra hcon
      rw [not_or, not_exists] at hcon
      obtain ⟨hS, hn⟩ := hcon
      have hS' : (p.S ∩ p'.S).Nonempty := by
        rwa [Finset.disjoint_iff_inter_eq_empty, ← ne_eq, Finset.ne_empty_iff_nonempty] at hS
      have hom : (p.om ∩ p'.om).Nonempty := by
        refine ⟨p.n, Finset.mem_inter.2 ⟨p.n_mem_om, Kafel.mem_om.2 fun k hk => ?_⟩⟩
        by_contra h
        exact hn k ⟨Nat.succ_le_of_lt (Fin.lt_def.1 hk), h⟩
      rw [hM, Finset.mem_filter] at hp hp'
      rcases p.comparable p' hS' hom with h | h
      · exact hne (le_antisymm h (hp.2.2 hp'.1 h))
      · exact hne (le_antisymm (hp'.2.2 hp.1 h) h)
    have horth' : ∀ p ∈ M, ∀ p' ∈ M, p ≠ p' →
        ∑ x, conj (atom p.S ((p.j : ℕ) + 1) p.n f x) *
          atom p'.S ((p'.j : ℕ) + 1) p'.n f x = 0 := by
      intro p hp p' hp' hne
      rcases le_total (p.j : ℕ) p'.j with h | h
      · exact horth p hp p' hp' hne h
      · have h1 := congrArg conj (horth p' hp' p hp hne.symm h)
        rw [map_sum, map_zero] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul, Complex.conj_conj, mul_comm]
    have h1 := bessel M (fun p => atom p.S ((p.j : ℕ) + 1) p.n f) f horth'
      fun p _ => atom_proj (mierz_pas _ _ _) _ _
    have h2 : τ ^ 2 * ∑ p ∈ M, (p.S.card : ℝ) ≤
        ∑ p ∈ M, ∑ x, ‖atom p.S ((p.j : ℕ) + 1) p.n f x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [sum_norm_atom_S]
      rw [hM, Finset.mem_filter, hQ, Finset.mem_filter] at hp
      exact hp.1.2.le
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
    exact h2.trans h1
  -- the tops of the three neighbouring arcs
  have hmk : ∀ a : ↥M × Fin 3, ∃ top : Kafel d m, top.om = a.1.1.om ∧ top.S.card ≤ 2 * a.1.1.S.card ∧
      ((arc m a.1.1.h (nb a.1.1.h a.1.1.i a.2)).Nonempty →
        top.S = pas a.1.1.j a.1.1.z (arc m a.1.1.h (nb a.1.1.h a.1.1.i a.2))) := by
    rintro ⟨⟨p, _⟩, c⟩
    by_cases hne : (arc m p.h (nb p.h p.i c)).Nonempty
    · obtain ⟨p', hj, hz, hn, _, harc⟩ := exists_zmien p _ _ hne
      have hS : p'.S = pas p.j p.z (arc m p.h (nb p.h p.i c)) := by
        rw [S_eq_pas, hj, hz, harc]
      refine ⟨p', ?_, ?_, fun _ => hS⟩
      · unfold Kafel.om
        rw [hj, hn]
      · change p'.S.card ≤ 2 * p.S.card
        rw [hS, S_eq_pas, card_pas, card_pas p.j p.z (arc m p.h p.i), ← mul_assoc]
        exact Nat.mul_le_mul_right _ (card_arc_le p.hne)
    · exact ⟨p, rfl, show p.S.card ≤ 2 * p.S.card by omega, fun h => absurd h hne⟩
  choose top htom htc htS using hmk
  have hsum : ∑ a, ((top a).S.card : ℝ) ≤ 6 * (τ⁻¹ ^ 2 * ∑ x, ‖f x‖ ^ 2) := by
    have h1 : ∑ a, ((top a).S.card : ℝ) ≤ ∑ a : ↥M × Fin 3, 2 * (a.1.1.S.card : ℝ) :=
      Finset.sum_le_sum fun a _ => by exact_mod_cast htc a
    have h2 : ∑ a : ↥M × Fin 3, 2 * (a.1.1.S.card : ℝ) = 6 * ∑ p ∈ M, (p.S.card : ℝ) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_coe_sort M]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hbes (by norm_num))
  obtain ⟨P', hR, hmem⟩ := z_wierzcholkow hP top (fun a => a.1.1.n)
    (fun a => by rw [htom a]; exact a.1.1.n_mem_om) hsum
  refine ⟨P', hR, fun p hp => ?_⟩
  by_contra hbig
  rw [not_le] at hbig
  have hpP := (hmem p).1 hp
  have hpi : p.i < 2 ^ p.h := by
    obtain ⟨u, hu⟩ := p.hne
    rw [← mem_arc.1 hu]
    exact idx_lt _ _
  -- one of the three arcs has a large average
  have h3 : ∃ c : Fin 3, τ ^ q * (pas p.j p.z (arc m p.h (nb p.h p.i c))).card <
      ∑ x ∈ pas p.j p.z (arc m p.h (nb p.h p.i c)), ‖locf f p x‖ ^ q := by
    by_contra hall
    rw [not_exists] at hall
    set I : Finset ℕ := Finset.univ.image (nb p.h p.i)
    have hdis : (I : Set ℕ).PairwiseDisjoint fun k => pas p.j p.z (arc m p.h k) := by
      intro a _ b _ hab
      change Disjoint (pas p.j p.z (arc m p.h a)) (pas p.j p.z (arc m p.h b))
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact hab ((mem_arc.1 (mem_pas.1 hx).2).symm.trans (mem_arc.1 (mem_pas.1 hx').2))
    have hSst : p.Sst = I.biUnion fun k => pas p.j p.z (arc m p.h k) := by
      ext x
      rw [Kafel.mem_Sst, mem_arcStar_iff_nb, Finset.mem_biUnion]
      constructor
      · rintro ⟨h1, c, hc⟩
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c),
          mem_pas.2 ⟨h1, mem_arc.2 hc⟩⟩
      · rintro ⟨k, hk, hx⟩
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hk
        exact ⟨(mem_pas.1 hx).1, c, mem_arc.1 (mem_pas.1 hx).2⟩
    refine absurd hbig (not_lt.2 ?_)
    rw [hSst, Finset.sum_biUnion hdis, Finset.card_biUnion hdis, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hk
    exact not_lt.1 (hall c)
  obtain ⟨c, hc⟩ := h3
  have hne : (arc m p.h (nb p.h p.i c)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : pas p.j p.z (arc m p.h (nb p.h p.i c)) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      rw [mem_pas, h] at hx
      exact absurd hx.2 (Finset.notMem_empty _)
    rw [this] at hc
    simp at hc
  obtain ⟨p', hj', hz', hn', hh', harc'⟩ := exists_zmien p _ _ hne
  have hS' : p'.S = pas p.j p.z (arc m p.h (nb p.h p.i c)) := by rw [S_eq_pas, hj', hz', harc']
  have hom' : p'.om = p.om := by
    unfold Kafel.om
    rw [hj', hn']
  have hloc : locf f p' = locf f p := by
    have hK : p'.K = p.K := by
      unfold Kafel.K
      rw [hj', hz']
    funext x
    unfold locf
    rw [hK, hom']
  have hp'Q : p' ∈ Q := by
    rw [hQ, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hloc, hS']
    refine srednia _ (fun x => ‖locf f p x‖ ^ 2) (fun _ _ => by positivity)
      (α := q / 2) (by linarith) (by linarith) (by positivity) ?_
    rw [sq_rpow_half τ q hτ.le]
    simpa only [sq_rpow_half _ q (norm_nonneg _)] using hc
  obtain ⟨b, hp'b, hb⟩ := Q.exists_le_maximal hp'Q
  have hbM : b ∈ M := by
    rw [hM, Finset.mem_filter]
    exact ⟨hb.1, hb⟩
  have hbom : b.om ⊆ p.om := hom' ▸ hp'b.2
  have hbj : (b.j : ℕ) ≤ p.j := by
    have := Kafel.j_le hp'b
    rw [hj'] at this
    exact Fin.le_def.1 this
  -- `p` lies below one of the removed tops
  have hfin : ∃ c' : Fin 3, (arc m b.h (nb b.h b.i c')).Nonempty ∧
      p.S ⊆ pas b.j b.z (arc m b.h (nb b.h b.i c')) := by
    obtain ⟨x1, hx1⟩ := p'.S_nonempty
    have hx1b := hp'b.1 hx1
    rw [hS', mem_pas] at hx1
    rcases hbj.lt_or_eq with hlt | heq
    · refine ⟨0, b.hne, fun y hy => ?_⟩
      change y ∈ b.S
      rw [Kafel.mem_S] at hy hx1b ⊢
      have h1 : ∀ k : Fin d, k ≤ b.j → y k = x1 k := fun k hk => by
        have hk' : k < p.j := Fin.lt_def.2 (lt_of_le_of_lt (Fin.le_def.1 hk) hlt)
        rw [hy.1 k hk', hx1.1 k hk']
      exact ⟨fun k hk => (h1 k hk.le).trans (hx1b.1 k hk), by rw [h1 _ le_rfl]; exact hx1b.2⟩
    · have hje : p'.j = b.j := by
        rw [hj']
        exact (Fin.ext heq).symm
      have harc : arc m p'.h p'.i ⊆ arc m b.h b.i := Kafel.arc_subset_of hje hp'b.1
      have hhb : b.h ≤ p.h := (Kafel.h_le_of hje hp'b.1).trans hh'
      have hz : p.z = b.z := by
        have h1 := Kafel.z_eq hje (p'.S_subset_K p'.S_nonempty.choose_spec)
          (b.S_subset_K (hp'b.1 p'.S_nonempty.choose_spec))
        rwa [hz'] at h1
      obtain ⟨u, hu⟩ := hne
      have hub : u ∈ arc m b.h b.i := harc (harc' ▸ hu)
      have hstar := arcStar_mono hhb hu hub
      obtain ⟨v, hv⟩ := p.hne
      have hvstar : v ∈ arcStar m p.h (nb p.h p.i c) := mem_arcStar_nb hpi c hv
      obtain ⟨c', hc'⟩ := mem_arcStar_iff_nb.1 (hstar hvstar)
      refine ⟨c', ⟨v, mem_arc.2 hc'⟩, fun y hy => ?_⟩
      rw [Kafel.mem_S] at hy
      rw [mem_pas]
      have hjj : b.j = p.j := Fin.ext heq
      rw [hjj, ← hz]
      exact ⟨hy.1, arc_nested hhb hv (mem_arc.2 hc') hy.2⟩
  obtain ⟨c', hc'ne, hsub⟩ := hfin
  have hcontra := hpP.2 (⟨b, hbM⟩, c')
  refine hcontra (Kafel.le_def.2 ⟨?_, ?_⟩)
  · rw [htS (⟨b, hbM⟩, c') hc'ne]
    exact hsub
  · rw [htom (⟨b, hbM⟩, c')]
    exact hbom

/-! ## Steps 2 and 3: the size `s₂` -/

section Krok2

variable (R : ℕ → ℕ → Prop) [DecidableRel R]

/-- `Δ_j^{ξ,R} f`: the sum over `γ` agreeing with `ξ` at the positions `> j`, with `R γ_j ξ_j`. -/
def Dg (f : (Fin d → ZMod m) → ℂ) (ξ : Fin d → ZMod m) (j : Fin d) (x : Fin d → ZMod m) : ℂ :=
  ∑ γ with (∀ k, j < k → γ k = ξ k) ∧ R (γ j).val (ξ j).val, hatF f γ * chF d m γ x

theorem Dg_eq (f : (Fin d → ZMod m) → ℂ) (ξ : Fin d → ZMod m) (j : Fin d) (x : Fin d → ZMod m) :
    Dg R f ξ j x = ∑ σ ∈ Finset.univ.filter (fun σ : ZMod m => R σ.val (ξ j).val),
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin d → ZMod m =>
          ∀ k : Fin d, (j : ℕ) ≤ (k : ℕ) → γ k = update ξ j σ k),
        hatF f γ * chF d m γ x := by
  unfold Dg
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : Fin d → ZMod m => γ j)
    (t := Finset.univ.filter fun σ : ZMod m => R σ.val (ξ j).val)]
  · refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr ?_ fun _ _ => rfl
    rw [Finset.mem_filter] at hσ
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, rfl⟩ k hk
      rcases (Fin.le_def.2 hk).eq_or_lt with rfl | hk'
      · rw [update_self]
      · rw [update_of_ne hk'.ne', h1 k hk']
    · intro h
      have hj : γ j = σ := by rw [h j le_rfl, update_self]
      refine ⟨⟨fun k hk => ?_, hj ▸ hσ.2⟩, hj⟩
      rw [h k (Fin.le_def.1 hk.le), update_of_ne hk.ne']
  · intro γ hγ
    rw [Finset.mem_filter] at hγ ⊢
    exact ⟨Finset.mem_univ _, hγ.2.2⟩

/-- A pair `(p₀, ξ)` for which the expression in the definition of `s₂` exceeds `τ`. -/
def Zly (q τ : ℝ) (f : (Fin d → ZMod m) → ℂ) (P : Finset (Kafel d m)) (p₀ : Kafel d m)
    (ξ : Fin d → ZMod m) : Prop :=
  ξ ∈ p₀.om ∧ τ ^ q * p₀.S.card <
    ∑ x ∈ p₀.S, (∑ j ∈ poziomy P p₀ ξ x, ‖Dg R f ξ j x‖ ^ 2) ^ (q / 2)

variable {R} {q τ : ℝ} {f : (Fin d → ZMod m) → ℂ}

theorem Zly.mono (hq0 : 0 < q) {P P' : Finset (Kafel d m)} (hPP : P ⊆ P') {p₀ : Kafel d m}
    {ξ : Fin d → ZMod m} (h : Zly R q τ f P p₀ ξ) : Zly R q τ f P' p₀ ξ := by
  refine ⟨h.1, h.2.trans_le (Finset.sum_le_sum fun x _ => ?_)⟩
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by linarith)
  intro j hj
  simp only [poziomy, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  obtain ⟨p, hp, h'⟩ := hj
  exact ⟨p, hPP hp, h'⟩

/-- Bessel's inequality for the trees selected in Step 2. -/
theorem suma_wierzch {L : Type*} [LinearOrder L] (κ : (Fin d → ZMod m) → L)
    (hκ : ∀ (γ γ' : Fin d → ZMod m) (j : Fin d), (∀ k, j < k → γ k = γ' k) →
      R (γ j).val (γ' j).val → κ γ < κ γ')
    (hq0 : 0 < q) (hq2 : q ≤ 2) (hτ : 0 < τ) {ι : Type} [Fintype ι]
    (T : ι → Finset (Kafel d m)) (top : ι → Kafel d m) (ξ : ι → Fin d → ZMod m)
    (htree : ∀ i, Drzewo (T i) (top i) (ξ i)) (hdisj : Pairwise (Disjoint on T))
    (hviol : ∀ i, Zly R q τ f (T i) (top i) (ξ i))
    (hord : ∀ i i', κ (ξ i) < κ (ξ i') → ∀ Q ∈ T i', ¬ Q ≤ top i) :
    ∑ i, ((top i).S.card : ℝ) ≤ τ⁻¹ ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  classical
  set F : ι → Finset (Kafel d m) := fun i => (T i).filter fun Q => Q.h = 0 ∧ ξ i ∈ Q.om with hF
  set s : Finset (Σ _ : ι, Σ _ : Kafel d m, ZMod m) := Finset.univ.sigma fun i =>
    (F i).sigma fun Q => Finset.univ.filter fun σ : ZMod m => R σ.val (ξ i Q.j).val with hs
  set g : (Σ _ : ι, Σ _ : Kafel d m, ZMod m) → (Fin d → ZMod m) → ℂ := fun a =>
    atom a.2.1.S a.2.1.j (update (ξ a.1) a.2.1.j a.2.2) f with hg
  have hmemF : ∀ i Q, Q ∈ F i ↔ Q ∈ T i ∧ Q.h = 0 ∧ ξ i ∈ Q.om := fun i Q => by
    simp only [hF, Finset.mem_filter]
  have hmems : ∀ a : Σ _ : ι, Σ _ : Kafel d m, ZMod m,
      a ∈ s ↔ a.2.1 ∈ F a.1 ∧ R a.2.2.val (ξ a.1 a.2.1.j).val := fun a => by
    simp only [hs, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
  have key : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a.2.1.j ≤ b.2.1.j → ∑ x, conj (g a x) * g b x = 0 := by
    rintro ⟨i, Q, σ⟩ ha ⟨i', Q', σ'⟩ hb hab hj
    rw [hmems, hmemF] at ha hb
    obtain ⟨⟨hQT, hQh, hQξ⟩, hσ⟩ := ha
    obtain ⟨⟨hQ'T, hQ'h, hQ'ξ⟩, hσ'⟩ := hb
    simp only at hj hQT hQh hQξ hσ hQ'T hQ'h hQ'ξ hσ'
    refine atom_orth (Fin.le_def.1 hj) (mierz_full hQh) (mierz_full hQ'h) ?_ f
    by_contra hcon
    rw [not_or, not_exists] at hcon
    obtain ⟨hmeet, heq⟩ := hcon
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 hmeet
    have heq' : ∀ k : Fin d, Q'.j ≤ k →
        update (ξ i) Q.j σ k = update (ξ i') Q'.j σ' k := fun k hk =>
      by_contra fun h => heq k ⟨Fin.le_def.1 hk, h⟩
    rcases hj.eq_or_lt with hje | hlt
    · have hσσ : σ = σ' := by
        have h1 := heq' Q'.j le_rfl
        rwa [update_self, ← hje, update_self] at h1
      have hagree : ∀ k, Q.j < k → ξ i k = ξ i' k := fun k hk => by
        have h1 := heq' k (hje ▸ hk.le)
        rwa [update_of_ne hk.ne', update_of_ne (show k ≠ Q'.j by rw [← hje]; exact hk.ne')] at h1
      have hξQ' : ξ i ∈ Q'.om := Kafel.mem_om.2 fun k hk =>
        (hagree k (hje ▸ hk)).trans (Kafel.mem_om.1 hQ'ξ k hk)
      have hz : Q.z = Q'.z := Kafel.z_eq hje (Q.S_subset_K hx) (Q'.S_subset_K hx')
      have hn : Q.n = Q'.n := Kafel.n_eq hje hQξ hξQ'
      have hQQ : Q = Q' := by
        refine Kafel.ext_sets ?_ ?_
        · ext y
          rw [mem_S_full hQh, mem_S_full hQ'h, hje, hz]
        · unfold Kafel.om
          rw [hje, hn]
      have hii : i = i' := by
        by_contra h
        exact Finset.disjoint_left.1 (hdisj h) hQT (hQQ ▸ hQ'T)
      subst hQQ hii hσσ
      exact hab rfl
    · have hSS : Q'.S ⊆ Q.S := by
        intro y hy
        rw [mem_S_full hQh] at hx ⊢
        rw [mem_S_full hQ'h] at hx' hy
        intro k hk
        rw [hy k (hk.trans hlt), ← hx' k (hk.trans hlt), hx k hk]
      have hom : Q.om ⊆ Q'.om := by
        intro γ hγ
        refine Kafel.mem_om.2 fun k hk => ?_
        have h1 := heq' k hk.le
        rw [update_of_ne (hlt.trans hk).ne', update_of_ne hk.ne'] at h1
        rw [Kafel.mem_om.1 hγ k (hlt.trans hk), ← Kafel.mem_om.1 hQξ k (hlt.trans hk), h1,
          Kafel.mem_om.1 hQ'ξ k hk]
      have hQ'Q : Q' ≤ Q := ⟨hSS, hom⟩
      have hQtop : Q ≤ top i := (htree i).2.1 Q hQT
      have h1 : ξ i Q'.j = σ' := by
        have h2 := heq' Q'.j le_rfl
        rwa [update_of_ne hlt.ne', update_self] at h2
      have h2 : κ (ξ i) < κ (ξ i') := by
        refine hκ _ _ Q'.j (fun k hk => ?_) (h1 ▸ hσ')
        have h3 := heq' k hk.le
        rwa [update_of_ne (hlt.trans hk).ne', update_of_ne hk.ne'] at h3
      exact hord i i' h2 Q' hQ'T (hQ'Q.trans hQtop)
  have horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∑ x, conj (g a x) * g b x = 0 := by
    intro a ha b hb hab
    rcases le_total a.2.1.j b.2.1.j with h | h
    · exact key a ha b hb hab h
    · have h1 := congrArg conj (key b hb a ha hab.symm h)
      rw [map_sum, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, Complex.conj_conj, mul_comm]
  have hbes := bessel s g f horth fun a ha => by
    rw [hmems, hmemF] at ha
    exact atom_proj (mierz_full ha.1.2.1) _ _
  have hlow : ∀ i, τ ^ 2 * ((top i).S.card : ℝ) ≤
      ∑ Q ∈ F i, ∑ σ ∈ Finset.univ.filter (fun σ : ZMod m => R σ.val (ξ i Q.j).val),
        ∑ x, ‖g ⟨i, Q, σ⟩ x‖ ^ 2 := by
    intro i
    have h1 : τ ^ 2 * ((top i).S.card : ℝ) <
        ∑ x ∈ (top i).S, ∑ j ∈ poziomy (T i) (top i) (ξ i) x, ‖Dg R f (ξ i) j x‖ ^ 2 := by
      refine srednia _ _ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (α := q / 2) (by linarith) (by linarith) (by positivity) ?_
      rw [sq_rpow_half τ q hτ.le]
      exact (hviol i).2
    refine h1.le.trans (le_of_eq ?_)
    have hle : ∀ Q ∈ T i, Q ≤ top i := (htree i).2.1
    have h2 : ∀ x ∈ (top i).S,
        ∑ j ∈ poziomy (T i) (top i) (ξ i) x, ‖Dg R f (ξ i) j x‖ ^ 2 =
          ∑ Q ∈ F i, if x ∈ Q.S then ‖Dg R f (ξ i) Q.j x‖ ^ 2 else 0 := by
      intro x _
      have himg : poziomy (T i) (top i) (ξ i) x =
          ((F i).filter fun Q => x ∈ Q.S).image fun Q => Q.j := by
        ext j
        simp only [poziomy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          hmemF]
        constructor
        · rintro ⟨p, hp, _, hpj, hph, hx, hξ⟩
          exact ⟨p, ⟨⟨hp, hph, hξ⟩, hx⟩, hpj⟩
        · rintro ⟨p, ⟨⟨hp, hph, hξ⟩, hx⟩, hpj⟩
          exact ⟨p, hp, hle p hp, hpj, hph, hx, hξ⟩
      rw [himg, Finset.sum_image, Finset.sum_filter]
      intro Q hQ Q' hQ' hjj
      rw [Finset.mem_coe, Finset.mem_filter, hmemF] at hQ hQ'
      have hjj' : Q.j = Q'.j := hjj
      rw [eq_pelny Q hQ.1.2.1 hQ.2 hQ.1.2.2, eq_pelny Q' hQ'.1.2.1 hQ'.2 hQ'.1.2.2]
      simp only [hjj']
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQ' := (hmemF i Q).1 hQ
    have hsub : Q.S ⊆ (top i).S := (hle Q hQ'.1).1
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
    rw [← pitagoras]
    · have h3 : ∀ x, ‖∑ σ ∈ Finset.univ.filter (fun σ : ZMod m => R σ.val (ξ i Q.j).val),
          g ⟨i, Q, σ⟩ x‖ ^ 2 = if x ∈ Q.S then ‖Dg R f (ξ i) Q.j x‖ ^ 2 else 0 := by
        intro x
        by_cases hx : x ∈ Q.S
        · rw [ite_eq_left hx, Dg_eq]
          congr 2
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [suma_om]
          simp only [hg, atom, ite_eq_left hx]
        · rw [ite_eq_right hx, Finset.sum_eq_zero, norm_zero, zero_pow two_ne_zero]
          intro σ _
          simp only [hg, atom, ite_eq_right hx]
      rw [Finset.sum_congr rfl fun x _ => h3 x, Finset.sum_ite_mem, Finset.univ_inter]
    · intro σ hσ σ' hσ' hne
      rw [Finset.mem_filter] at hσ hσ'
      refine horth ⟨i, Q, σ⟩ ((hmems _).2 ⟨hQ, hσ.2⟩) ⟨i, Q, σ'⟩ ((hmems _).2 ⟨hQ, hσ'.2⟩) ?_
      intro h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
      exact hne h
  have htot : τ ^ 2 * ∑ i, ((top i).S.card : ℝ) ≤ ∑ a ∈ s, ∑ x, ‖g a x‖ ^ 2 := by
    rw [Finset.mul_sum, hs, Finset.sum_sigma]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_sigma]
    exact hlow i
  rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
  exact htot.trans hbes

/-- Greedy selection of trees: always with the smallest `κ ξ`. -/
theorem iteracja {L : Type*} [LinearOrder L] (κ : (Fin d → ZMod m) → L) (hq0 : 0 < q)
    (hτ : 0 ≤ τ) (P : Finset (Kafel d m)) (hP : Wypukly P) :
    ∃ P', Gora P P' ∧ (∀ p₀ ξ, ¬ Zly R q τ f P' p₀ ξ) ∧
      ∃ (ι : Type) (_ : Fintype ι) (T : ι → Finset (Kafel d m)) (top : ι → Kafel d m)
        (ξ : ι → Fin d → ZMod m), (∀ i, Drzewo (T i) (top i) (ξ i)) ∧
        Pairwise (Disjoint on T) ∧ (∀ p, p ∈ P ∧ p ∉ P' ↔ ∃ i, p ∈ T i) ∧
        (∀ i, Zly R q τ f P (top i) (ξ i)) ∧ (∀ i, Zly R q τ f (T i) (top i) (ξ i)) ∧
        (∀ i i', κ (ξ i) < κ (ξ i') → ∀ Q ∈ T i', ¬ Q ≤ top i) := by
  classical
  induction P using Finset.strongInduction with
  | _ P ih => ?_
  by_cases hex : ∃ p₀ ξ, Zly R q τ f P p₀ ξ
  swap
  · refine ⟨P, ⟨subset_rfl, fun _ _ p' hp' _ => hp'⟩, fun p₀ ξ h => hex ⟨p₀, ξ, h⟩,
      Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun i => i.elim,
      fun i => i.elim, fun p => ?_, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩
    exact ⟨fun h => absurd h.1 h.2, fun ⟨i, _⟩ => i.elim⟩
  obtain ⟨p₁, ξ₁, h₁⟩ := hex
  set Z : Finset (Kafel d m × (Fin d → ZMod m)) :=
    Finset.univ.filter fun a => Zly R q τ f P a.1 a.2 with hZ
  obtain ⟨⟨p₀, ξ₀⟩, h0, hmin⟩ := Finset.exists_min_image Z (fun a => κ a.2)
    ⟨(p₁, ξ₁), by rw [hZ, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h₁⟩⟩
  rw [hZ, Finset.mem_filter] at h0
  have h0' : Zly R q τ f P p₀ ξ₀ := h0.2
  set T₀ := P.filter fun p => p ≤ p₀ with hT₀
  set P₁ := P.filter fun p => ¬ p ≤ p₀ with hP₁
  have hgora : Gora P P₁ := by
    refine ⟨Finset.filter_subset _ _, fun p hp p' hp' hle => ?_⟩
    rw [hP₁, Finset.mem_filter] at hp ⊢
    exact ⟨hp', fun h => hp.2 (hle.trans h)⟩
  have hviol₀ : Zly R q τ f T₀ p₀ ξ₀ := by
    refine ⟨h0'.1, h0'.2.trans_le (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))⟩
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [poziomy, Finset.mem_filter, Finset.mem_univ, true_and, hT₀]
    constructor
    · rintro ⟨p, hp, hle, h'⟩
      exact ⟨p, ⟨hp, hle⟩, hle, h'⟩
    · rintro ⟨p, hp, hle, h'⟩
      exact ⟨p, hp.1, hle, h'⟩
  have hT₀ne : T₀.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h2 := hviol₀.2
    rw [h] at h2
    have h3 : ∀ x ∈ p₀.S,
        (∑ j ∈ poziomy ∅ p₀ ξ₀ x, ‖Dg R f ξ₀ j x‖ ^ 2) ^ (q / 2) = 0 := by
      intro x _
      have : poziomy ∅ p₀ ξ₀ x = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
        simp [poziomy] at hj
      rw [this, Finset.sum_empty, Real.zero_rpow (by positivity)]
    rw [Finset.sum_eq_zero h3] at h2
    have h4 : (0 : ℝ) ≤ τ ^ q * p₀.S.card := by
      exact mul_nonneg (Real.rpow_nonneg hτ _) (Nat.cast_nonneg _)
    exact absurd h2 (not_lt.2 h4)
  have hlt : P₁ ⊂ P := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
    obtain ⟨p, hp⟩ := hT₀ne
    rw [hT₀, Finset.mem_filter] at hp
    have h2 : p ∈ P₁ := h.symm ▸ hp.1
    rw [hP₁, Finset.mem_filter] at h2
    exact h2.2 hp.2
  obtain ⟨P', hg, hno, ι, _, T, top, ξ, htree, hdisj, hcov, hvP, hvT, hord⟩ :=
    ih P₁ hlt (hgora.wypukly hP)
  have hTsub : ∀ i, T i ⊆ P₁ := fun i p hp => ((hcov p).2 ⟨i, hp⟩).1
  have hcross : ∀ i, Disjoint T₀ (T i) := by
    intro i
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [hT₀, Finset.mem_filter] at hp
    have h2 := hTsub i hp'
    rw [hP₁, Finset.mem_filter] at h2
    exact h2.2 hp.2
  refine ⟨P', hgora.trans hg, hno, Option ι, inferInstance, fun o => o.elim T₀ T,
    fun o => o.elim p₀ top, fun o => o.elim ξ₀ ξ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · refine ⟨fun p hp p' hp' x hpx hxp' => ?_, fun p hp => (Finset.mem_filter.1 hp).2, h0'.1⟩
      change p ∈ T₀ at hp
      change p' ∈ T₀ at hp'
      change x ∈ T₀
      rw [hT₀, Finset.mem_filter] at hp hp' ⊢
      exact ⟨hP p hp.1 p' hp'.1 x hpx hxp', hxp'.trans hp'.2⟩
    · exact htree i
  · rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact hcross j
    · exact (hcross i).symm
    · exact hdisj fun h => hij (congrArg _ h)
  · intro p
    constructor
    · rintro ⟨hp, hp'⟩
      by_cases h : p ≤ p₀
      · exact ⟨none, Finset.mem_filter.2 ⟨hp, h⟩⟩
      · obtain ⟨i, hi⟩ := (hcov p).1 ⟨Finset.mem_filter.2 ⟨hp, h⟩, hp'⟩
        exact ⟨some i, hi⟩
    · rintro ⟨_ | i, hi⟩
      · change p ∈ T₀ at hi
        rw [hT₀, Finset.mem_filter] at hi
        refine ⟨hi.1, fun h => ?_⟩
        have h2 := hg.1 h
        rw [hP₁, Finset.mem_filter] at h2
        exact h2.2 hi.2
      · have h2 := (hcov p).2 ⟨i, hi⟩
        exact ⟨hgora.1 h2.1, h2.2⟩
  · rintro (_ | i)
    · exact h0'
    · exact (hvP i).mono hq0 hgora.1
  · rintro (_ | i)
    · exact hviol₀
    · exact hvT i
  · rintro (_ | i) (_ | i') hlt' Q hQ
    · exact absurd hlt' (lt_irrefl _)
    · change Q ∈ T i' at hQ
      have h2 := hTsub i' hQ
      rw [hP₁, Finset.mem_filter] at h2
      exact h2.2
    · have h2 : Zly R q τ f P (top i) (ξ i) := (hvP i).mono hq0 hgora.1
      have h3 := hmin (top i, ξ i) (by rw [hZ, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h2⟩)
      exact absurd hlt' (not_lt.2 h3)
    · exact hord i i' hlt' Q hQ

theorem krok2 {L : Type*} [LinearOrder L] (κ : (Fin d → ZMod m) → L)
    (hκ : ∀ (γ γ' : Fin d → ZMod m) (j : Fin d), (∀ k, j < k → γ k = γ' k) →
      R (γ j).val (γ' j).val → κ γ < κ γ')
    (hq0 : 0 < q) (hq2 : q ≤ 2) (hτ : 0 < τ) (P : Finset (Kafel d m)) (hP : Wypukly P) :
    ∃ P', Rozbior P P' (τ⁻¹ ^ 2 * ∑ x, ‖f x‖ ^ 2) ∧ ∀ p₀ ξ, ¬ Zly R q τ f P' p₀ ξ := by
  obtain ⟨P', hg, hno, ι, _, T, top, ξ, htree, hdisj, hcov, _, hvT, hord⟩ :=
    iteracja (R := R) (τ := τ) (f := f) κ hq0 hτ.le P hP
  exact ⟨P', ⟨hg, ι, inferInstance, T, top, ξ, htree, hdisj, hcov,
    suma_wierzch κ hκ hq0 hq2 hτ T top ξ htree hdisj hvT hord⟩, hno⟩

end Krok2

/-! ## Keys on frequencies -/

/-- The digits ordered from the most significant one (the last). -/
def klucz (γ : Fin d → ZMod m) : Lex (Fin d → ℕ) := toLex fun k => (γ k.rev).val

theorem klucz_lt (γ γ' : Fin d → ZMod m) (j : Fin d) (h : ∀ k, j < k → γ k = γ' k)
    (hj : (γ j).val < (γ' j).val) : klucz γ < klucz γ' := by
  refine ⟨j.rev, fun k hk => ?_, ?_⟩
  · have : j < k.rev := Fin.lt_rev_iff.2 hk
    exact congrArg ZMod.val (h _ this)
  · change (γ j.rev.rev).val < (γ' j.rev.rev).val
    rwa [Fin.rev_rev]

end Wybor

open Wybor

variable {d m : ℕ} [NeZero m]

theorem SizeLE.mono {q σ : ℝ} (hq0 : 0 ≤ q) {P P' : Finset (Kafel d m)}
    {f : (Fin d → ZMod m) → ℂ} (h : SizeLE q P' f σ) (hPP : P ⊆ P') : SizeLE q P f σ := by
  have hsub : ∀ (p₀ : Kafel d m) (ξ x : Fin d → ZMod m),
      poziomy P p₀ ξ x ⊆ poziomy P' p₀ ξ x := by
    intro p₀ ξ x j hj
    simp only [poziomy, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨p, hp, h'⟩ := hj
    exact ⟨p, hPP hp, h'⟩
  have hmono : ∀ (p₀ : Kafel d m) (ξ : Fin d → ZMod m) (c : Fin d → (Fin d → ZMod m) → ℂ),
      ∑ x ∈ p₀.S, (∑ j ∈ poziomy P p₀ ξ x, ‖c j x‖ ^ 2) ^ (q / 2) ≤
        ∑ x ∈ p₀.S, (∑ j ∈ poziomy P' p₀ ξ x, ‖c j x‖ ^ 2) ^ (q / 2) := by
    intro p₀ ξ c
    refine Finset.sum_le_sum fun x _ => ?_
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub _ _ _) fun _ _ _ => by positivity)
      (by linarith)
  exact ⟨fun p hp => h.1 p (hPP hp),
    fun p₀ ξ hξ => (hmono p₀ ξ _).trans (h.2.1 p₀ ξ hξ),
    fun p₀ ξ hξ => (hmono p₀ ξ _).trans (h.2.2 p₀ ξ hξ)⟩

/-- **Lemma 5.2** (selection of trees by size). The assumption `0 < q` is needed. -/
theorem wybor {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) (P : Finset (Kafel d m)) (hP : Wypukly P)
    {τ : ℝ} (hτ : 0 < τ) (f : (Fin d → ZMod m) → ℂ) :
    ∃ P' ⊆ P, Wypukly P' ∧ Wypukly (P \ P') ∧ SizeLE q P' f τ ∧
      ∃ (n : ℕ) (Tr : Fin n → Finset (Kafel d m)) (pT : Fin n → Kafel d m)
        (ξ : Fin n → Fin d → ZMod m),
        (∀ k, Drzewo (Tr k) (pT k) (ξ k)) ∧ Pairwise (Disjoint on Tr) ∧
        P \ P' = Finset.univ.biUnion Tr ∧
        ∑ k, ((pT k).S.card : ℝ) ≤ 9 * τ⁻¹ ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  obtain ⟨P1, R1, s1⟩ := krok1 hq0 hq2 P hP hτ f
  have hP1 : Wypukly P1 := R1.1.wypukly hP
  obtain ⟨P2, R2, s2⟩ := krok2 (R := fun a b => a < b) (f := f) klucz
    (fun γ γ' j h hj => klucz_lt γ γ' j h hj) hq0 hq2 hτ P1 hP1
  have hP2 : Wypukly P2 := R2.1.wypukly hP1
  obtain ⟨P3, R3, s3⟩ := krok2 (R := fun a b => b < a) (f := f)
    (fun γ => OrderDual.toDual (klucz γ))
    (fun γ γ' j h hj => klucz_lt γ' γ j (fun k hk => (h k hk).symm) hj) hq0 hq2 hτ P2 hP2
  have R := (R1.trans R2).trans R3
  obtain ⟨hg, ι, _, T, top, ξ, htree, hdisj, hcov, hsum⟩ := R
  refine ⟨P3, hg.1, hg.wypukly hP, hg.wypukly_sdiff hP, ?_, ?_⟩
  · have h32 : P3 ⊆ P2 := R3.1.1
    have h21 : P2 ⊆ P1 := R2.1.1
    refine ⟨fun p hp => s1 p (h21 (h32 hp)), ?_, ?_⟩
    · have hS : SizeLE q P2 f τ →
          ∀ (p₀ : Kafel d m) (ξ : Fin d → ZMod m), ξ ∈ p₀.om →
          ∑ x ∈ p₀.S, (∑ j ∈ poziomy P3 p₀ ξ x, ‖Dminus f ξ j x‖ ^ 2) ^ (q / 2) ≤
            τ ^ q * p₀.S.card := fun h => (h.mono hq0.le h32).2.1
      intro p₀ ξ0 hξ0
      have h2 : ∑ x ∈ p₀.S, (∑ j ∈ poziomy P2 p₀ ξ0 x, ‖Dminus f ξ0 j x‖ ^ 2) ^ (q / 2) ≤
          τ ^ q * p₀.S.card := by
        have h3 := not_lt.1 fun h => s2 p₀ ξ0 ⟨hξ0, h⟩
        exact h3
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) h2
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by linarith)
      intro j hj
      simp only [poziomy, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      obtain ⟨p, hp, h'⟩ := hj
      exact ⟨p, h32 hp, h'⟩
    · intro p₀ ξ0 hξ0
      have h3 := not_lt.1 fun h => s3 p₀ ξ0 ⟨hξ0, h⟩
      exact h3
  · set e := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, fun k => T (e k), fun k => top (e k), fun k => ξ (e k),
      fun k => htree _, fun a b hab => hdisj (e.injective.ne hab), ?_, ?_⟩
    · ext p
      rw [Finset.mem_sdiff, hcov, Finset.mem_biUnion]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm i, Finset.mem_univ _, by rwa [e.apply_symm_apply]⟩
      · rintro ⟨k, _, hk⟩
        exact ⟨e k, hk⟩
    · rw [e.sum_comp fun i => ((top i).S.card : ℝ)]
      refine hsum.trans ?_
      have h0 : 0 ≤ τ⁻¹ ^ 2 * ∑ x, ‖f x‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      rw [mul_assoc]
      linarith

/-- **Lemma 5.3** (selection of trees by density): a convex set of pairs with `d(p) > δ/2` is a
union of trees with total size of the tops `≤ 2 (δ/2)^{-s} |E|`. -/
theorem wybor_gest {J : ℕ} {s : ℝ} (L : Lin d m J s) (U : Finset (Kafel d m)) (hU : Wypukly U)
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ p ∈ U, ¬ DensLE L p (δ / 2)) :
    ∃ (n : ℕ) (Tr : Fin n → Finset (Kafel d m)) (pT : Fin n → Kafel d m)
      (ξ : Fin n → Fin d → ZMod m),
      (∀ k, Drzewo (Tr k) (pT k) (ξ k)) ∧ Pairwise (Disjoint on Tr) ∧
      U = Finset.univ.biUnion Tr ∧
      ∑ k, ((pT k).S.card : ℝ) ≤ 2 * ((δ / 2) ^ s)⁻¹ * L.E.card := by
  classical
  set R : Finset (Kafel d m) :=
    Finset.univ.filter fun p => (δ / 2) ^ s * p.S.card < ∑ x ∈ p.S ∩ L.E, gest L p x with hR
  set M : Finset (Kafel d m) := R.filter fun p => Maximal (· ∈ R) p with hM
  have hD : 0 < (δ / 2) ^ s := Real.rpow_pos_of_pos (by positivity) _
  have hcount : ∀ x, ∑ p ∈ M with x ∈ p.S, gest L p x ≤ 2 := by
    intro x
    set A := M.filter fun p => x ∈ p.S with hA
    have hone : ∀ γ : Fin d → ZMod m, (A.filter fun p => γ ∈ p.om).card ≤ 1 := by
      intro γ
      refine Finset.card_le_one.2 fun p hp p' hp' => ?_
      rw [Finset.mem_filter, hA, Finset.mem_filter, hM, Finset.mem_filter] at hp hp'
      rcases p.comparable p' ⟨x, Finset.mem_inter.2 ⟨hp.1.2, hp'.1.2⟩⟩
        ⟨γ, Finset.mem_inter.2 ⟨hp.2, hp'.2⟩⟩ with h | h
      · exact le_antisymm h (hp.1.1.2.2 hp'.1.1.1 h)
      · exact le_antisymm (hp'.1.1.2.2 hp.1.1.1 h) h
    have htwo : ∀ l : Fin J,
        (A.filter fun p => L.N x l.succ ∈ p.om ∨ L.N x l.castSucc ∈ p.om).card ≤ 2 := by
      intro l
      rw [Finset.filter_or]
      exact (Finset.card_union_le _ _).trans (add_le_add (hone _) (hone _))
    have h1 : ∑ p ∈ A, gest L p x = ∑ l : Fin J,
        ((A.filter fun p => L.N x l.succ ∈ p.om ∨ L.N x l.castSucc ∈ p.om).card : ℝ) *
          ‖L.w x l‖ ^ s := by
      unfold gest
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    calc ∑ l : Fin J,
          ((A.filter fun p => L.N x l.succ ∈ p.om ∨ L.N x l.castSucc ∈ p.om).card : ℝ) *
            ‖L.w x l‖ ^ s
        ≤ ∑ l : Fin J, 2 * ‖L.w x l‖ ^ s :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (by exact_mod_cast htwo l)
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ 2 := by
          rw [← Finset.mul_sum]
          linarith [L.wle x]
  have hsum : ∑ p ∈ M, (p.S.card : ℝ) ≤ 2 * ((δ / 2) ^ s)⁻¹ * L.E.card := by
    have h1 : (δ / 2) ^ s * ∑ p ∈ M, (p.S.card : ℝ) ≤ ∑ p ∈ M, ∑ x ∈ p.S ∩ L.E, gest L p x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [hM, Finset.mem_filter, hR, Finset.mem_filter] at hp
      exact hp.1.2.le
    have h2 : ∑ p ∈ M, ∑ x ∈ p.S ∩ L.E, gest L p x = ∑ x ∈ L.E, ∑ p ∈ M with x ∈ p.S, gest L p x := by
      have h3 : ∀ p : Kafel d m, ∑ x ∈ p.S ∩ L.E, gest L p x =
          ∑ x ∈ L.E, if x ∈ p.S then gest L p x else 0 := fun p => by
        rw [Finset.sum_ite_mem, Finset.inter_comm]
      rw [Finset.sum_congr rfl fun p _ => h3 p, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
    have h4 : ∑ x ∈ L.E, ∑ p ∈ M with x ∈ p.S, gest L p x ≤ 2 * L.E.card := by
      refine (Finset.sum_le_sum fun x _ => hcount x).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h5 := h1.trans (h2.le.trans h4)
    rw [mul_comm 2, mul_assoc, le_inv_mul_iff₀ hD]
    exact h5
  have hsum' : ∑ a : ↥M, ((a.1).S.card : ℝ) ≤ 2 * ((δ / 2) ^ s)⁻¹ * L.E.card := by
    rw [Finset.sum_coe_sort M fun p => (p.S.card : ℝ)]
    exact hsum
  obtain ⟨P', hRz, hmem⟩ := z_wierzcholkow hU (fun a : ↥M => a.1) (fun a => a.1.n)
    (fun a => a.1.n_mem_om) hsum'
  have hP' : ∀ p, p ∉ P' := by
    intro p hp
    obtain ⟨hpU, hno⟩ := (hmem p).1 hp
    have h1 := hd p hpU
    unfold DensLE at h1
    rw [not_forall] at h1
    obtain ⟨p', h2⟩ := h1
    rw [Classical.not_imp, not_le] at h2
    have hp'R : p' ∈ R := by
      rw [hR, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h2.2⟩
    obtain ⟨b, hb, hmax⟩ := R.exists_le_maximal hp'R
    exact hno ⟨b, by rw [hM, Finset.mem_filter]; exact ⟨hmax.1, hmax⟩⟩ (h2.1.trans hb)
  obtain ⟨_, ι, _, T, top, ξ, htree, hdisj, hcov, hs⟩ := hRz
  set e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun k => T (e k), fun k => top (e k), fun k => ξ (e k),
    fun k => htree _, fun a b hab => hdisj (e.injective.ne hab), ?_, ?_⟩
  · ext p
    rw [Finset.mem_biUnion]
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := (hcov p).1 ⟨hp, hP' p⟩
      exact ⟨e.symm i, Finset.mem_univ _, by rwa [e.apply_symm_apply]⟩
    · rintro ⟨k, _, hk⟩
      exact ((hcov p).2 ⟨e k, hk⟩).1
  · rw [e.sum_comp fun i => ((top i).S.card : ℝ)]
    exact hs

end CompactVariation

#print axioms CompactVariation.wybor
#print axioms CompactVariation.wybor_gest
