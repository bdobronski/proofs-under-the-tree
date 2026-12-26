import VariationCompactGroups.CompactVariation.Statements
import VariationCompactGroups.GroupBasis.Definitions
import VariationCompactGroups.TorusMaximal.Martingales
import VariationCompactGroups.TorusVariation.Variation
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Positive part: common interface

Reference: `variation-compact-groups.tex`.

* `Md, Xd, μd, χd`: the model `ℤ^d × (ℤ/d!)^d` and its dual;
* `chF, unF`: characters and measure on `(ℤ/m)^d`;
* `pol χ T a E`: a polynomial with spectrum in `T`, truncated to the frequencies in `E`;
* `codeF, codeZ`: lexicographic keys, the FIRST coordinate is the most significant;
* `CzescI`, `LexModel`: intermediate propositions (STATEMENTS only, not proved in this file);
* `rVar_key_le`: the variation of the initial sums by key depends only on the order on the
  spectrum;
* `absZ, kerD, opD, opE`: the kernels of a single digit, from Section 1 of Part I;
* `Maj`: the properties of the majorant `𝒲` of Lemma 1.2.
-/

open MeasureTheory
open scoped ENNReal Nat

noncomputable section

namespace CompactVariation

/-! ## Models -/

instance neZero_factorial (d : ℕ) : NeZero (d !) := ⟨d.factorial_ne_zero⟩

/-- Frequencies of the model: `ℤ^d × (ℤ/d!)^d`. -/
abbrev Md (d : ℕ) := (Fin d → ℤ) × (Fin d → ZMod (d !))

/-- Points of the model: `𝕋^d × (ℤ/d!)^d`. -/
abbrev Xd (d : ℕ) := (Fin d → UnitAddCircle) × (Fin d → ZMod (d !))

/-- The Haar probability measure on `Xd d`. -/
abbrev μd (d : ℕ) : Measure (Xd d) := GroupBasis.muM d fun _ : Fin d => d !

/-- Characters of the model. -/
abbrev χd (d : ℕ) : Md d → Xd d → ℂ := GroupBasis.charM d fun _ : Fin d => d !

/-- Characters of the group `(ℤ/m)^d`. -/
abbrev chF (d m : ℕ) [NeZero m] : (Fin d → ZMod m) → (Fin d → ZMod m) → ℂ :=
  GroupBasis.charF fun _ : Fin d => m

/-- The uniform probability measure on `(ℤ/m)^d`. -/
abbrev unF (d m : ℕ) [NeZero m] : Measure (Fin d → ZMod m) := GroupBasis.unifPi fun _ : Fin d => m

/-! ## Polynomials and keys -/

/-- Truncation of the polynomial `∑_{y ∈ T} a_y χ_y` to the frequencies in `E`; the same form as
in `GroupBasis.MultBound`. -/
def pol {I X : Type*} (χ : I → X → ℂ) (T : Finset I) (a : I → ℂ) (E : Set I) (x : X) : ℂ :=
  ∑ y ∈ T, E.indicator a y * χ y x

theorem pol_univ {I X : Type*} (χ : I → X → ℂ) (T : Finset I) (a : I → ℂ) (x : X) :
    pol χ T a Set.univ x = ∑ y ∈ T, a y * χ y x := by
  simp [pol]

/-- The truncation depends only on `E ∩ T`. -/
theorem pol_congr {I X : Type*} (χ : I → X → ℂ) (T : Finset I) (a : I → ℂ) {E E' : Set I}
    (h : ∀ y ∈ T, y ∈ E ↔ y ∈ E') (x : X) : pol χ T a E x = pol χ T a E' x := by
  refine Finset.sum_congr rfl fun y hy => ?_
  by_cases hE : y ∈ E
  · rw [Set.indicator_of_mem hE, Set.indicator_of_mem ((h y hy).1 hE)]
  · rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem fun h' => hE ((h y hy).2 h')]

/-- The lexicographic key on `(ℤ/m)^d`: digits from `{0, …, m-1}`, the first one most
significant. -/
def codeF {d m : ℕ} (y : Fin d → ZMod m) : Lex (Fin d → ℤ) := toLex fun i => ((y i).val : ℤ)

/-- The lexicographic key on `ℤ^n × (ℤ/b)^c`: first the free part, then the representatives
`{0, …, b-1}` of the torsion part. -/
def codeZ {n c b : ℕ} (y : (Fin n → ℤ) × (Fin c → ZMod b)) : Lex (Fin (n + c) → ℤ) :=
  toLex (Fin.append y.1 fun i => ((y.2 i).val : ℤ))

theorem codeF_injective {d m : ℕ} [NeZero m] :
    Function.Injective (codeF : (Fin d → ZMod m) → Lex (Fin d → ℤ)) := by
  intro y z h
  funext i
  have h1 : ((y i).val : ℤ) = (z i).val := congrFun (toLex.injective h) i
  exact ZMod.val_injective m (by exact_mod_cast h1)

theorem codeZ_injective {n c b : ℕ} [NeZero b] :
    Function.Injective (codeZ : (Fin n → ℤ) × (Fin c → ZMod b) → Lex (Fin (n + c) → ℤ)) := by
  intro y z h
  have h0 := toLex.injective h
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h1 := congrFun h0 (Fin.castAdd c i)
    simpa only [Fin.append_left] using h1
  · have h1 := congrFun h0 (Fin.natAdd n i)
    simp only [Fin.append_right] at h1
    exact ZMod.val_injective b (by exact_mod_cast h1)

/-! ## Intermediate propositions (statements only) -/

/-- **Part I, Theorem 1 for `(ℤ/m)^d`**, the STATEMENT only. Lexicographic order with the first
digit most significant; the constant depends only on `p, r`. -/
def CzescI : Prop :=
  ∀ (p : ℝ≥0∞) (r : ℝ), Admissible p r → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ (d m : ℕ) [NeZero m], 1 ≤ d → 2 ≤ m → ∀ a : (Fin d → ZMod m) → ℂ,
      TorusMaximal.nrm p.toReal (unF d m) (fun x => TorusVariation.rVar r fun W : Lex (Fin d → ℤ) =>
          pol (chF d m) Finset.univ a {y | codeF y ≤ W} x) ≤
        C * TorusMaximal.nrm p.toReal (unF d m) fun x => ‖pol (chF d m) Finset.univ a Set.univ x‖ₑ

/-- **Lemma T, inequality (T.1)** on `𝕋^n × (ℤ/b)^c`, the STATEMENT only. -/
def LexModel : Prop :=
  ∀ (p : ℝ≥0∞) (r : ℝ), Admissible p r → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ (n c b : ℕ) [NeZero b], 1 ≤ n →
      ∀ (T : Finset ((Fin n → ℤ) × (Fin c → ZMod b))) (a : (Fin n → ℤ) × (Fin c → ZMod b) → ℂ),
      TorusMaximal.nrm p.toReal (GroupBasis.muM n fun _ : Fin c => b) (fun x => TorusVariation.rVar r
          fun W : Lex (Fin (n + c) → ℤ) =>
            pol (GroupBasis.charM n fun _ : Fin c => b) T a {y | codeZ y ≤ W} x) ≤
        C * TorusMaximal.nrm p.toReal (GroupBasis.muM n fun _ : Fin c => b)
          fun x => ‖pol (GroupBasis.charM n fun _ : Fin c => b) T a Set.univ x‖ₑ

/-! ## Change of key -/

/-- The variation of the initial sums by key depends only on the order that the key induces on the
spectrum. A key `w₀` below the spectrum is needed, because the sum on the left may be empty. -/
theorem rVar_key_le {I X L L' : Type*} [LinearOrder L] [LinearOrder L'] {r : ℝ} (hr : 0 < r)
    (χ : I → X → ℂ) (T : Finset I) (a : I → ℂ) (k : I → L) (k' : I → L')
    (h : ∀ y ∈ T, ∀ z ∈ T, (k y ≤ k z ↔ k' y ≤ k' z)) (w₀ : L') (h₀ : ∀ y ∈ T, w₀ < k' y)
    (x : X) :
    TorusVariation.rVar r (fun W : L => pol χ T a {y | k y ≤ W} x) ≤
      TorusVariation.rVar r fun W : L' => pol χ T a {y | k' y ≤ W} x := by
  classical
  have hex : ∀ W : L, ∃ V : L', (∀ y ∈ T, (k y ≤ W ↔ k' y ≤ V)) ∧
      (V = w₀ ∨ ∃ z ∈ T, k z ≤ W ∧ V = k' z) := by
    intro W
    by_cases hne : (T.filter fun y => k y ≤ W).Nonempty
    · obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image _ k' hne
      rw [Finset.mem_filter] at hz
      refine ⟨k' z, fun y hy => ⟨fun hW => hmax y (Finset.mem_filter.2 ⟨hy, hW⟩), fun hW => ?_⟩,
        Or.inr ⟨z, hz.1, hz.2, rfl⟩⟩
      exact ((h y hy z hz.1).2 hW).trans hz.2
    · refine ⟨w₀, fun y hy => ⟨fun hW => ?_, fun hW => ?_⟩, Or.inl rfl⟩
      · exact absurd ⟨y, Finset.mem_filter.2 ⟨hy, hW⟩⟩ hne
      · exact absurd hW (not_le.2 (h₀ y hy))
  choose g hg hg' using hex
  have hmono : Monotone g := by
    intro W W' hW
    rcases hg' W with h1 | ⟨z, hz, hzW, h1⟩
    · rcases hg' W' with h2 | ⟨z, hz, -, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]
        exact (h₀ z hz).le
    · rw [h1]
      exact (hg W' z hz).1 (hzW.trans hW)
  have e : (fun W : L => pol χ T a {y | k y ≤ W} x) = fun W : L => pol χ T a {y | k' y ≤ g W} x :=
    funext fun W => pol_congr χ T a (E := {y | k y ≤ W}) (E' := {y | k' y ≤ g W})
      (fun y hy => hg W y hy) x
  have h1 := TorusVariation.rVar_comp_le hr hmono fun V : L' => pol χ T a {y | k' y ≤ V} x
  exact (congrArg (TorusVariation.rVar r) e).trans_le h1

/-! ## One digit: kernels (Part I, §1)

`D_M(t) = m⁻¹ ∑_{0 ≤ s < M} e(st/m)`, `D_M a = D_M ∗ a`. The cut-off is SHARP:
`χ_b(t) = 1` when `2^b |t| / m ≤ 1/2`, and `0` otherwise; `E^b_M` has kernel `D_M (1 - χ_b)`.
-/

/-- `|t|`: the distance from zero in `ℤ/m`. -/
def absZ {m : ℕ} (t : ZMod m) : ℕ := t.valMinAbs.natAbs

/-- The kernel `D_M`. -/
def kerD (m M : ℕ) [NeZero m] (t : ZMod m) : ℂ :=
  (m : ℂ)⁻¹ * ∑ s : ZMod m with s.val < M, GroupBasis.charZ m s t

/-- `D_M a(u) = ∑_t D_M(t) a(u - t)`. -/
def opD {m : ℕ} [NeZero m] (M : ℕ) (a : ZMod m → ℂ) (u : ZMod m) : ℂ :=
  ∑ t, kerD m M t * a (u - t)

/-- `E^b_M a(u) = ∑_t D_M(t) (1 - χ_b(t)) a(u - t)`. -/
def opE {m : ℕ} [NeZero m] (b M : ℕ) (a : ZMod m → ℂ) (u : ZMod m) : ℂ :=
  ∑ t, if 2 ^ (b + 1) * absZ t ≤ m then 0 else kerD m M t * a (u - t)

/-- `E^0_M = 0`. -/
theorem opE_zero {m : ℕ} [NeZero m] (M : ℕ) (a : ZMod m → ℂ) (u : ZMod m) : opE 0 M a u = 0 := by
  refine Finset.sum_eq_zero fun t _ => ite_eq_left ?_
  have h := t.valMinAbs_mem_Ioc
  rw [Set.mem_Ioc] at h
  unfold absZ
  omega

/-! ## The majorant `𝒲` of Lemma 1.2 (interface) -/

/-- The properties of the map `𝒲` of Lemma 1.2 for fixed `m, r, q` and one constant `C`, with the
sharp cut-off `opE`: boundedness in `ℓ^q` and `ℓ^2` (counting measure), majorization of the
variation of `D_M`, `E^b_M`, sublinearity, commutation with translations, values on characters.
Existence is a separate theorem (`CompactVariation.Majorant`); `CompactVariation.SquareFunctions`,
the tree estimates and `CompactVariation.WeakType` take `Maj` as a hypothesis. -/
structure Maj (m : ℕ) [NeZero m] (r q C : ℝ) (W : (ZMod m → ℂ) → ZMod m → ℝ) : Prop where
  nonneg : ∀ a u, 0 ≤ W a u
  bd : ∀ a, ∑ u, W a u ^ q ≤ C * ∑ u, ‖a u‖ ^ q
  bd2 : ∀ a, ∑ u, W a u ^ 2 ≤ C * ∑ u, ‖a u‖ ^ 2
  D : ∀ a u, (TorusVariation.rVar r fun M : Fin (m + 1) => opD M a u) ≤ ENNReal.ofReal (W a u)
  E : ∀ a b u u', 2 ^ b ≤ 2 * m → 2 ^ b * absZ (u - u') ≤ 4 * m →
    (TorusVariation.rVar r fun M : Fin (m + 1) => opE b M a u') ≤ ENNReal.ofReal (W a u)
  add : ∀ a a' u, W (a + a') u ≤ W a u + W a' u
  smul : ∀ (c : ℂ) a u, W (c • a) u = ‖c‖ * W a u
  trans : ∀ a t u, W (fun v => a (v + t)) u = W a (u + t)
  char : ∀ k u, W (GroupBasis.charZ m k) u ≤ C

end CompactVariation

#print axioms CompactVariation.rVar_key_le
