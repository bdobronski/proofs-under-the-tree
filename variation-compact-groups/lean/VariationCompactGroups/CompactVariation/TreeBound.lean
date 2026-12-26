import VariationCompactGroups.CompactVariation.TreeNorm
import VariationCompactGroups.CompactVariation.Majorant
import VariationCompactGroups.CompactVariation.SquareFunctions

/-!
# Positive part: Lemma 4.1, the tree estimate

Paper: `variation-compact-groups.tex`, Part I, §4.

Combines `drzewo` with the majorant (`majoranta`) and the square function inequality
(`kwadratowe`). The only assumption from the literature is `TorusVariation.VariationalCarleson`.
-/

noncomputable section

namespace CompactVariation

/-- **Lemma 4.1 (tree)**, conditional on the variational Carleson theorem. -/
theorem drzewo_VC (hVC : TorusVariation.VariationalCarleson) {r q : ℝ} (hr : 2 < r) (hq : r / (r - 1) < q)
    (hq2 : q ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d m J : ℕ) [NeZero m], 2 ≤ m → ∀ (L : Lin d m J (r / (r - 1)))
      (f : (Fin d → ZMod m) → ℂ) (Tr : Finset (Kafel d m)) (pT : Kafel d m)
      (ξ : Fin d → ZMod m), Drzewo Tr pT ξ →
      ∀ η δ σ : ℝ, 0 < η → η ≤ 1 → 0 ≤ δ → 0 ≤ σ →
      (∀ p ∈ Tr, ((p.S ∩ L.E).card : ℝ) ≤ η * p.S.card) →
      (∀ p ∈ Tr, DensLE L p δ) → SizeLE q Tr f σ →
      ‖form L Tr f‖ ≤ C * η ^ (1 / r) * δ * σ * pT.S.card := by
  have hr1 : 1 < r := by linarith
  have hrs : r.HolderConjugate (r / (r - 1)) := Real.HolderConjugate.conjExponent hr1
  have hq1 : 1 < q := hrs.symm.lt.trans hq
  exact drzewo hr hq hq2 (majoranta hVC hr hq hq2) fun _ hC => kwadratowe hq1 hq2 hC

end CompactVariation

#print axioms CompactVariation.drzewo_VC
