import VariationCompactGroups.CompactVariation.PartOne
import VariationCompactGroups.CompactVariation.WeakType

/-!
# Part I: Theorem 1, conditional on the variational Carleson theorem

Paper: `variation-compact-groups.tex`, Part I.

`czescI` combines `czescI_of` with Propositions 6.2 and 6.3 (`slaby_gt`, `slaby_lt`).
CONDITIONAL: the only assumption is `TorusVariation.VariationalCarleson`.
-/

namespace CompactVariation

/-- Theorem 1 of Part I, conditional on `TorusVariation.VariationalCarleson`. -/
theorem czescI (hVC : TorusVariation.VariationalCarleson) : CzescI :=
  czescI_of (fun _ _ hp hr => slaby_gt hVC hp hr) (fun _ h1 h2 => slaby_lt hVC h1 h2)

end CompactVariation

#print axioms CompactVariation.czescI
