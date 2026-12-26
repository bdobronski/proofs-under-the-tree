import VariationCompactGroups.CompactVariation.PartOneMain
import VariationCompactGroups.CompactVariation.BlockEnds
import VariationCompactGroups.CompactVariation.Sufficiency
import VariationCompactGroups.CompactVariation.Necessity

/-!
# Main theorems A and B

Parts (i) are conditional: the only assumption is `TorusVariation.VariationalCarleson`
(Oberlin, Seeger, Tao, Thiele, Wright, Theorem 1.1, on the circle), which is not proved here.
Parts (ii) (`CompactVariation.theorem_A_ii`, `CompactVariation.theorem_B_ii`, module
`CompactVariation.Necessity`) have no assumptions.
Statements: `CompactVariation.Statements`.
-/

namespace CompactVariation

universe u

/-- Theorem A(i), conditional on the variational Carleson theorem. -/
theorem theorem_A_i (h : TorusVariation.VariationalCarleson) : Theorem_A_i.{u} :=
  theorem_A_i_of h czescI konce bloki_unimod

/-- Theorem B(i), conditional on the variational Carleson theorem. -/
theorem theorem_B_i (h : TorusVariation.VariationalCarleson) : Theorem_B_i.{u} :=
  theorem_B_i_of h czescI konce bloki_unimod

end CompactVariation

#check @CompactVariation.theorem_A_i
#check @CompactVariation.theorem_A_ii
#check @CompactVariation.theorem_B_i
#check @CompactVariation.theorem_B_ii
#print axioms CompactVariation.theorem_A_i
#print axioms CompactVariation.theorem_A_ii
#print axioms CompactVariation.theorem_B_i
#print axioms CompactVariation.theorem_B_ii
