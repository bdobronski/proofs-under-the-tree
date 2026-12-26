import CharacterBasisGroups.Assembly
import CharacterBasisGroups.Cyclic
import CharacterBasisGroups.FiniteGroups
import CharacterBasisGroups.Transfer
import CharacterBasisGroups.Characters

/-!
# The main theorem

`theorem_1_1`: the characters of a compact metrizable abelian group `G` can be enumerated so that
they form a Schauder basis of `L^p(G)` for every `1 < p < ∞`, with partial sums bounded by a
constant that depends only on `p`. The enumeration does not depend on `p`.

The theorem has no hypotheses. All intermediate statements are proved in this project, and Theorem
1.2 of the paper and the theorems of M. Riesz and Burkholder in the project `character-basis`.
-/

namespace CharacterBasisGroups

/-- **Theorem 1.1** (`thm:main`): a common Schauder basis of characters in `L^p(G)`, `1 < p < ∞`,
for every compact metrizable abelian group `G`, with partial sums of norm at most `K_p`. -/
theorem theorem_1_1.{u} : Theorem_1_1.{u} :=
  theorem_1_1_of modelSystem (modelCuts (finiteGroupBound cyclicBound)) modelBoxes transferStatement
    characterFacts

end CharacterBasisGroups
