import CharacterBasisGroups.Basic
import CharacterBasisGroups.Enumeration
import CharacterBasisGroups.Model
import CharacterBasisGroups.Cyclic
import CharacterBasisGroups.FiniteGroups
import CharacterBasisGroups.Transfer
import CharacterBasisGroups.Characters
import CharacterBasisGroups.Assembly
import CharacterBasisGroups.Main
import CharacterBasisGroups.Checks

/-!
# Schauder bases of characters on compact metrizable abelian groups

This file imports the whole project and prints the axioms used by the main results. Each line of the
output should list only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean.

`theorem_1_1` has no hypotheses. In `theorem_1_1_of`, `modelCuts`, `finiteGroupBound` and
`theorem_1_1_torus` other statements of this project appear as hypotheses.
-/

#print axioms CharacterBasisGroups.theorem_1_1
#print axioms CharacterBasisGroups.theorem_1_1_of
#print axioms CharacterBasisGroups.modelSystem
#print axioms CharacterBasisGroups.modelBoxes
#print axioms CharacterBasisGroups.modelCuts
#print axioms CharacterBasisGroups.cyclicBound
#print axioms CharacterBasisGroups.finiteGroupBound
#print axioms CharacterBasisGroups.transferStatement
#print axioms CharacterBasisGroups.characterFacts
#print axioms CharacterBasisGroups.partialSum_eq_multiplier
#print axioms CharacterBasisGroups.theorem_1_1_torus
