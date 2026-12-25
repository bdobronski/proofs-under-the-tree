import CharacterBasis.Basic
import CharacterBasis.LexArithmetic
import CharacterBasis.Tree
import CharacterBasis.RieszLex
import CharacterBasis.Shells
import CharacterBasis.MarcinkiewiczZygmund
import CharacterBasis.SquareFunction
import CharacterBasis.AssumptionsAtTwo
import CharacterBasis.MainEstimate
import CharacterBasis.Scales
import CharacterBasis.ClassicalTheorems
import CharacterBasis.Sets
import CharacterBasis.InfiniteTorus
import CharacterBasis.Basis
import CharacterBasis.Burkholder
import CharacterBasis.Riesz
import CharacterBasis.Main
import CharacterBasis.Characters
import CharacterBasis.Conjecture

/-!
# A Schauder basis of characters for `L^p(𝕋^∞)`

This file imports the whole project and prints the axioms used by the main results. Each line of the
output should list only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean.
-/

#print axioms CharacterBasis.theorem_1_1
#print axioms CharacterBasis.theorem_1_2
#print axioms CharacterBasis.rieszTheorem
#print axioms CharacterBasis.burkholderTheorem
#print axioms CharacterBasis.khintchineTheorem
#print axioms CharacterBasis.isSchauderBasis_iff_mathlib
#print axioms CharacterBasis.isCharacter_iff_addChar
#print axioms CharacterBasis.character_existsUnique
#print axioms CharacterBasis.full_basis
#print axioms CharacterBasis.refute_no_order
#print axioms CharacterBasis.not_pelczynskiConjecture
#print axioms CharacterBasis.norm_TInf_emb_eq
#print axioms CharacterBasis.sets_of_basis
