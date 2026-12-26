import VariationBounds.Sufficiency
import VariationBounds.Lepingle
import VariationBounds.RandomWalk

/-!
# Theorem 1.1

* `theorem_1_1_ii : Theorem_1_1_ii`: part (ii), without hypotheses;
* `theorem_1_1_i : VariationalCarleson → Theorem_1_1_i`: part (i), CONDITIONAL on one theorem from the
  literature. The hypothesis is used only for sufficiency (`sufficiency`); the necessity for the
  enumeration `enum0` (`necessity_enum0`) has no hypotheses.
* Lépingle's inequality, quoted in the paper, is proved (`lepingleTheorem`); the version in which it is
  a hypothesis is `theorem_1_1_i_of_lepingle`.
-/

open scoped ENNReal

namespace VariationBounds

/-- **Theorem 1.1 (ii)**: in EVERY enumeration the estimate (1.1) fails if `r ≤ 2` or `r < p'`.
Without hypotheses from the literature. -/
theorem theorem_1_1_ii : Theorem_1_1_ii := by
  intro e p r hp1 hp hr h
  rcases h with h | h
  · exact not_holds_of_le_two e hp1 hp hr h
  · exact not_holds_of_lt_conjExp e hp1 hp hr h

/-- **Necessity in part (i)** for the enumeration `enum0`: if (1.1) holds, then `r > max(2, p')`.
Without hypotheses from the literature. The line `r = p'` is excluded only for this enumeration. -/
theorem necessity_enum0 {p : ℝ≥0∞} {r : ℝ} (hp1 : 1 < p) (hp : p < ∞) (hr : 1 ≤ r)
    (h : Holds MaximalInequality.enum0 p r) : max 2 (conjExp p) < r := by
  rw [max_lt_iff]
  constructor
  · by_contra h2
    exact not_holds_of_le_two MaximalInequality.enum0 hp1 hp hr (not_lt.mp h2) h
  · by_contra h2
    rcases (not_lt.mp h2).lt_or_eq with h3 | h3
    · exact not_holds_of_lt_conjExp MaximalInequality.enum0 hp1 hp hr h3 h
    · exact not_holds_enum0_of_eq hp1 hp h3 h

/-- Theorem 1.1 (i) with Lépingle's inequality as a second explicit hypothesis. -/
theorem theorem_1_1_i_of_lepingle (hVC : VariationalCarleson) (hL : LepingleTheorem) :
    Theorem_1_1_i :=
  ⟨MaximalInequality.enum0, fun _ _ hp1 hp hr =>
    ⟨necessity_enum0 hp1 hp hr, sufficiency hVC hL hp1 hp⟩⟩

/-- **Theorem 1.1 (i)**, CONDITIONAL on one theorem from the literature: the variational Carleson
theorem on the circle (Oberlin, Seeger, Tao, Thiele, Wright, Theorem 1.1). -/
theorem theorem_1_1_i (hVC : VariationalCarleson) : Theorem_1_1_i :=
  theorem_1_1_i_of_lepingle hVC lepingleTheorem

end VariationBounds

#print axioms VariationBounds.theorem_1_1_ii
#print axioms VariationBounds.necessity_enum0
#print axioms VariationBounds.theorem_1_1_i
