# Proofs under the tree

Drafts of mathematical proofs found and written by an AI system (Claude, Anthropic). The papers below have been checked only by AI reviewers, and their main theorems have been verified in the Lean proof assistant. **No human expert has reviewed the proofs, and we do not know whether the results are new.**

1. [A Schauder basis of characters for $L^p$ of the infinite-dimensional torus](character-basis): described below.
2. [Schauder bases of characters on compact metrizable abelian groups](character-basis-groups): the same result for every compact metrizable abelian group, with a bound that does not depend on the group. It is deduced from Theorem 1.2 of the first paper and is described in its own [README](character-basis-groups/README.md).

## A Schauder basis of characters for $L^p$ of the infinite-dimensional torus

[PDF](character-basis/character-basis.pdf) · [LaTeX source](character-basis/character-basis.tex) · [Lean 4 formalization](character-basis/lean)

Let $\mathbb T=\mathbb R/\mathbb Z$, let $\mathbb T^\infty$ be the countable product of circles with its Haar probability measure, and let $L^p$ be the complex space. The characters of $\mathbb T^\infty$ are the functions $\chi_y(\theta)=e^{2\pi i\sum_jy_j\theta_j}$, where $y\in\mathbb Z^{(\infty)}$ is a finitely supported integer sequence.

**Theorem 1.1.** There is an enumeration of the characters of $\mathbb T^\infty$ which is a Schauder basis of $L^p(\mathbb T^\infty)$ for every $1<p<\infty$. The enumeration does not depend on $p$.

For a finite set $A\subset\mathbb Z^n$ let $T_Af=\sum_{y\in A}\hat f(y)\chi_y$, and let $\lVert A\rVert_p$ be the norm of $T_A$ on $L^p(\mathbb T^n)$.

**Theorem 1.2.** There are constants $C_p$, $1<p<\infty$, such that for all integers $n,N\ge1$ there is a finite set $A$ with $[-N,N]^n\cap\mathbb Z^n\subset A\subset\mathbb Z^n$ and $\lVert A\rVert_p\le C_p$ for every $1<p<\infty$. The set $A$ does not depend on $p$, and $C_p$ does not depend on $n$ or $N$.

Convergence in Theorem 1.1 is in norm and in the given order. Nothing is claimed about unconditional or pointwise convergence, or about $p=1$ and $p=\infty$.

### Relation to a conjecture of Pełczyński

Randrianantoanina, Wojciechowski and Zatitskii ([arXiv:2401.00612](https://arxiv.org/abs/2401.00612), last example) recall a conjecture of Pełczyński (2006, Problem 5.1): for $p\ne2$ the characters do not form a Schauder basis of $L^p(\mathbb T^\infty)$ in any permutation. Theorem 1.1 contradicts this statement for every $1<p<\infty$, $p\ne2$.

The Lean project also refutes the following wording, which was communicated to us privately:

> For $1<p<2$ and $2<p<\infty$ the space $L^p(\mathbb T^\infty)$ has no Schauder basis consisting of characters.

Here the basis may be any sequence of characters. A basis of characters exists for every exponent in this range (`hasCharacterBasis_of_conjecture_range`), so the statement fails for each such $p$ separately.

We have not seen Pełczyński's original text. Lean checks the negation of the statements written in the project; it cannot check that they agree with the original Problem 5.1.

## What is proved in Lean

The project uses Lean 4 and Mathlib. The main theorems have no hypotheses. The three classical theorems on which the paper relies are proved in the project, in the versions that are needed.

```lean
theorem theorem_1_1 : Theorem_1_1
theorem theorem_1_2 : Theorem_1_2
theorem full_basis :
    ∃ e : ℕ ≃ {g : C(TorusInf, ℂ) // IsCharacter g},
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ∞ →
        ∃ b : SchauderBasis ℂ (Lp ℂ p haarInf),
          b.basis = fun j => ContinuousMap.toLp p haarInf ℂ (e j).val
theorem not_pelczynskiConjecture : ¬ PelczynskiConjecture
```

`theorem_1_1` indexes the characters by $\mathbb Z^{(\infty)}$. `full_basis` is the same theorem for the set of all continuous characters, with the definition `SchauderBasis` from Mathlib.

| Part of the paper | In Lean | Name (namespace `CharacterBasis`) |
|---|---|---|
| Theorem 1.1 | yes | `theorem_1_1`, `theorem_1_1_explicit`, `full_basis` |
| Theorem 1.2 | yes | `theorem_1_2` |
| Lemma 2.1 (Marcinkiewicz–Zygmund) | yes | `marcinkiewicz_zygmund` |
| Lemma 2.2 (square functions) | yes | `square_function`, `square_function_finite` |
| Lemma 2.3 (lexicographic half-spaces) | yes | `lexProj_eq_mul_lexProj_zero`, `norm_lexProj_le`, `exists_lexProjLp` |
| Section 3, Lemma 3.2 (the tree) | yes | `Construction.exists_construction`, `Construction.mem_A_iff_mem_H` |
| Lemma 4.1 (separation of scales) | yes | `Construction.square_function_D_le`, `Construction.norm_sum_D_le` |
| Lemma 4.2 (decomposition) | yes | `Construction.T_A_eq`, `Construction.norm_remainder_le` |
| Proposition 5.1 (main estimate) | yes | `proposition_5_1` |
| M. Riesz: the projection onto frequencies $\ge0$ is bounded on $L^p(\mathbb T)$, $1<p<\infty$ | yes, on trigonometric polynomials, with some finite constant | `rieszTheorem` |
| Burkholder's inequality | yes, for real martingales and constant signs $\pm1$ | `burkholderTheorem` |
| Kahane–Khintchine inequality | yes, for inner product spaces | `kahane_khintchine`, `khintchineTheorem` |
| Every continuous character of $\mathbb T^\infty$ is $\chi_y$ for exactly one $y\in\mathbb Z^{(\infty)}$ | yes | `character_existsUnique`, `isCharacter_iff_addChar` |
| Agreement with Mathlib's Schauder bases | yes | `isSchauderBasis_iff_mathlib`, `full_basis` |
| Negation of the conjecture, in the two wordings above | yes | `refute_no_order`, `not_pelczynskiConjecture` |
| $T_F$ has the same norm on $L^p(\mathbb T^n)$ and on $L^p(\mathbb T^\infty)$ | yes | `norm_TInf_emb_eq` |
| The same for two finite dimensions $n<m$ | only the inequality used in the proof | |
| Remark 6.1: Theorem 1.1 implies Theorem 1.2 | yes | `sets_of_basis` |
| The sharp value $1/\sin(\pi/p)$ of the norm of the Riesz projection | no, and not needed | |
| Growth of the norms of boxes (introduction) | no | |
| Example 3.1, Remark 5.2, historical remarks | no | |

Lemmas 2.2, 2.3, 4.1 and Proposition 5.1 are stated for arbitrary constants in the classical inequalities, so these inequalities appear there as hypotheses. The Kahane–Khintchine inequality is inserted in [`Sets.lean`](character-basis/lean/CharacterBasis/Sets.lean), and the theorems of M. Riesz and Burkholder in [`Main.lean`](character-basis/lean/CharacterBasis/Main.lean).

If you trust Lean, it is enough to check the definitions behind the final statements. They are in [`Basic.lean`](character-basis/lean/CharacterBasis/Basic.lean) (`Theorem_1_1`, `Theorem_1_2`, `IsSchauderBasis`, `charInf`, `charInfLp`, `haarInf`, `charN`, `haarN`, `coeff`, `multiplier`, `T`), [`Characters.lean`](character-basis/lean/CharacterBasis/Characters.lean) (`TorusInf`, `IsCharacter`) and [`Conjecture.lean`](character-basis/lean/CharacterBasis/Conjecture.lean) (`HasCharacterBasis`, `PelczynskiConjecture`).

### Building and checking

Lean `v4.38.0-rc2` and Mathlib `v4.38.0-rc2` (commit `3b556f815b813d7d43e156c4ffc2c07abb413ce0`) are pinned in [`lean-toolchain`](character-basis/lean/lean-toolchain) and [`lake-manifest.json`](character-basis/lean/lake-manifest.json).

1. Install [elan](https://github.com/leanprover/elan). It selects the right version of Lean.
2. Run:

   ```
   git clone https://github.com/bdobronski/proofs-under-the-tree.git
   cd proofs-under-the-tree/character-basis/lean
   lake exe cache get
   lake build
   ```

`lake exe cache get` downloads a compiled Mathlib (several gigabytes). Without it Mathlib is compiled from source, which takes hours. Do not run `lake update`, because it changes the pinned versions. On Windows, clone into a directory whose path has at most about 60 characters; otherwise some Mathlib files exceed the 260-character path limit and the build fails.

The build should end with `Build completed successfully`. It also prints the axioms used by thirteen main results; each line should list only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean. The project contains no `sorry`, `native_decide` or additional axioms. Style warnings are expected.

The compiled proofs can be checked again from an export file:

```
lake env leanexport CharacterBasis -- CharacterBasis.theorem_1_1 CharacterBasis.theorem_1_2 CharacterBasis.full_basis CharacterBasis.not_pelczynskiConjecture CharacterBasis.sets_of_basis > export.ndjson
lake env leanchecker --from-export export.ndjson
lake env con-leche export.ndjson
```

`leanchecker` runs Lean's default kernel on the exported proofs, and `con-leche` is a separate checker distributed with Lean. Both accepted the export of the thirteen results for the version in this repository. Check that the export succeeded: `leanchecker` also accepts an empty file, while `con-leche` prints the number of declarations it checked, which should be about 58,000.

## How the paper was checked

- **Claude (Anthropic)** found the proof and wrote the paper and most of the formalization. Separate instances of two Claude models reviewed the complete text; the last complete review is of the published version. They reported no gaps.
- **OpenAI Codex** reviewed the published version of the paper three times: a complete review, a complete review of an anonymized copy in a separate context without earlier verdicts, and an attempt to refute the proof. It reported no errors or gaps. It also wrote the Lean proofs of the classification of characters, the version with Mathlib's Schauder bases, the equality of norms and Remark 6.1. Claude then checked these statements and their dependencies.
- **Lean** verifies the statements listed above. The agreement between the Lean statements and the paper was compared by AI systems.

These reviews are not a substitute for review by a specialist. The PDF and the LaTeX source were written before the formalization and do not mention it.

## Limitations

- **Novelty and priority are not established.** We found no earlier proof in the literature we searched, but the search was limited. In particular, MathSciNet was not searched.
- **Pełczyński's 2006 paper has not been consulted.** The conjecture is taken from the sources described above.
- **No human expert has reviewed the paper or the formalization.**
- Some works in the bibliography were not available to us. The paper marks them and cites them through other papers.

If you find a gap, or know an earlier reference, also for a single exponent $p\ne2$, please open an issue. Good places to start in the paper are Lemma 3.2, Lemma 4.1 and Proposition 5.1.
