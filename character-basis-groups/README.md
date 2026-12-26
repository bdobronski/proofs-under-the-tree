# Schauder bases of characters on compact metrizable abelian groups

[PDF](character-basis-groups.pdf) · [LaTeX source](character-basis-groups.tex) · [Lean 4 formalization](lean)

The proof was found and written by an AI system (Claude, Anthropic). The paper has been checked only by AI reviewers, and its main theorem has been verified in the Lean proof assistant. **No human expert has reviewed the proof. We cannot be certain that the result is new, but we found no earlier proof of it in the literature we searched.**

A *character* of a compact abelian group $G$ is a continuous homomorphism from $G$ to the unit circle. The space $L^p(G)$ is complex and is taken with respect to the Haar probability measure.

**Theorem 1.1.** There are constants $K_p$, $1<p<\infty$, depending only on $p$, with the following property. For every compact metrizable abelian group $G$ there is an enumeration of all its characters which is a Schauder basis of $L^p(G)$ for every $1<p<\infty$, and whose partial sum operators have norm at most $K_p$ on $L^p(G)$. If $G$ is finite, the enumeration is finite and "Schauder basis" means a linear basis.

Convergence is in norm and in the given order. Nothing is claimed about unconditional or pointwise convergence, or about $p=1$ and $p=\infty$. Metrizability cannot be omitted.

## What this paper proves and what it takes from the other one

For $G=\mathbb T^\infty$ this is the theorem of the paper in [`character-basis`](../character-basis). The present paper reduces the general case to Theorem 1.2 of that paper, a dimension-free statement on the tori $\mathbb T^n$:

- **Theorem 1.3 (proved here).** If Theorem 1.2 holds with constants $C_p$, then Theorem 1.1 holds with $K_p=C_p(3+2\rho_p+2Y_p)$. Here $\rho_p$ is the norm of the Riesz projection on $L^p(\mathbb T)$, and $Y_p$ is a constant for finite groups that depends only on $p$.
- **Theorem 1.2 (not proved here).** On paper, Theorem 1.1 depends on its proof in [`character-basis`](../character-basis). If every character of $G$ has finite order, Theorem 1.2 is not needed (Remark 6.1).

In Lean both parts are formally proved: the proof of Theorem 1.1 uses the formal proof of Theorem 1.2 from the other project.

## Relation to the literature

- Hewitt and Ritter (*Fourier series on certain solenoids*, Math. Ann. 257 (1981), (1.6)) ask, among other questions, how to arrange the characters of an infinite compact metric abelian group into increasing finite blocks so that $\lVert S_nf\rVert_p\le A_p\lVert f\rVert_p$ for $1<p<\infty$. Theorem 1.1 gives such an arrangement. It does not address their questions on pointwise convergence, summability and uniqueness.
- For products of finite cyclic groups the uniform bound is attributed to W.-S. Young (1976). Lemma 4.2 is a finite form of it and is not presented as new. We could not consult Young's paper.
- In the literature we searched we found neither Theorem 1.1 for general $G$ nor its negation. The search was limited; in particular, MathSciNet was not searched.

## What is proved in Lean

```lean
theorem theorem_1_1 : Theorem_1_1
```

The theorem has no hypotheses. The statement `Theorem_1_1` is in [`Basic.lean`](lean/CharacterBasisGroups/Basic.lean): the constants are chosen before $G$, and the enumeration before $p$.

| Paper | Lean (namespace `CharacterBasisGroups`) | Module |
|---|---|---|
| Theorem 1.1 | `theorem_1_1` | [`Main`](lean/CharacterBasisGroups/Main.lean) |
| Theorem 1.2 | `CharacterBasis.theorem_1_2`, used in `modelBoxes` | [`character-basis`](../character-basis/lean), [`Model`](lean/CharacterBasisGroups/Model.lean) |
| Theorem 1.3, with the explicit $K_p$ | not stated separately; the reduction is contained in the proof of `theorem_1_1` | |
| Lemma 2.1 (lexicographic half-spaces) | `exists_multBound_lex` | [`Model`](lean/CharacterBasisGroups/Model.lean) |
| Lemma 3.1 (intervals in a cyclic group) | `cyclicBound` | [`Cyclic`](lean/CharacterBasisGroups/Cyclic.lean) |
| Lemma 4.1 (moments) | `rosenthal`, with a slightly larger constant | [`FiniteGroups`](lean/CharacterBasisGroups/FiniteGroups.lean) |
| Lemma 4.2 (finite groups) | `finiteGroupBound` | [`FiniteGroups`](lean/CharacterBasisGroups/FiniteGroups.lean) |
| Lemma 5.1 (transfer) | `transferStatement` | [`Transfer`](lean/CharacterBasisGroups/Transfer.lean) |
| Inequalities (6.1) | `modelCuts`, `multBound_model_fst` | [`Model`](lean/CharacterBasisGroups/Model.lean) |
| Characters separate points; density; countability | `characterFacts`, `exists_char_ne` | [`Characters`](lean/CharacterBasisGroups/Characters.lean) |
| Section 6, enumeration and basis | `enumerate`, `basis_of_bound`, `exists_step`, `theorem_1_1_of` | [`Enumeration`](lean/CharacterBasisGroups/Enumeration.lean), [`Assembly`](lean/CharacterBasisGroups/Assembly.lean) |
| The introduction, historical remarks, necessity of metrizability | no | |

Most intermediate bounds are stated with some finite constant that depends only on $p$; the explicit values in the paper are not part of the formal statements. Two checks of the main statement are in [`Checks.lean`](lean/CharacterBasisGroups/Checks.lean): the operators whose norms are bounded are the partial sum operators of the basis (`partialSum_eq_multiplier`), and the theorem applies to $\mathbb T^\infty$ (`theorem_1_1_torus`).

If you trust Lean, it is enough to check the definitions behind the statement: `Theorem_1_1`, `charG` and `charGLp` in [`Basic.lean`](lean/CharacterBasisGroups/Basic.lean), and `IsSchauderBasis`, `multiplier` and `coeff` in [`CharacterBasis/Basic.lean`](../character-basis/lean/CharacterBasis/Basic.lean).

### Building and checking

The project uses the same versions of Lean and Mathlib as [`character-basis`](../character-basis/lean) and depends on it through a relative path, so keep both folders. Install [elan](https://github.com/leanprover/elan) and run:

```
git clone https://github.com/bdobronski/proofs-under-the-tree.git
cd proofs-under-the-tree/character-basis-groups/lean
lake exe cache get
lake build
```

`lake exe cache get` downloads a compiled Mathlib (several gigabytes). Do not run `lake update`. On Windows, clone into a directory whose path has at most about 50 characters because of the 260-character path limit. The build also compiles `character-basis` and took about 15 minutes on a laptop. It should end with `Build completed successfully` and print the axioms used by eleven results; each line should list only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `native_decide` or additional axiom. Style warnings are expected.

The compiled proof can be checked again from an export file:

```
lake env leanexport CharacterBasisGroups -- CharacterBasisGroups.theorem_1_1 > export.ndjson
lake env leanchecker --from-export export.ndjson
lake env con-leche --jobs=4 export.ndjson
```

`leanchecker` runs Lean's default kernel and `con-leche` is a separate checker. Both accepted the export for the version in this repository. `con-leche` prints the number of declarations it checked, which should be about 66,500.

## How the paper was checked

- **Claude (Anthropic)** found the proof and wrote the paper and most of the formalization. Separate instances of two Claude models reviewed the complete published text and reported no gaps or errors in it. They did not review the proof of Theorem 1.2, which was reviewed with the paper in `character-basis`.
- **OpenAI Codex** reviewed an earlier version of the paper, with longer proofs of some steps, and wrote the Lean module [`Enumeration`](lean/CharacterBasisGroups/Enumeration.lean).
- **Lean** verifies the statements listed above. The agreement between the Lean statement and the paper was compared by an AI system.

These reviews are not a substitute for review by a specialist. If you find a gap, or know an earlier reference, please open an issue.
