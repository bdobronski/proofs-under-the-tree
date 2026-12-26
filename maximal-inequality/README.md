# A maximal inequality for an ordering of all Fourier characters on the infinite torus

[PDF](maximal-inequality.pdf) · [LaTeX source](maximal-inequality.tex) · [Lean 4 formalization](lean)

The proof was found and written by AI systems (OpenAI Codex and Claude, Anthropic). The paper has been checked only by AI reviewers, and its main theorem has been verified in the Lean proof assistant. **No human expert has reviewed the proof. We cannot be certain that the result is new, but we found no earlier proof of it in the literature we searched.**

Let $X=\mathbb T^{\mathbb N}$ be the countable product of circles with its Haar probability measure. Its characters are the functions $\chi_y(\theta)=e^{2\pi i\sum_jy_j\theta_j}$, where $y$ runs through the group $\Gamma=\mathbb Z^{(\mathbb N)}$ of finitely supported integer sequences. The space $L^p(X)$ is complex.

**Theorem 1.1.** There are an enumeration $y_1,y_2,\ldots$ of all elements of $\Gamma$, which does not depend on $p$, and constants $C_p$, depending only on $p$, such that the partial sums $S_Nf=\sum_{j\le N}\hat f(y_j)\chi_{y_j}$ satisfy

$$\Bigl\lVert\sup_{N\ge1}|S_Nf|\Bigr\rVert_p\le C_p\lVert f\rVert_p\qquad(1<p<\infty,\ f\in L^p(X)).$$

For each such $p$ and $f$ the sums $S_Nf$ converge to $f$ almost everywhere and in $L^p$.

Nothing is claimed about $p=1$ and $p=\infty$, or about other enumerations.

## What this paper proves and what it takes from the first one

The paper [`character-basis`](../character-basis) constructs an enumeration for which the characters form a Schauder basis: the norms of the operators $S_N$ are bounded one at a time. Here the supremum over $N$ is taken inside the norm. The present paper quotes from the first one the classical tools (Lemmas 2.1–2.3 there), the finite tree of frequencies (Section 3 there), and the proofs of the estimates for cylinders (Proposition 5.1 there) and for smooth scales (Lemma 4.1 there). The new steps are:

- one sequence of scales for the trees of all dimensions, and hence one martingale for all of them;
- the comparison of the full blocks with this martingale, with errors that are bounded for arbitrary signs (Proposition 6.1);
- the passage to all partial sums, by averaging over signs and the Carleson–Hunt theorem on the circle.

## Relation to the literature

- For functions with nonnegative frequencies and a different order (by $\prod_jp_j^{y_j}$, $p_j$ the primes) the maximal inequality is a theorem of Defant and Schoolmann (J. Funct. Anal. 279 (2020)). For $p=2$ the almost everywhere convergence is due to Hedenmalm and Saksman (2003). They attribute a class of cases to Duy (2013). The same rule does not give an enumeration of all of $\Gamma$.
- Rubio de Francia (1980) stated negative results for certain increasing families of boxes. They do not concern the enumeration used here.
- In the literature we searched we found neither Theorem 1.1 for the full dual nor its negation. The search was limited; in particular, MathSciNet was not searched.

## What is proved in Lean

```lean
theorem theorem_1_1 : Theorem_1_1
theorem carlesonHunt : CarlesonHunt
```

Neither theorem has hypotheses. The statements `Theorem_1_1` and `CarlesonHunt` are in [`Basic.lean`](lean/MaximalInequality/Basic.lean). The enumeration is chosen before $p$.

The paper quotes the Carleson–Hunt theorem. In Lean it is proved: for every $1<p<\infty$ the maximal function of the symmetric partial sums is bounded on $L^p(\mathbb T)$. The proof starts from the theorem `two_sided_metric_carleson` of the project [fpvandoorn/carleson](https://github.com/fpvandoorn/carleson), the formalization of a generalized Carleson theorem by L. Becker, M. I. de Frutos-Fernández, L. Diedering, F. van Doorn, S. Gouëzel, E. Karunus, E. van de Meent, P. Monticone, J. Mulder-Sohn, J. Portegies, J. Roos, M. Rothgang, J. Sundstrom and J. Tan ([arXiv:2609.31334](https://arxiv.org/abs/2609.31334)). The part of that project which is needed is copied into [`lean/Carleson`](lean/Carleson). It is not our work and is distributed under the [Apache License 2.0](lean/Carleson/LICENSE); [`ORIGIN.md`](lean/Carleson/ORIGIN.md) names the source and lists our changes. The step from it to all $1<p<\infty$ is new code: a weak type bound for general functions, a bound for the oscillation of the Carleson operator on intervals, and a Doob type inequality for dyadic averages.

| Paper | Lean (namespace `MaximalInequality`) | Module |
|---|---|---|
| Theorem 1.1 | `theorem_1_1`, `theorem_1_1_explicit` | [`Main`](lean/MaximalInequality/Main.lean) |
| Carleson–Hunt theorem (quoted in the paper) | `carlesonHunt` | [`WeakType`](lean/MaximalInequality/WeakType.lean), [`Oscillation`](lean/MaximalInequality/Oscillation.lean), [`SharpDoob`](lean/MaximalInequality/SharpDoob.lean), [`Dyadic`](lean/MaximalInequality/Dyadic.lean), [`StrongType`](lean/MaximalInequality/StrongType.lean), [`CarlesonHunt`](lean/MaximalInequality/CarlesonHunt.lean) |
| Lemma 2.1 (tools) | `CharacterBasis.marcinkiewicz_zygmund`, `CharacterBasis.square_function`, `CharacterBasis.norm_lexProj_le`; scalar form `exists_sqBound` | [`character-basis`](../character-basis/lean), [`Martingales`](lean/MaximalInequality/Martingales.lean) |
| Lemma 2.2 (lexicographic order) | `SeqFun.CircBound.lex` | [`Lex`](lean/MaximalInequality/Lex.lean) |
| Section 3, Lemma 3.1 (the tree) | `CharacterBasis.Construction.mem_A_iff_mem_H`, `exists_tree` | [`character-basis`](../character-basis/lean), [`TreeChain`](lean/MaximalInequality/TreeChain.lean) |
| Proposition 4.1 (cylinders) | `cylinders`, `exists_cylinders` | [`Cylinders`](lean/MaximalInequality/Cylinders.lean) |
| Section 5 (scales), (5.1), (5.2) | `RR_eq`, `rr_succ`, `mem_FF_iff_mem_HH`, `one_sub_symU_le` | [`TreeChain`](lean/MaximalInequality/TreeChain.lean), [`Symbols`](lean/MaximalInequality/Symbols.lean) |
| Lemmas 5.1 and 5.2 | `Scales.dilation`, `Scales.square_function_D_le`, `Scales.norm_sum_D_le`, `Scales.max_U_le`, `Scales.signed_D_le` | [`Scales`](lean/MaximalInequality/Scales.lean), [`ScalesLp`](lean/MaximalInequality/ScalesLp.lean) |
| Proposition 6.1 | `sum_abs_symE_le`, `sign_bound` | [`Symbols`](lean/MaximalInequality/Symbols.lean), [`Blocks`](lean/MaximalInequality/Blocks.lean) |
| (7.1), (7.2) | `endpoints_max`, `blocks_signed` | [`Blocks`](lean/MaximalInequality/Blocks.lean) |
| The enumeration, end of the proof | `enum0`, `maximal`, `tendsto_of_maximal` | [`Enumeration`](lean/MaximalInequality/Enumeration.lean), [`Conditional`](lean/MaximalInequality/Conditional.lean) |
| The introduction, historical remarks | no | |

Most intermediate bounds are stated with some finite constant that depends only on $p$. In a few places the formal proof differs from the paper: signs in Lemma 5.2 are treated without duality, and the passage to $L^p(X)$ uses the density of polynomials instead of conditional expectations. Checks of the main statement are in [`Checks.lean`](lean/MaximalInequality/Checks.lean): the partial sums agree with those of `character-basis`, and the enumeration runs through all continuous characters.

If you trust Lean, it is enough to check the definitions behind the statement: [`Basic.lean`](lean/MaximalInequality/Basic.lean), and `haarInf` and `charInf` in [`CharacterBasis/Basic.lean`](../character-basis/lean/CharacterBasis/Basic.lean).

### Building and checking

The project uses the same versions of Lean and Mathlib as [`character-basis`](../character-basis/lean) and depends on it through a relative path, so keep both folders. Install [elan](https://github.com/leanprover/elan) and run:

```
git clone https://github.com/bdobronski/proofs-under-the-tree.git
cd proofs-under-the-tree/maximal-inequality/lean
lake exe cache get
lake build
```

`lake exe cache get` downloads a compiled Mathlib (several gigabytes). Do not run `lake update`. On Windows, clone into a directory with a short path because of the 260-character path limit. The build also compiles `character-basis` and the copied part of the project Carleson. It should end with `Build completed successfully` and print the axioms used by the main results; each line that names a theorem of `MaximalInequality` should list only `propext`, `Classical.choice` and `Quot.sound`. The modules in `MaximalInequality` contain no `sorry`, `native_decide` or additional axiom. Some auxiliary files in `Carleson` contain `sorry`, as in the original project, and Lean reports this in warnings; the printed axioms show that the theorems above do not depend on them. Style warnings are expected.

The compiled proof can be checked again from an export file:

```
lake env leanexport MaximalInequality -- MaximalInequality.theorem_1_1 MaximalInequality.carlesonHunt > export.ndjson
lake env leanchecker --from-export export.ndjson
lake env con-leche --jobs=2 export.ndjson
```

`leanchecker` runs Lean's default kernel and `con-leche` is a separate checker. Both accepted the export for the version in this repository. `con-leche` prints the number of declarations it checked, which should be about 66,900.

## How the paper was checked

- **OpenAI Codex** found the enumeration and the proof and wrote the first version of the paper, using the text of `character-basis`. **Claude (Anthropic)** edited the paper, shortened it by references to `character-basis`, wrote the discussion of the literature and the formalization.
- Separate instances of two Claude models reviewed the complete published text and reported no gaps or errors in it. They did not review the proofs in `character-basis`, which were reviewed with that paper.
- **The authors of the project Carleson** wrote the code in [`lean/Carleson`](lean/Carleson), on which our proof of the Carleson–Hunt theorem is based. They took no part in this work.
- **Lean** verifies the statements listed above. The agreement between the Lean statement and the paper was compared by an AI system.

These reviews are not a substitute for review by a specialist. If you find a gap, or know an earlier reference, please open an issue.
