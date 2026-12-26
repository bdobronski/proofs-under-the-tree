# Sharp variation bounds for an ordering of all Fourier characters on the infinite torus

[PDF](variation-bounds.pdf) · [LaTeX source](variation-bounds.tex) · [Lean 4 formalization](lean)

The proof was found and written by AI systems (OpenAI Codex and Claude, Anthropic). The paper has been checked only by AI reviewers. In the Lean proof assistant, part 2 of the main theorem is verified completely, and part 1 is verified **under one hypothesis**, the variational Carleson theorem on the circle, which is a published theorem but is not formalized. **No human expert has reviewed the proof. Part 2 of the theorem below is not new. We cannot be certain that part 1 is new, but we found no earlier proof of it in the literature we searched.**

Let $X=\mathbb T^{\mathbb N}$ be the countable product of circles with its Haar probability measure, and let $\Gamma=\mathbb Z^{(\mathbb N)}$ index its characters $\chi_y$. For an enumeration $y_1,y_2,\ldots$ of $\Gamma$ let $S_0f=0$ and $S_Nf=\sum_{j\le N}\hat f(y_j)\chi_{y_j}$. The strong $r$-variation of a sequence $(z_N)$ is

$$V^r(z_N:N\ge0)=\sup_{N_0<\cdots<N_J}\Bigl(\sum_{j=1}^J|z_{N_j}-z_{N_{j-1}}|^r\Bigr)^{1/r}.$$

For $1<p<\infty$ let $p'=p/(p-1)$. Consider the estimate

$$\lVert V^r(S_Nf:N\ge0)\rVert_p\le C_{p,r}\lVert f\rVert_p\qquad\text{for all }f\in L^p(X).\tag{1.1}$$

**Theorem 1.1.**
1. There is one enumeration, independent of $p$ and $r$, such that for all $1<p<\infty$ and $1\le r<\infty$ the estimate (1.1) holds if and only if $r>\max(2,p')$.
2. For every enumeration and all $1<p<\infty$, $1\le r<\infty$ the estimate (1.1) fails if $r\le2$ or $r<p'$.

For $r=p'>2$ the failure is proved only for the enumeration in part 1.

## Relation to the other papers here

The paper is the last of a series. [`character-basis`](../character-basis) gives an enumeration with bounded partial sum operators, and [`maximal-inequality`](../maximal-inequality) gives an enumeration with a bounded maximal function. The present paper uses the enumeration of `maximal-inequality` and quotes three results from it (Section 3): the representation of the smooth scales by a martingale, and two bounds for signed sums of blocks. The new steps are Lépingle's inequality for the endpoints of the blocks, one additional variable which controls the variations inside all blocks at once, and the counterexamples. Theorem 1.1 contains the maximal inequality, because $V^r$ dominates the supremum.

## Relation to the literature

- **Part 2 is not new.** The obstruction $r\le2$ follows from work of A. Lewko and M. Lewko (2012, 2015), and the obstruction $r<p'$ is elementary.
- On the circle, with symmetric partial sums, the range $r>\max(2,p')$ is a theorem of Oberlin, Seeger, Tao, Thiele and Wright (2012).
- For functions with nonnegative frequencies and a different order, the positive part follows from their theorem by a known reduction to the circle (Defant and Schoolmann, 2020).
- In the literature we searched we did not find part 1 for the full dual. The search was limited; in particular, MathSciNet was not searched.

## What is proved in Lean

```lean
theorem theorem_1_1_ii : Theorem_1_1_ii
theorem theorem_1_1_i (hVC : VariationalCarleson) : Theorem_1_1_i
```

The definitions are in [`Basic.lean`](lean/VariationBounds/Basic.lean).

- `theorem_1_1_ii` has no hypotheses.
- `theorem_1_1_i` has one hypothesis, `VariationalCarleson`. It is Theorem 1.1 of Oberlin, Seeger, Tao, Thiele and Wright ([arXiv:0910.1555](https://arxiv.org/abs/0910.1555)) for the circle: if $r>2$ and $r'<p<\infty$, then $\lVert V^r(S_nf:n\ge0)\rVert_{L^p(\mathbb T)}\le C\lVert f\rVert_{L^p(\mathbb T)}$ for the symmetric partial sums. We do not know a formal proof of it. It is used only for the statement that (1.1) holds if $r>\max(2,p')$. The converse for the enumeration of part 1, including the line $r=p'$, has no hypotheses (`necessity_enum0`).
- Lépingle's inequality, which the paper quotes, is proved (`lepingleTheorem`).

| Paper | Lean (namespace `VariationBounds`) | Module |
|---|---|---|
| Theorem 1.1 | `theorem_1_1_i` (conditional), `theorem_1_1_ii` | [`Main`](lean/VariationBounds/Main.lean) |
| Lemma 2.1 (lexicographic order, all blocks at once) | `MaximalInequality.SeqFun.CircBound.lex`, `lexSum_ext`, `poly_ext` | [`Sufficiency`](lean/VariationBounds/Sufficiency.lean) |
| (R1), (R2), (R3) | `MaximalInequality.Scales.dilation`, `sign_bound`, `blocks_signed` | [`maximal-inequality`](../maximal-inequality/lean) |
| Lépingle's inequality (quoted in the paper) | `lepingleTheorem` | [`Lepingle`](lean/VariationBounds/Lepingle.lean) |
| Lemma 4.1, (4.1) | `var_U_le`, `square_W_le`, `var_endpoints_le` | [`Scales`](lean/VariationBounds/Scales.lean) |
| Lemma 4.2 (pasting) | `disjoint_le`, `paste`, with a slightly larger constant | [`Variation`](lean/VariationBounds/Variation.lean) |
| Sufficiency | `sufficiency` (conditional) | [`Sufficiency`](lean/VariationBounds/Sufficiency.lean) |
| $r<p'$ in every order; $r=p'$ | `not_holds_of_lt_conjExp`, `not_holds_enum0_of_eq` | [`Dirichlet`](lean/VariationBounds/Dirichlet.lean) |
| $r\le2$ in every order | `not_holds_of_le_two` | [`RandomWalk`](lean/VariationBounds/RandomWalk.lean) |
| The introduction, consequences, historical remarks | no | |

Checks of the statements are in [`Checks.lean`](lean/VariationBounds/Checks.lean): for $r=1$ the variation is Mathlib's `eVariationOn`; the functions in (1.1) are measurable, so the negative results do not come from the convention that the norm of a nonmeasurable function is infinite; and part (ii) is written out.

### Building and checking

The project uses the same versions of Lean and Mathlib as the other projects here and depends on [`maximal-inequality`](../maximal-inequality/lean) and [`character-basis`](../character-basis/lean) through relative paths, so keep all folders. Install [elan](https://github.com/leanprover/elan) and run:

```
git clone https://github.com/bdobronski/proofs-under-the-tree.git
cd proofs-under-the-tree/variation-bounds/lean
lake exe cache get
lake build
```

`lake exe cache get` downloads a compiled Mathlib (several gigabytes). Do not run `lake update`. On Windows, clone into a directory with a short path because of the 260-character path limit. The build should end with `Build completed successfully` and print the axioms used by the main results; each line that names a theorem of `VariationBounds` should list only `propext`, `Classical.choice` and `Quot.sound`. A hypothesis of a theorem, such as `VariationalCarleson`, is not an axiom and is visible in the statement. There is no `sorry`, `native_decide` or additional axiom in `VariationBounds`. The remark on `sorry` in the README of [`maximal-inequality`](../maximal-inequality/README.md) applies here as well. Style warnings are expected.

The compiled proof can be checked again from an export file:

```
lake env leanexport VariationBounds -- VariationBounds.theorem_1_1_ii VariationBounds.theorem_1_1_i > export.ndjson
lake env leanchecker --from-export export.ndjson
lake env con-leche --jobs=2 export.ndjson
```

`leanchecker` runs Lean's default kernel and `con-leche` is a separate checker. Both accepted the export for the version in this repository. `con-leche` prints the number of declarations it checked, which should be about 61,500.

## How the paper was checked

- **OpenAI Codex** found the result and wrote the first version of the paper. **Claude (Anthropic)** found the present proof of Lemma 2.1, shortened the paper by references to `maximal-inequality`, and wrote the discussion of the literature and the formalization.
- Separate instances of two Claude models reviewed the complete published text and reported no gaps or errors in it. They did not review the proofs in the other two papers, which were reviewed separately.
- **Lean** verifies the statements listed above. The agreement between the Lean statements and the paper was compared by an AI system.

These reviews are not a substitute for review by a specialist. If you find a gap, or know an earlier reference, please open an issue.
