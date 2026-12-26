# Variation of Fourier partial sums on compact abelian groups: the full range of exponents

[PDF](variation-compact-groups.pdf) · [LaTeX source](variation-compact-groups.tex) · [Lean 4 formalization](lean)

The proofs were found and written by AI systems (OpenAI Codex and Claude, Anthropic). As of December 26, 2026 the paper has been checked only by AI reviewers. **No human expert has reviewed the proofs.** In the Lean proof assistant the negative parts of the two theorems are verified completely, and the positive parts are verified **under one hypothesis**, the variational Carleson theorem on the circle, which is a published theorem but is not formalized. The novelty of the results has not been established.

Let $G$ be a compact metrizable abelian group with normalized Haar measure. For an enumeration of all characters of $G$ let $S_0f=0$ and let $S_mf$ be the sum of the Fourier series of $f$ over the first $m$ characters. The strong $r$-variation of a sequence $(z_m)$ is

$$V^r(z_m:m\ge0)=\sup_{m_0<\cdots<m_J}\Bigl(\sum_{j=1}^J|z_{m_j}-z_{m_{j-1}}|^r\Bigr)^{1/r}.$$

For $1<p<\infty$ let $p'=p/(p-1)$. Consider the estimate

$$\lVert V^r(S_mf:m\ge0)\rVert_p\le C\lVert f\rVert_p\qquad\text{for all }f\in L^p(G).\qquad(\ast)$$

**Theorem A (infinite groups).**
1. There is one enumeration of the characters for which $(\ast)$ holds for all $1<p<\infty$ and $\max(2,p')<r<\infty$, with a constant depending only on $p$ and $r$. For this enumeration $S_mf\to f$ almost everywhere and in $L^p$ for every $f\in L^p(G)$, $1<p<\infty$.
2. If $1<p<\infty$ and $1\le r\le\max(2,p')$, then $(\ast)$ fails for every enumeration.

**Theorem B (finite groups).**
1. Every finite abelian group has an enumeration of its characters for which $(\ast)$ holds in the same range with a constant depending only on $p$ and $r$.
2. If $1\le r\le\max(2,p')$, then along any sequence of finite abelian groups of orders tending to infinity, with arbitrary enumerations, the best constants in $(\ast)$ tend to infinity.

## Please check this part first

Theorem A.1 contains the almost everywhere convergence of Fourier series of $L^p$ functions, $p>1$, for unbounded Vilenkin systems (Theorem 1 of Part I applied to the chain of Corollary 2(c)). This question was described as open by Schipp (2004, Problem 3) and by Persson, Schipp, Tephnadze and Weisz (2022). A claim of this kind from AI systems, without human verification, should be treated with caution until a specialist has read Part I.

## Relation to the literature

- On the circle with the natural order the full range of exponents is due to Oberlin, Seeger, Tao, Thiele and Wright.
- For the Walsh system the variational estimate is contained in work of Hytönen, Lacey and Parissis.
- **Parts of the negative statements are not new:** the failure for $r<p'$ is elementary, and the failure for $r\le2$ follows from work of A. Lewko and M. Lewko.
- In the literature we searched we did not find the positive parts for general groups, or the failure at $r=p'>2$ for an arbitrary enumeration. The search was limited: MathSciNet and the older Russian literature were not checked systematically.

## What is proved in Lean

```lean
theorem theorem_A_i (h : TorusVariation.VariationalCarleson) : Theorem_A_i
theorem theorem_B_i (h : TorusVariation.VariationalCarleson) : Theorem_B_i
theorem theorem_A_ii : Theorem_A_ii
theorem theorem_B_ii : Theorem_B_ii
```

All four use only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `native_decide` or additional axiom.

`VariationalCarleson` is Theorem 1.1 of Oberlin, Seeger, Tao, Thiele and Wright ([arXiv:0910.1555](https://arxiv.org/abs/0910.1555)) for the circle: if $r>2$ and $r'<p<\infty$, then $\lVert V^r(S_nf:n\ge0)\rVert_{L^p(\mathbb T)}\le C\lVert f\rVert_{L^p(\mathbb T)}$ for the symmetric partial sums. We do not know a formal proof of it.

The formal proof differs from the text in several places. All groups are embedded into one universal group, digits have a common base, only finite $r$ is used, sharp cutoffs replace smooth ones, the blocks are glued with an extra frequency on the circle instead of random signs, and in the negative part random coefficients and a Fejér-type test function are used. So the formalization verifies the statements, not every step of the text. The agreement between the four Lean statements and the paper was compared by an AI system.

The statements are in [`Statements.lean`](lean/VariationCompactGroups/CompactVariation/Statements.lean) and the four theorems in [`Main.lean`](lean/VariationCompactGroups/CompactVariation/Main.lean) and [`Necessity.lean`](lean/VariationCompactGroups/CompactVariation/Necessity.lean).

| Paper | Lean (namespace `CompactVariation`) | Modules in [`CompactVariation`](lean/VariationCompactGroups/CompactVariation) |
|---|---|---|
| Part I, §1 (one digit) | `majoranta` | `Digit`, `Maximal`, `Kernels`, `Modulation`, `Majorant` |
| Part I, §§2–3 (pairs, linearized form) | | `Interface`, `Tiles`, `Arcs`, `Decomposition` |
| Part I, §4 (estimate on a tree) | `drzewo_VC` | `TreePointwise`, `TreeNorm`, `TreeBound` |
| Part I, §5 (selection of trees) | `wybor`, `wybor_gest`, `kwadratowe`, `suma` | `Selection`, `SquareFunctions`, `TreeSum` |
| Part I, §§6–7 (weak type, end of the proof) | `slaby_gt`, `slaby_lt`, `czescI` | `WeakType`, `Interpolation`, `PartOne`, `PartOneMain` |
| Part II (block endpoints) | `konce`, `bloki_unimod` | `Universal`, `Sets`, `Chain`, `Dilation`, `ScalesLp`, `Symbols`, `BlockEnds` |
| Part III (Theorems A.1 and B.1) | `theorem_A_i`, `theorem_B_i` | `Transference`, `Embedding`, `LexModel`, `Assembly`, `Extension`, `Sufficiency`, `Main` |
| Part IV (Theorems A.2 and B.2) | `theorem_A_ii`, `theorem_B_ii` | `Necessity` |

The folders `TorusBasis`, `GroupBasis`, `TorusMaximal` and `TorusVariation` contain the parts of the formalizations of [`character-basis`](../character-basis), [`character-basis-groups`](../character-basis-groups), [`maximal-inequality`](../maximal-inequality) and [`variation-bounds`](../variation-bounds) that are used here, copied in their working versions, so this project does not depend on the other folders. Many identifiers are Polish words; the comments are in English.

### Building and checking

The project uses the same versions of Lean and Mathlib as the other projects here and depends only on Mathlib. Install [elan](https://github.com/leanprover/elan) and run:

```
git clone https://github.com/bdobronski/proofs-under-the-tree.git
cd proofs-under-the-tree/variation-compact-groups/lean
lake exe cache get
lake build
```

`lake exe cache get` downloads a compiled Mathlib (several gigabytes). Do not run `lake update`. On Windows, clone into a directory with a short path because of the 260-character path limit. The build should end with `Build completed successfully` and print the axioms used by the main results; each line should list only `propext`, `Classical.choice` and `Quot.sound`. A hypothesis of a theorem, such as `VariationalCarleson`, is not an axiom and is visible in the statement. Style warnings are expected. The build takes a lot of memory; if it stops with `failed to allocate`, run `lake build` again.

## How the paper was checked

- Separate instances of two Claude models (Opus 5.6 and Sonnet 5.6), in new sessions with no access to earlier assessments, each read the complete text and reported no gaps or errors. Claude is also one of the authors, so they may share blind spots.
- The reviewers did not check the quoted theorems at their sources. The statements used were compared with the sources separately by an AI system.

These reviews are not a substitute for review by a specialist. If you find a gap, or know an earlier reference, please open an issue.
