# Proofs under the tree

Drafts of mathematical proofs found and written by an AI system (Claude, Anthropic). They have been checked **only by AI reviewers and, where stated below, by the Lean proof assistant under explicit assumptions; no human expert has checked them yet**, and we do not know whether the results are new.

## A Schauder basis of characters for $L^p$ of the infinite-dimensional torus

[PDF](character-basis/character-basis.pdf) · [LaTeX source](character-basis/character-basis.tex) · [Lean 4 formalization](character-basis/lean/CharacterBasis.lean)

**Claim.** The characters of $\mathbb T^\infty$ can be enumerated so that they form a Schauder basis of $L^p(\mathbb T^\infty)$ simultaneously for all $1<p<\infty$.

This contradicts a conjecture of Pełczyński (2006, Problem 5.1), as quoted in [arXiv:2401.00612](https://arxiv.org/abs/2401.00612), so an independent check by an expert is particularly needed.

The main step is dimension-free: every box $[-N,N]^n$ is contained in a finite set $A\subset\mathbb Z^n$ whose idempotent Fourier multiplier is bounded on $L^p(\mathbb T^n)$ by a constant depending only on $p$.

If you find a gap, or know a reference, please open an issue. Good places to start are Lemma 3.2 and Proposition 5.1 of the paper, and the statements listed under "What is worth checking by hand" below.

### What is checked by machine

Lean 4 with Mathlib verifies the following **conditional** statement: if the two classical theorems below hold, then Theorem 1.1 (the claim above) and Theorem 1.2 (the dimension-free step) of the paper hold.

```lean
theorem theorem_1_1 (hR : RieszTheorem) (hB : BurkholderTheorem) : Theorem_1_1
theorem theorem_1_2 (hR : RieszTheorem) (hB : BurkholderTheorem) : Theorem_1_2
```

The two assumptions are hypotheses of the theorems, not axioms, and they are **not proved** in Lean:

1. **M. Riesz** (`RieszTheorem`). For every $1<p<\infty$ there is a constant $\rho$ such that, for every trigonometric polynomial on $\mathbb T$,
   $\lVert\sum_{k\ge0}a_ke^{2\pi iks}\rVert_p\le\rho\,\lVert\sum_ka_ke^{2\pi iks}\rVert_p$.
2. **Burkholder** (`BurkholderTheorem`). For every $1<p<\infty$ there is a constant $c$ such that, for every real-valued $L^p$-martingale on a probability space with differences $d_0,d_1,\dots$ (the initial term $d_0$ included), every $J$ and all constant signs $\varepsilon_j=\pm1$,
   $\lVert\sum_{j\le J}\varepsilon_jd_j\rVert_p\le c\,\lVert\sum_{j\le J}d_j\rVert_p$.

Both are well known. We took them from [arXiv:2609.08603](https://arxiv.org/abs/2609.08603) (Section 1) and [arXiv:1012.4850](https://arxiv.org/abs/1012.4850) (Theorem 1.1.1), which quote them without proof; we have not consulted the original papers. For $p=2$ both are proved in the Lean file, as a sanity check only.

The paper also quotes the Kahane–Khintchine inequality. The case needed here (inner product spaces) is proved in Lean, so it is not an assumption.

The file contains no `sorry`, and `#print axioms` reports only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. This command does not list the two assumptions; they are visible in the statements above.

### What is not checked

- **Novelty.** We have not established whether the result is new. We found no proof in the literature we searched, but that search was limited.
- **The wording of Pełczyński's conjecture.** We know it only as quoted in arXiv:2401.00612 and have not seen the original. The conjecture is not stated in Lean, so Lean does not verify that the result contradicts it.
- **The two assumptions**, for $p\ne2$.
- **That the Lean statements say what the paper says.** This was compared by AI agents, not by a human.
- **Some parts of the paper**: the growth of the norms of boxes (introduction), Example 3.1, Remarks 5.2 and 6.1, the value $1/\sin(\pi/p)$ of the norm of the Riesz projection, and the equality of the norms of $T_F$ on $\mathbb T^n$ and $\mathbb T^\infty$ (Lean has only the inequality that the proof uses). The standard fact that every continuous character of $\mathbb T^\infty$ is some $\chi_y$ with $y\in\mathbb Z^{(\infty)}$ is not in Lean either: there the characters are indexed by $\mathbb Z^{(\infty)}$ from the start.

The PDF and the LaTeX source were written before the formalization and do not mention it.

### What is worth checking by hand

If you trust Lean, it is enough to read the definitions behind the final statements in [`CharacterBasis.lean`](character-basis/lean/CharacterBasis.lean): `Theorem_1_1`, `IsSchauderBasis`, `charInfLp`, `charInf`, `haarInf`; `Theorem_1_2`, `T`, `multiplier`, `coeff`, `charN`, `haarN`; and the assumptions `RieszTheorem`, `RieszBound`, `BurkholderTheorem`, `BurkholderBound`, `mdiff`. The header of the file lists where each lemma of the paper is. The header is in English; the comments inside the file are in Polish.

### Building the Lean file

Versions: Lean `v4.38.0-rc2` and Mathlib `v4.38.0-rc2` (commit `3b556f815b813d7d43e156c4ffc2c07abb413ce0`), pinned in [`lean-toolchain`](character-basis/lean/lean-toolchain) and [`lake-manifest.json`](character-basis/lean/lake-manifest.json).

1. Install [elan](https://github.com/leanprover/elan), the Lean version manager. It picks the right Lean version by itself.
2. Run:

   ```
   git clone https://github.com/bdobronski/proofs-under-the-tree.git
   cd proofs-under-the-tree/character-basis/lean
   lake exe cache get
   lake build
   ```

`lake exe cache get` downloads a compiled Mathlib (several gigabytes); without it Mathlib is compiled from source, which takes hours. The build should end with `Build completed successfully`. A few style warnings are expected. The build also prints the axioms used by each theorem listed at the end of the file. Do not run `lake update`, because it changes the pinned versions.
