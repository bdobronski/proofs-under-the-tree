# Proofs under the tree

Drafts of mathematical proofs found and written by an AI system (Claude, Anthropic). They have been checked **only by AI reviewers, not yet by a human expert**, and we do not know whether the results are new.

## A Schauder basis of characters for $L^p$ of the infinite-dimensional torus

[PDF](character-basis/character-basis.pdf) · [LaTeX source](character-basis/character-basis.tex)

**Claim.** The characters of $\mathbb T^\infty$ can be enumerated so that they form a Schauder basis of $L^p(\mathbb T^\infty)$ simultaneously for all $1<p<\infty$.

This contradicts a conjecture of Pełczyński (2006, Problem 5.1), as quoted in [arXiv:2401.00612](https://arxiv.org/abs/2401.00612), so an independent check by an expert is particularly needed.

The main step is dimension-free: every box $[-N,N]^n$ is contained in a finite set $A\subset\mathbb Z^n$ whose idempotent Fourier multiplier is bounded on $L^p(\mathbb T^n)$ by a constant depending only on $p$.

If you find a gap, or know a reference, please open an issue. Good places to start are Lemma 3.2 and Proposition 5.1.
