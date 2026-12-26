# Origin and license of these files

The Lean files in this folder are not our work. They are a part of the project **Carleson**, https://github.com/fpvandoorn/carleson, at commit [`88504dcdf4e449265e78c5ba303f6ce6b2977faa`](https://github.com/fpvandoorn/carleson/tree/88504dcdf4e449265e78c5ba303f6ce6b2977faa) (December 25, 2026).

**Authors**, as listed by the project: Lars Becker, María Inés de Frutos-Fernández, Leo Diedering, Floris van Doorn, Sébastien Gouëzel, Evgenia Karunus, Edward van de Meent, Pietro Monticone, Jasper Mulder-Sohn, Jim Portegies, Joris Roos, Michael Rothgang, James Sundstrom and Jeremy Tan. Further contributors are named in the headers of some files and in the [history of the project](https://github.com/fpvandoorn/carleson/graphs/contributors). They took no part in the present repository and have not reviewed or endorsed it.

**License:** Apache License 2.0, copied in [`LICENSE`](LICENSE). It applies to the files in this folder, including our changes to them. The project has no `NOTICE` file. All copyright notices of the original files are kept.

**To cite the project:** L. Becker et al., *Formalizing Carleson's Theorem in Lean*, [arXiv:2609.31334](https://arxiv.org/abs/2609.31334). The mathematical proof is described in L. Becker et al., *A blueprint for the formalization of Carleson's theorem on convergence of Fourier series*, [arXiv:2405.06423](https://arxiv.org/abs/2405.06423), and in L. Becker, F. van Doorn, A. Jamneshan, R. Srivastava and C. Thiele, *Carleson operators on doubling metric measure spaces*, [arXiv:2508.05563](https://arxiv.org/abs/2508.05563).

## What is copied and what is changed

The folder contains the 101 files needed for `two_sided_metric_carleson`, for the Hilbert kernel on the line and for `partialFourierSum_bound`. The original uses Lean 4.37.0-rc2, this repository uses 4.38.0-rc2, and the changes only adapt the code to the newer version. Seven files are changed, and each says so in its first lines:

| File | Change |
|---|---|
| `Antichain/AntichainTileCount.lean`, `ForestOperator/Forests.lean`, `ProofData.lean`, `TileExistence.lean` | a named argument of Mathlib lemmas is now `X` instead of `α` |
| `ToMathlib/MeasureTheory/Integral/Periodic.lean` | two Mathlib lemmas are called with one argument less |
| `ToMathlib/MeasureTheory/Measure/NNReal.lean` | the measure on `ℝ≥0` is defined through `NNReal.toReal` instead of `Subtype.val`; one lemma added, several proofs rewritten |
| `ToMathlib/Topology/Instances/AddCircle/Defs.lean` | four lemmas removed, calls adapted to the versions in Mathlib |

The other 94 files are identical to the original.

Some auxiliary files contain `sorry`, as in the original. The theorems used in `MaximalInequality` do not depend on them; this is shown by `#print axioms`.
