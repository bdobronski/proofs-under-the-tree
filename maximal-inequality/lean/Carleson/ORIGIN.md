# Origin of these files

The files in this folder come from the project https://github.com/fpvandoorn/carleson, commit `88504dcdf4e449265e78c5ba303f6ce6b2977faa` (December 25, 2026), published under the Apache License 2.0 ([LICENSE](LICENSE)). The authors are named in the file headers and in the history of that repository. This is a part of the project: the 101 files needed for `two_sided_metric_carleson`, for the Hilbert kernel on the line and for `partialFourierSum_bound`.

The original uses Lean 4.37.0-rc2; this repository uses 4.38.0-rc2. The changes are limited to adapting the code to the newer version of Mathlib. Changed files (7): `Antichain/AntichainTileCount.lean`, `ForestOperator/Forests.lean`, `ProofData.lean`, `TileExistence.lean`, `ToMathlib/MeasureTheory/Integral/Periodic.lean`, `ToMathlib/MeasureTheory/Measure/NNReal.lean`, `ToMathlib/Topology/Instances/AddCircle/Defs.lean`. The other files are identical to the original.

Some auxiliary files contain `sorry`, as in the original. The theorems used in `MaximalInequality` do not depend on them; this is shown by `#print axioms`.
