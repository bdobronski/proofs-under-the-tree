/-
This file comes from the project https://github.com/fpvandoorn/carleson, commit 88504dcd, and is
released under the Apache 2.0 license as described in the file Carleson/LICENSE.
MODIFIED in December 2026 for https://github.com/bdobronski/proofs-under-the-tree: adapted from
Lean 4.37.0-rc2 to Lean and Mathlib 4.38.0-rc2. The changes are described in Carleson/ORIGIN.md.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Unique

public section

-- Upstreaming status: seems ready to go; lemmas are usually analogues of existing mathlib lemmas
-- Sometimes, mathlib lemmas need to be renamed along with upstreaming this.
-- The lemmas from the last section should maybe be distributed to different files

noncomputable section

open AddCommGroup Set Function AddSubgroup TopologicalSpace

open Topology

variable {𝕜 B : Type*} [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜]

namespace AddCircle

section Periodic

variable [Archimedean 𝕜] {p : 𝕜} [hp : Fact (0 < p)] (a a' : 𝕜) {f : 𝕜 → B} (hf : f.Periodic p)
include hf

/-- If `f` has period `p`, then every lift of `f` to `AddCircle p` is the same. -/
theorem liftIco_eq_liftIco : liftIco p a f = liftIco p a' f :=
  funext fun q ↦ QuotientAddGroup.induction_on q fun _ ↦ by
    simp_rw [liftIco_coe_apply_of_periodic hf]

/-- If `f` has period `p`, then every lift of `f` to `AddCircle p` is the same. -/
theorem liftIoc_eq_liftIoc : liftIoc p a f = liftIoc p a' f :=
  funext fun q ↦ QuotientAddGroup.induction_on q fun _ ↦ by
    simp_rw [liftIoc_coe_apply_of_periodic hf]

/-- If `f` has period `p`, then every lift of `f` to `AddCircle p` is the same. -/
theorem liftIco_eq_liftIoc : liftIco p a f = liftIoc p a' f :=
  funext fun q ↦ QuotientAddGroup.induction_on q fun _ ↦ by
    rw [liftIco_coe_apply_of_periodic hf, liftIoc_coe_apply_of_periodic hf]

end Periodic

lemma measurePreserving_equivAddCircle {p q : ℝ} [hp : Fact (0 < p)] [hq : Fact (0 < q)] :
    MeasureTheory.MeasurePreserving (⇑(AddCircle.equivAddCircle p q hp.out.ne' hq.out.ne'))
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
  AddMonoidHom.measurePreserving (continuous_equivAddCircle p q hp.out.ne' hq.out.ne')
    (equivAddCircle p q (hp.out.ne') (hq.out.ne')).surjective (by simp)

end AddCircle
