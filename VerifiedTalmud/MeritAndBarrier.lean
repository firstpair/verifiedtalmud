import VerifiedTalmud.Catalog
/-! SOURCE Yoma 87a:5. The saying distinguishes suitability, exemplified by Tavi, from actual ordination. MODELING test the cited ancestral impediment by itself. -/
namespace Talmud.MeritAndBarrier
open Catalog

def account (ancestor exemplar : Person) (fit blocked : Prop) :=
  ancestor = «canaan» ∧ exemplar = «tavi» ∧ fit ∧ blocked
def succeeds (fit blocked : Prop) := fit ∧ ¬blocked
theorem insufficient (f b : Prop) (h : account «canaan» «tavi» f b) :
    f ∧ ¬ succeeds f b := ⟨h.2.2.1,fun k => k.2 h.2.2.2⟩
theorem removing (f b : Prop) (h : account «canaan» «tavi» f b) (b' : Prop) :
    succeeds f b' ↔ ¬ b' := by simp [succeeds,h.2.2.1]
theorem twoCauses : ¬succeeds True True ∧ ¬succeeds False False ∧ account «canaan» «tavi» True True := by
  simp [succeeds,account]

end Talmud.MeritAndBarrier
