import VerifiedTalmud.LastingMarks

namespace Talmud.LivingSupport
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:7:1–4.
MODELING: Reuse the mark and support distinctions of Jerusalem Gittin 2:3. For Eruvin’s separate tests compare only Meir’s exclusion of living sideposts and Yose the Galilean’s exclusions for documents. Fix detachment and delivery as otherwise satisfied. -/

def post (p : Option Person) (living : Prop) :=
  p=none ∨ (p=some «rabbi-meir» ∧ ¬living)

theorem obstruction (d l f : Prop)
    (h : LastingMarks.valid (some «rabbi-yose-hagelili») d l f) :
    post (some «rabbi-meir») l := by
  unfold LastingMarks.valid at h
  unfold post
  grind

theorem converseFailure (l f : Prop) :
    (post (some «rabbi-meir») l ∧ ¬LastingMarks.valid (some «rabbi-yose-hagelili») True l f)
      ↔ ¬l ∧ f := by
  unfold post LastingMarks.valid
  grind

theorem separateGrounds (l f : Prop) :
    (post (some «rabbi-meir») l ∧
      (∀ d, ¬LastingMarks.valid (some «rabbi-yose-hagelili») d l f)) ↔ ¬l ∧ f := by
  rw [LastingMarks.impossible]
  unfold post
  grind

end Talmud.LivingSupport
