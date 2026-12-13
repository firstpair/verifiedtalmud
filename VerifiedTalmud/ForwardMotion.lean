import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Makkot 2:1:3. Compare two replies to Jeremiah about forward motion. MODELING Compare the common closing words without exporting either answer to a new case. -/
namespace Talmud.ForwardMotion
open Catalog

def shortAnswer : List String := ["הִיא", "עֲלִיָיה", "הִיא", "יְרִידָה."]
def longAnswer : List String := ["אַטְרַחְתְּ", "בָּהּ.", "הִיא", "עֲלִיָיה", "הִיא", "יְרִידָה."]

def response (questioner teacher : Person) (w : List String) :=
  questioner = «rabbi-yirmeyah» ∧ teacher = «rabbi-abahu» ∧ (w = shortAnswer ∨ w = longAnswer)
theorem core (w : List String) (h : response «rabbi-yirmeyah» «rabbi-abahu» w) :
    w.drop (w.length-4) = shortAnswer ∧ 4 ≤ w.length := by
  rcases h.2.2 with rfl|rfl <;> decide
theorem difference (w : List String) (h : response «rabbi-yirmeyah» «rabbi-abahu» w) :
    (w ≠ shortAnswer ↔ w.take 2 = longAnswer.take 2) ∧
    (w ≠ shortAnswer ↔ w.length = shortAnswer.length + 2) := by
  rcases h.2.2 with rfl|rfl <;> decide
theorem sharedEnd (u v : List String) (a : response «rabbi-yirmeyah» «rabbi-abahu» u) (b : response «rabbi-yirmeyah» «rabbi-abahu» v) :
    u.drop (u.length-4) = v.drop (v.length-4) := (core u a).1.trans (core v b).1.symm

end Talmud.ForwardMotion
