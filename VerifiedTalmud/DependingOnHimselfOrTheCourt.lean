import VerifiedTalmud.Catalog
/-! 2b:7–8. The flag says whether he relied on the court. He is exempt. -/
namespace Talmud.DependingOnHimselfOrTheCourt
open Catalog

def paragraph7 : List String := ["זה", "הכלל", "התולה", "בעצמו", "חייב:", "לאיתויי", "מאי", "לאיתויי", "מבעט", "בהוראה"]
def paragraph8 : List String := ["תולה", "בב\"ד", "לאיתויי", "הורו", "ב\"ד", "וידעו", "שטעו", "וחזרו", "בהן", "הא", "בהדיא", "קתני", "לה", "תני", "והדר", "מפרש"]

def words : List String := paragraph7 ++ paragraph8
abbrev liable2317 (reliesOnCourt : Bool) := !reliesOnCourt

theorem textualCase  :
    ((words.drop 2).take 3 = ["התולה", "בעצמו", "חייב:"]) ∧
    (liable2317 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 2 = ["תולה", "בב\"ד"]) ∧
    (liable2317 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DependingOnHimselfOrTheCourt
