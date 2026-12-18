import VerifiedTalmud.Catalog
/-! 54b:1. The flag says whether she saw blood. The Gemara asks. -/
namespace Talmud.BirthDaysCountForZiva
open Catalog

def words : List String := ["ימי", "לידה", "שאינה", "רואה", "בהן", "מהו", "שיעלו", "לספירת", "זיבתה"]

abbrev counts3187 (sawBlood : Bool) : Bool := !sawBlood

theorem textualCase  :
    ((words.drop 0).take 5 = ["ימי", "לידה", "שאינה", "רואה", "בהן"]) ∧
    (counts3187 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["מהו", "שיעלו", "לספירת", "זיבתה"]) ∧
    (counts3187 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirthDaysCountForZiva
