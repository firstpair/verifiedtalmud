import VerifiedTalmud.Catalog
/-! 27a:1. Found. Fit field. -/
namespace Talmud.FitToBeAncestral
open Catalog

def words : List String := ["והכא", "קרא", "אשכח", "ודרשי", "לכתוב", "רחמנא", "אם", "משדה", "מקנתו", "אשר", "לא", "שדה", "אחוזתו", "אי", "נמי", "אשר", "לא", "שדה", "אחוזה", "מאי", "משדה", "אחוזתו", "שדה", "שאינה", "ראויה", "להיות", "שדה", "אחוזה", "יצתה", "זו", "שראויה", "להיות", "שדה", "אחוזה:"]

abbrev excluded5481 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["והכא", "קרא", "אשכח", "ודרשי"]) ∧
    (excluded5481 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 5 = ["יצתה", "זו", "שראויה", "להיות", "שדה"]) ∧
    (excluded5481 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FitToBeAncestral
