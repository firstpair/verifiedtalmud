import VerifiedTalmud.Catalog
/-! 32a:1–2. Stipulate. Own first. -/
namespace Talmud.StipulateBeforeCourt
open Catalog

def paragraph1 : List String := ["תרי", "מגו", "תלתא", "ואי", "נמי", "תרי", "סהדי", "דפלגת", "באפי", "בי", "תלתא"]
def paragraph2 : List String := ["א\"ל", "מנא", "לך", "הא", "א\"ל", "דתנן", "אם", "יש", "שם", "ב\"ד", "מתנה", "בפניהם", "אין", "שם", "ב\"ד", "בפני", "מי", "יתנה", "שלו", "קודם"]

def words : List String := paragraph1 ++ paragraph2
abbrev ownFirst5551 : Bool := true

theorem textualCase  :
    ((words.drop 17).take 6 = ["אם", "יש", "שם", "ב\"ד", "מתנה", "בפניהם"]) ∧
    (ownFirst5551 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 8 = ["אין", "שם", "ב\"ד", "בפני", "מי", "יתנה", "שלו", "קודם"]) ∧
    (ownFirst5551 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StipulateBeforeCourt
