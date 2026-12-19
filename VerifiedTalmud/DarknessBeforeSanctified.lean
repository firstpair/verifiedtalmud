import VerifiedTalmud.Catalog
/-! 25b:7. Not said. Intercalated. -/
namespace Talmud.DarknessBeforeSanctified
open Catalog

def words : List String := ["מתני׳", "ראוהו", "בית", "דין", "וכל", "ישראל", "נחקרו", "העדים", "ולא", "הספיקו", "לומר", "מקודש", "עד", "שחשיכה", "הרי", "זה", "מעובר"]

abbrev intercalated5112 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 6 = ["ולא", "הספיקו", "לומר", "מקודש", "עד", "שחשיכה"]) ∧
    (intercalated5112 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 3 = ["הרי", "זה", "מעובר"]) ∧
    (intercalated5112 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DarknessBeforeSanctified
