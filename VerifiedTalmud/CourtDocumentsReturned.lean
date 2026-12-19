import VerifiedTalmud.Catalog
/-! 20a:4. Returned. Returned. -/
namespace Talmud.CourtDocumentsReturned
open Catalog

def words : List String := ["מתני׳", "מצא", "איגרות", "שום", "ואיגרות", "מזון", "שטרי", "חליצה", "ומיאונין", "(מתני'", "יבמות", "קז", "ב)", "ושטרי", "בירורין", "וכל", "מעשה", "ב\"ד", "הרי", "זה", "יחזיר"]

abbrev returns4172 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["מצא", "איגרות", "שום", "ואיגרות", "מזון"]) ∧
    (returns4172 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["וכל", "מעשה", "ב\"ד", "הרי", "זה", "יחזיר"]) ∧
    (returns4172 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtDocumentsReturned
