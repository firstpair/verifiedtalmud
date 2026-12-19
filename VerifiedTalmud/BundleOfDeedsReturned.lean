import VerifiedTalmud.Catalog
/-! 28a:1. Returned. Content. -/
namespace Talmud.BundleOfDeedsReturned
open Catalog

def words : List String := ["אלא", "הא", "דתנן", "מצא", "תכריך", "של", "שטרות", "או", "אגודה", "של", "שטרות", "ה\"ז", "יחזיר", "הכי", "נמי", "דניחא", "ליה", "ללוה", "לאהדורי", "ליה", "למלוה"]

abbrev returned4383 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 10 = ["מצא", "תכריך", "של", "שטרות", "או", "אגודה", "של", "שטרות", "ה\"ז", "יחזיר"]) ∧
    (returned4383 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["דניחא", "ליה", "ללוה", "לאהדורי", "ליה", "למלוה"]) ∧
    (returned4383 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BundleOfDeedsReturned
