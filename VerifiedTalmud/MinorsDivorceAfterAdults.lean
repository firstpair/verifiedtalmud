import VerifiedTalmud.Catalog
/-! 96a:18. The flags say whether the first was an adult’s and the second a minor’s. Not effective. -/
namespace Talmud.MinorsDivorceAfterAdults
open Catalog

def words : List String := ["לרבנן", "דאמרי", "יש", "גט", "אחר", "גט", "ה\"מ", "בגדול", "אחר", "גדול", "או", "בקטן", "אחר", "קטן", "אבל", "קטן", "אחר", "גדול", "לא", "מהני:"]

abbrev effective2645 (firstAdult secondMinor : Bool) : Bool := !(firstAdult && secondMinor)

theorem textualCase  :
    ((words.drop 0).take 14 = ["לרבנן", "דאמרי", "יש", "גט", "אחר", "גט", "ה\"מ", "בגדול", "אחר", "גדול", "או", "בקטן", "אחר", "קטן"]) ∧
    (effective2645 true false = true ∧ effective2645 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["אבל", "קטן", "אחר", "גדול", "לא", "מהני:"]) ∧
    (effective2645 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorsDivorceAfterAdults
