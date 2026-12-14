import VerifiedTalmud.Catalog
/-! 16b:11. Add the six additional blessings to the daily eighteen. Assume the usual order in which redemption is seventh and healing eighth. The text gives only the place of insertion. -/
namespace Talmud.TwentyFourFastBlessings
open Catalog

def words : List String := ["ואית", "דאמרי", "כדתניא", "אומר", "לפניהן", "עשרים", "וארבע", "ברכות", "שמונה", "עשרה", "שבכל", "יום", "ומוסיף", "עליהן", "עוד", "שש", "ואותן", "שש", "היכן", "אומרן", "בין", "גואל", "לרופא", "חולי", "ומאריך", "בגאולה", "והן", "עונין", "אחריו", "אמן", "על", "כל", "ברכה", "וברכה", "וכך", "היו", "נוהגין", "בגבולין"]

theorem textualCase (d e : Nat) :
    ((words.drop 5).take 11 = ["עשרים", "וארבע", "ברכות", "שמונה", "עשרה", "שבכל", "יום", "ומוסיף", "עליהן", "עוד", "שש"]) ∧
    (d = 18 → e = 6 → d + e = 24) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g e : Nat) :
    ((words.drop 16).take 8 = ["ואותן", "שש", "היכן", "אומרן", "בין", "גואל", "לרופא", "חולי"]) ∧
    (g = 7 → e = 6 → g + e + 1 = 14) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwentyFourFastBlessings
