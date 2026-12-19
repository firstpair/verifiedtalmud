import VerifiedTalmud.Catalog
/-! 35a:1. Hidden written. Intentional too. -/
namespace Talmud.LiableForIntentional
open Catalog

def words : List String := ["להכי", "כתבה", "רחמנא", "לעדות", "גבי", "שבועת", "ביטוי", "וגבי", "טומאת", "מקדש", "וקדשיו", "דבכולן", "נאמר", "בהן", "ונעלם", "וכאן", "לא", "נאמר", "בהן", "ונעלם", "לחייב", "על", "המזיד", "כשוגג:"]

abbrev liable4637 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 4 = ["דבכולן", "נאמר", "בהן", "ונעלם"]) ∧
    (liable4637 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["לחייב", "על", "המזיד", "כשוגג:"]) ∧
    (liable4637 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiableForIntentional
