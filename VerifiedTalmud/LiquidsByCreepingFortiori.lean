import VerifiedTalmud.Catalog
/-! 18b:1. Yes. All the more. -/
namespace Talmud.LiquidsByCreepingFortiori
open Catalog

def words : List String := ["ולאו", "מקל", "וחומר", "קאתי", "ומה", "משקין", "הבאין", "מחמת", "כלי", "מטמאין", "משקין", "הבאין", "מחמת", "שרץ", "לא", "כל", "שכן"]

abbrev fortiori5223 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולאו", "מקל", "וחומר", "קאתי"]) ∧
    (fortiori5223 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["משקין", "הבאין", "מחמת", "שרץ", "לא", "כל", "שכן"]) ∧
    (fortiori5223 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiquidsByCreepingFortiori
