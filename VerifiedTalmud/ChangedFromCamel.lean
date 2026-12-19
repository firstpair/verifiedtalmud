import VerifiedTalmud.Catalog
/-! 7a:1. Permitted? No difference. -/
namespace Talmud.ChangedFromCamel
open Catalog

def words : List String := ["אישתני", "מגמל", "שפיר", "דמי", "או", "דלמא", "לא", "שנא"]

abbrev asked4632 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אישתני", "מגמל", "שפיר", "דמי"]) ∧
    (asked4632 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["או", "דלמא", "לא", "שנא"]) ∧
    (asked4632 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChangedFromCamel
