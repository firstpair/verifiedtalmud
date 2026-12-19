import VerifiedTalmud.Catalog
/-! 4b:14. Reading from writing. Reading. -/
namespace Talmud.FatAndMilkSame
open Catalog

def words : List String := ["אלא", "לעולם", "פליגי", "והני", "מילי", "כי", "פליגי", "היכא", "דשני", "קרא", "ממסורת", "אבל", "האי", "חלב", "וחלב", "דכי", "הדדי", "נינהו", "יש", "אם", "למקרא"]

abbrev mikra5113 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 3 = ["דשני", "קרא", "ממסורת"]) ∧
    (mikra5113 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 3 = ["יש", "אם", "למקרא"]) ∧
    (mikra5113 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatAndMilkSame
