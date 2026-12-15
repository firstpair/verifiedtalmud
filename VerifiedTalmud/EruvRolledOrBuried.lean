import VerifiedTalmud.Catalog
/-! 35a:18–20. The first flag marks a mishap before dark, the second a mishap. Though the food is still there, under the heap it is not an eruv. The first flag marks food that rolled away, the second food buried under a heap. Rolled food might be blown back by the wind, so one might think it is an eruv; the mishna teaches it is not. -/
namespace Talmud.EruvRolledOrBuried
open Catalog

def paragraph18 : List String := ["וצריכי", "דאי", "תנא", "נתגלגל", "משום", "דליתא", "גביה", "אבל", "נפל", "עליו", "גל", "דאיתיה", "גביה", "אימא", "ליהוי", "עירוב"]
def paragraph19 : List String := ["ואי", "תנא", "נפל", "עליו", "גל", "משום", "דמיכסי", "אבל", "נתגלגל", "זימנין", "דאתי", "זיקא", "ומייתי", "ליה", "אימא", "ליהוי", "עירוב", "צריכא:"]
def paragraph20 : List String := ["או", "נשרף", "תרומה", "ונטמאת:", "למה", "לי", "תנא", "נשרף"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev eruvHolds (mishapBeforeDark mishap : Bool) : Bool := !(mishap && mishapBeforeDark)
abbrev mightReturn (rolled covered : Bool) : Bool := rolled && !covered

theorem textualCase  :
    ((words.drop 7).take 9 = ["אבל", "נפל", "עליו", "גל", "דאיתיה", "גביה", "אימא", "ליהוי", "עירוב"]) ∧
    (eruvHolds true true = false ∧ eruvHolds false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 5 = ["זימנין", "דאתי", "זיקא", "ומייתי", "ליה"]) ∧
    (mightReturn true false = true ∧ mightReturn false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EruvRolledOrBuried
