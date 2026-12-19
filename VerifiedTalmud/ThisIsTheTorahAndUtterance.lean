import VerifiedTalmud.Catalog
/-! 5a:1. Asked. Not invalid. -/
namespace Talmud.ThisIsTheTorahAndUtterance
open Catalog

def words : List String := ["לא", "ידע", "במאי", "כתב", "רחמנא", "זאת", "התורה", "ואי", "כתב", "רחמנא", "זאת", "התורה", "הוה", "אמינא", "ליפסלו", "כתב", "רחמנא", "מוצא", "שפתיך"]

abbrev invalid4322 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 7 = ["לא", "ידע", "במאי", "כתב", "רחמנא", "זאת", "התורה"]) ∧
    (invalid4322 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["כתב", "רחמנא", "מוצא", "שפתיך"]) ∧
    (invalid4322 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThisIsTheTorahAndUtterance
