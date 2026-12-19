import VerifiedTalmud.Catalog
/-! 7b:1–2. Yes. Donkey milk people drink. -/
namespace Talmud.DonkeyMilkForJaundice
open Catalog

def paragraph1 : List String := ["הטמא", "והני", "נמי", "מינא", "דטמא", "הוא"]
def paragraph2 : List String := ["ואיכא", "דאמרי", "דסוסים", "וגמלים", "לא", "קא", "מיבעיא", "להו", "דלא", "שתו", "אינשי", "כי", "קמיבעיא", "להו", "דחמור", "דשתו", "אינשי", "ומעלו", "לירקונא", "מאי"]

def words : List String := paragraph1 ++ paragraph2
abbrev asked3985 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["הטמא", "והני", "נמי", "מינא", "דטמא", "הוא"]) ∧
    (asked3985 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["כי", "קמיבעיא", "להו", "דחמור", "דשתו", "אינשי"]) ∧
    (asked3985 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DonkeyMilkForJaundice
