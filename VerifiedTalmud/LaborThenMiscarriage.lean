import VerifiedTalmud.Catalog
/-! 8b:21. Then miscarried wind. Gives birth as a zava. -/
namespace Talmud.LaborThenMiscarriage
open Catalog

def words : List String := ["ורמינהי", "קשתה", "שנים", "ולשלישי", "הפילה", "רוח", "או", "כל", "דבר", "שאינו", "של", "קיימא", "הרי", "זו", "יולדת", "בזוב", "ואי", "אמרת", "לידה", "מעלייתא", "היא"]

abbrev zava3651 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["קשתה", "שנים", "ולשלישי", "הפילה", "רוח"]) ∧
    (zava3651 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["הרי", "זו", "יולדת", "בזוב"]) ∧
    (zava3651 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaborThenMiscarriage
