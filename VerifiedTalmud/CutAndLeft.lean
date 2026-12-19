import VerifiedTalmud.Catalog
/-! 70a:4–5. The flag says whether left. As if most emerged; buried. -/
namespace Talmud.CutAndLeft
open Catalog

def paragraph4 : List String := ["אבל", "מחתך", "ומניח", "מאי", "יקבר", "אדתנא", "סיפא", "יצא", "רובו", "יקבר", "ונפטרה", "מן", "הבכורה", "ליפלוג", "וליתני", "בדידיה", "במה", "דברים", "אמורים", "במחתך", "ומשליך", "אבר", "אבר", "אבל", "מחתך", "ומניח", "יקבר"]
def paragraph5 : List String := ["הכי", "נמי", "קאמר", "בד\"א", "במחתך", "ומשליך", "אבל", "מחתך", "ומניח", "נעשה", "כמי", "שיצא", "רובו", "ויקבר"]

def words : List String := paragraph4 ++ paragraph5
abbrev buried3957 (left : Bool) : Bool := left

theorem textualCase  :
    ((words.drop 0).take 4 = ["אבל", "מחתך", "ומניח", "מאי"]) ∧
    (buried3957 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 8 = ["אבל", "מחתך", "ומניח", "נעשה", "כמי", "שיצא", "רובו", "ויקבר"]) ∧
    (buried3957 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CutAndLeft
