import VerifiedTalmud.Catalog
/-! 27b:3–4. Not fulfilled. Not on father’s animal. -/
namespace Talmud.HisOwnOfferingNotFathers
open Catalog

def paragraph3 : List String := ["יכול", "לא", "יצא", "בקרבן", "אביו", "בבהמה", "שהפריש", "אביו", "מן", "הקלה", "על", "החמורה", "או", "מן", "החמורה", "על", "הקלה", "אבל", "יוצא", "בקרבן", "שהפריש", "אביו", "מן", "הקלה", "על", "הקלה", "או", "מן", "החמורה", "על", "החמורה", "ת\"ל", "קרבנו", "בקרבנו", "הוא", "יוצא", "ואינו", "יוצא", "בקרבנו", "של", "אביו"]
def paragraph4 : List String := ["יכול", "לא", "יצא", "בקרבן", "אביו", "בבהמה", "שהפריש", "אפילו", "מן", "הקלה", "על", "הקלה", "או", "מן", "החמורה", "על", "החמורה", "שהרי", "אין", "מגלח", "נזירותו", "על", "בהמה", "שהפריש", "אביו"]

def words : List String := paragraph3 ++ paragraph4
abbrev fathers4603 : Bool := false

theorem textualCase  :
    ((words.drop 33).take 8 = ["בקרבנו", "הוא", "יוצא", "ואינו", "יוצא", "בקרבנו", "של", "אביו"]) ∧
    (fathers4603 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 58).take 8 = ["שהרי", "אין", "מגלח", "נזירותו", "על", "בהמה", "שהפריש", "אביו"]) ∧
    (fathers4603 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisOwnOfferingNotFathers
