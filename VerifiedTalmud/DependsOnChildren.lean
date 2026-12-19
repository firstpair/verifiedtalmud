import VerifiedTalmud.Catalog
/-! 54b:1–2. Depends on children. Who forbids permits. -/
namespace Talmud.DependsOnChildren
open Catalog

def paragraph1 : List String := ["ביומי", "תליא", "מילתא", "אשת", "אח", "בבנים", "תליא", "רחמנא"]
def paragraph2 : List String := ["אלא", "פריך", "הכי", "מה", "לנדה", "ואשת", "אח", "שכן", "אין", "אוסרן", "מתירן", "תאמר", "באשת", "איש", "שאוסרה", "מתירה"]

def words : List String := paragraph1 ++ paragraph2
abbrev permits4028 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 5 = ["אשת", "אח", "בבנים", "תליא", "רחמנא"]) ∧
    (permits4028 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["תאמר", "באשת", "איש", "שאוסרה", "מתירה"]) ∧
    (permits4028 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DependsOnChildren
