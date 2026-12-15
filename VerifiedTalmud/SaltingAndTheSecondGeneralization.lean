import VerifiedTalmud.Catalog
/-! 20a:14–15. The first reading singles out the meal offering regardless of the accompanying items. Use required accompanying items as the stated resemblance, taking that property for granted in the meal offering itself. -/
namespace Talmud.SaltingAndTheSecondGeneralization
open Catalog

def paragraph14 : List String := ["הכי", "קאמר", "אימא", "קרבן", "כלל", "ומנחה", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "מנחה", "אין", "מידי", "אחרינא", "לא"]
def paragraph15 : List String := ["הדר", "אמר", "על", "כל", "קרבנך", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "שאחרים", "באין", "חובה", "לה", "אף", "כל", "שאחרים", "באין", "חובה", "לה"]

def words : List String := paragraph14 ++ paragraph15
abbrev salt (again meal companions : Bool) := meal || (again && companions)

theorem textualCase (m c : Bool) :
    ((words.drop 7).take 7 = ["כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט"]) ∧
    (salt false m c = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (m c : Bool) :
    ((words.drop 26).take 9 = ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט"] ∧
     (words.drop 42).take 6 = ["אף", "כל", "שאחרים", "באין", "חובה", "לה"]) ∧
    (salt true m c ≠ salt false m c ↔ m = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.SaltingAndTheSecondGeneralization
