import VerifiedTalmud.Catalog
/-! 95a:4–6. Her prohibition. Does not forbid. -/
namespace Talmud.HerSisterDoesNotForbid
open Catalog

def paragraph4 : List String := ["לפי", "שבתחלה", "הוא", "מותר", "בכל", "הנשים", "שבעולם", "והיא", "מותרת", "בכל", "האנשים", "שבעולם", "קדשה", "הוא", "אוסרה", "והיא", "אסרתו", "מרובה", "איסור", "שאסרה", "מאיסור", "שאסרתהו", "שהוא", "אסרה", "בכל", "אנשי'", "שבעולם", "והיא", "לא", "אסרתהו", "אלא", "בקרובותיה"]
def paragraph5 : List String := ["והלא", "דין", "הוא", "ומה", "הוא", "שאסרה", "בכל", "אנשים", "שבעולם", "שגגה", "באסור", "לה", "אינה", "נאסרת", "במותר", "לה", "היא", "שלא", "אסרתהו", "אלא", "בקרובותיה", "שגג", "באסור", "לו", "אינו", "דין", "שלא", "נאסר", "לו", "במותר", "לו"]
def paragraph6 : List String := ["וזה", "הדין", "לשוגג", "למזיד", "מנין", "ת\"ל", "אותה", "אותה", "שכיבתה", "אוסרתה", "ואין", "שכיבת", "אחותה", "אוסרתה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev forbids5086 : Bool := false

theorem textualCase  :
    ((words.drop 17).take 5 = ["מרובה", "איסור", "שאסרה", "מאיסור", "שאסרתהו"]) ∧
    (forbids5086 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 73).take 4 = ["ואין", "שכיבת", "אחותה", "אוסרתה"]) ∧
    (forbids5086 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HerSisterDoesNotForbid
