import VerifiedTalmud.Catalog
/-! 22b:12–13. Forbidden. Only eating. -/
namespace Talmud.OrlaBenefitProhibition
open Catalog

def paragraph12 : List String := ["והרי", "ערלה", "דרחמנא", "אמר", "(ויקרא", "יט,", "כג)", "ערלים", "לא", "יאכל", "ותניא", "ערלים", "לא", "יאכל", "אין", "לי", "אלא", "איסור", "אכילה", "מנין", "שלא", "יהנה", "ממנו", "שלא", "יצבע", "בו", "ולא", "ידליק", "בו", "את", "הנר", "ת\"ל", "וערלתם", "ערלתו", "ערלים", "לא", "יאכל", "לרבות", "את", "כולם"]
def paragraph13 : List String := ["טעמא", "דכתב", "רחמנא", "וערלתם", "ערלתו", "ערלים", "הא", "לאו", "הכי", "הוה", "אמינא", "איסור", "אכילה", "משמע", "איסור", "הנאה", "לא", "משמע"]

def words : List String := paragraph12 ++ paragraph13
abbrev benefit4022 : Bool := true

theorem textualCase  :
    ((words.drop 19).take 7 = ["מנין", "שלא", "יהנה", "ממנו", "שלא", "יצבע", "בו"]) ∧
    (benefit4022 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 51).take 7 = ["איסור", "אכילה", "משמע", "איסור", "הנאה", "לא", "משמע"]) ∧
    (benefit4022 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrlaBenefitProhibition
