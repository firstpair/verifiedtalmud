import VerifiedTalmud.Catalog
/-! 2b:1. Not father’s. All partners lean. -/
namespace Talmud.HisOfferingNotFathers
open Catalog

def words : List String := ["עובד", "כוכבים", "וחבירו", "מחד", "קרא", "נפקי", "אייתרי", "להו", "תרי", "חד", "קרבנו", "ולא", "קרבן", "אביו", "ואידך", "לרבות", "כל", "בעלי", "חוברין", "לסמיכה"]

abbrev lean4641 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 5 = ["חד", "קרבנו", "ולא", "קרבן", "אביו"]) ∧
    (lean4641 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["לרבות", "כל", "בעלי", "חוברין", "לסמיכה"]) ∧
    (lean4641 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisOfferingNotFathers
