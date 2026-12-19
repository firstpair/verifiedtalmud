import VerifiedTalmud.Catalog
/-! 35a:13–14. No. Purchaser; not returned. -/
namespace Talmud.HusbandAsPurchaser
open Catalog

def paragraph13 : List String := ["פשיטא", "שמו", "ליה", "לבעל", "חוב", "ואזל", "איהו", "ושמה", "לבעל", "חוב", "דידיה", "אמרינן", "ליה", "לא", "עדיף", "את", "מגברא", "דאתית", "מיניה", "זבנה", "אורתא", "ויהבה", "במתנה", "ודאי", "הני", "מעיקרא", "אדעתא", "דארעא", "נחות", "ולאו", "אדעתא", "דזוזי", "נחות"]
def paragraph14 : List String := ["שמו", "לה", "לאשה", "ואינסיבא", "או", "שמו", "מינה", "דאשה", "ואינסיבא", "ומתה", "בעל", "בנכסי", "אשתו", "לוקח", "הוי", "לא", "מיהדר", "ולא", "מהדרינן", "ליה"]

def words : List String := paragraph13 ++ paragraph14
abbrev returns4693 : Bool := false

theorem textualCase  :
    ((words.drop 13).take 6 = ["לא", "עדיף", "את", "מגברא", "דאתית", "מיניה"]) ∧
    (returns4693 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 7 = ["בעל", "בנכסי", "אשתו", "לוקח", "הוי", "לא", "מיהדר"]) ∧
    (returns4693 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HusbandAsPurchaser
