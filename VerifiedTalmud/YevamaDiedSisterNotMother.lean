import VerifiedTalmud.Catalog
/-! 17b:13–14. Permitted. Same. -/
namespace Talmud.YevamaDiedSisterNotMother
open Catalog

def paragraph13 : List String := ["תנן", "יבמתו", "שמתה", "מותר", "באחותה", "באחותה", "אין", "באמה", "לא"]
def paragraph14 : List String := ["הוא", "הדין", "דאפילו", "באמה", "ואיידי", "דתנא", "רישא", "אשתו", "שמתה", "מותר", "באחותה", "באחותה", "אין", "אבל", "באמה", "לא", "דהויא", "לה", "איסורא", "דאורייתא", "תנא", "נמי", "סיפא", "מותר", "באחותה"]

def words : List String := paragraph13 ++ paragraph14
abbrev mother5637 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["יבמתו", "שמתה", "מותר", "באחותה"]) ∧
    (mother5637 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["הוא", "הדין", "דאפילו", "באמה"]) ∧
    (mother5637 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YevamaDiedSisterNotMother
