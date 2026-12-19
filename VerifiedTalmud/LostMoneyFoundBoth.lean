import VerifiedTalmud.Catalog
/-! 23b:6–8. From both. Dead Sea. -/
namespace Talmud.LostMoneyFoundBoth
open Catalog

def paragraph6 : List String := ["תנן", "המפריש", "מעות", "לחטאת", "ואבדו", "והפריש", "אחרים", "תחתיהם", "ואח\"כ", "נמצאו", "המעות", "יביא", "מאלו", "ומאלו", "חטאת", "והשאר", "יפלו", "לנדבה"]
def paragraph7 : List String := ["טעמא", "דמתכפר", "מאלו", "ומאלו", "הא", "מאחד", "יוליכם", "לים", "המלח"]
def paragraph8 : List String := ["לא", "שנא", "מתכפר", "באבודה", "ולא", "שנא", "מתכפר", "בשאינה", "אבודה", "ולא", "שנא", "משך", "ולא", "שנא", "לא", "משך", "תיובתא", "דתרוייהו", "הכא", "נמי", "מילתא", "דפסיקא", "ליה", "קתני", "ומילתא", "דלא", "פסיקא", "ליה", "לא", "קתני"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev both5589 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 4 = ["יביא", "מאלו", "ומאלו", "חטאת"]) ∧
    (both5589 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 5 = ["הא", "מאחד", "יוליכם", "לים", "המלח"]) ∧
    (both5589 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostMoneyFoundBoth
