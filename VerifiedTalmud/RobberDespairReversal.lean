import VerifiedTalmud.Catalog
/-! 114a:9–10. The first flag marks a gentile robber. The second selects Rav Ashi’s reading over the reversal proposed next. Rav Yosef’s objection reverses the assignment. The model compares the readings only on the question of despair. -/
namespace Talmud.RobberDespairReversal
open Catalog

def paragraph9 : List String := ["הרי", "אלו", "שלו", "מפני", "שהבעלים", "כו':", "אמר", "רב", "אשי", "לא", "שנו", "אלא", "לסטים", "עובד", "כוכבים", "אבל", "ליסטים", "ישראל", "לא", "סבר", "למחר", "נקיטנא", "ליה", "בדינא"]
def paragraph10 : List String := ["מתקיף", "לה", "רב", "יוסף", "אדרבה", "איפכא", "מסתברא", "עכו\"ם", "דדייני", "בגיתי", "לא", "מייאש", "ישראל", "כיון", "דאמרי", "מימר", "מייאש"]

def words : List String := paragraph9 ++ paragraph10
abbrev despair (gentile ashiReading : Bool) := if ashiReading then gentile else !gentile

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 8).take 1 = ["אשי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 27).take 1 = ["יוסף"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 10 = ["לא", "שנו", "אלא", "לסטים", "עובד", "כוכבים", "אבל", "ליסטים", "ישראל", "לא"]) ∧
    (despair g true = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 7 = ["מתקיף", "לה", "רב", "יוסף", "אדרבה", "איפכא", "מסתברא"]) ∧
    (despair g true ≠ despair g false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RobberDespairReversal
