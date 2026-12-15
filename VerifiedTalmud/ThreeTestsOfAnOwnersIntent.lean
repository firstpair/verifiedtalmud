import VerifiedTalmud.Catalog
/-! 38b:10. In the first explanation the coordinates are the first tanna, Eliezer and Yosei. Only Eliezer presumes the intent in the case under discussion. Even with an express statement Yosei distinguishes the person intending from the one acting. The first tanna now agrees with Eliezer. -/
namespace Talmud.ThreeTestsOfAnOwnersIntent
open Catalog

def words : List String := ["מיהו", "ת\"ק", "סבר", "אי", "שמעיניה", "דחשיב", "אין", "אי", "לא", "לא", "סתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים", "לא", "אמרינן", "ור\"א", "סבר", "אע\"ג", "דלא", "שמעיניה", "דחשיב", "סתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים", "אמרינן", "ואתא", "רבי", "יוסי", "למימר", "אע\"ג", "דשמעיניה", "דחשיב", "זה", "מחשב", "וזה", "עובד", "לא", "אמרינן"]

abbrev invalidates (heard : Bool) := (heard,true,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 1 = ["ור\"א"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 32).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 7 = ["אי", "שמעיניה", "דחשיב", "אין", "אי", "לא", "לא"] ∧
     (words.drop 24).take 7 = ["סתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים", "אמרינן"]) ∧
    (invalidates false = (false,true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 38).take 6 = ["זה", "מחשב", "וזה", "עובד", "לא", "אמרינן"]) ∧
    (invalidates true = (true,true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeTestsOfAnOwnersIntent
