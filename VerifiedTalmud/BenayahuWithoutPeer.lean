import VerifiedTalmud.Catalog
/-! 18b:1–2. The flags mark a peer in First Temple times and in Second Temple times. He left no one like him in either era. Two readings are given: he broke the hail and immersed, or he studied the Sifra of the school of Rav on a winter day. -/
namespace Talmud.BenayahuWithoutPeer
open Catalog

def paragraph1 : List String := ["בן", "איש", "חי", "אטו", "כולי", "עלמא", "בני", "מתי", "נינהו", "אלא", "בן", "איש", "חי", "שאפי'", "במיתתו", "קרוי", "חי", "רב", "פעלים", "מקבצאל", "שריבה", "וקבץ", "פועלים", "לתורה", "והוא", "הכה", "את", "שני", "אריאל", "מואב", "שלא", "הניח", "כמותו", "לא", "במקדש", "ראשון", "ולא", "במקדש", "שני"]
def paragraph2 : List String := ["והוא", "ירד", "והכה", "את", "הארי", "בתוך", "הבור", "ביום", "השלג", "איכא", "דאמרי", "דתבר", "גזיזי", "דברדא", "ונחת", "וטבל", "איכא", "דאמרי", "דתנא", "סיפרא", "דבי", "רב", "ביומא", "דסיתוא."]

def words : List String := paragraph1 ++ paragraph2
abbrev unmatched (peerInFirst peerInSecond : Bool) : Bool := !peerInFirst && !peerInSecond
abbrev readings (hail study : Bool) : Nat := (if hail then 1 else 0) + (if study then 1 else 0)

theorem textualCase  :
    ((words.drop 30).take 9 = ["שלא", "הניח", "כמותו", "לא", "במקדש", "ראשון", "ולא", "במקדש", "שני"]) ∧
    (unmatched false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 46).take 2 = ["ביום", "השלג"]) ∧
    (readings true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenayahuWithoutPeer
