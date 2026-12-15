import VerifiedTalmud.Catalog
/-! 54a:11–15. Compare compensatory and atoning aims as corrective purposes. Hold that purpose fixed while varying deliberate violation. Order the cases as acceptance of the offering, eating the tithed food and use of immersed vessels. Limit the model to the cited corrective acts. -/
namespace Talmud.CorrectiveIntentAndInadvertentActs
open Catalog

def paragraph11 : List String := ["הכי", "השתא", "התם", "גברא", "לשלומי", "קא", "מיכוין", "אנן", "ניקום", "וליקנסיה"]
def paragraph12 : List String := ["ת\"ש", "דם", "שנטמא", "וזרקו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה"]
def paragraph13 : List String := ["אמר", "לך", "ר\"מ", "הכי", "השתא", "התם", "גברא", "לכפורי", "קא", "מכוין", "אנן", "ניקום", "ונקנסיה"]
def paragraph14 : List String := ["תא", "שמע", "המעשר", "בשבת", "בשוגג", "יאכל", "במזיד", "לא", "יאכל", "הכי", "השתא", "התם", "גברא", "לתקוני", "קא", "מיכוין", "אנן", "ליקום", "וליקנסיה"]
def paragraph15 : List String := ["תא", "שמע", "המטביל", "כלים", "בשבת", "בשוגג", "ישתמש", "בהן", "במזיד", "לא", "ישתמש", "בהן", "הכי", "השתא", "התם", "גברא", "לטהורי", "מאני", "קא", "מיכוין", "אנן", "ליקום", "וליקנסיה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev withhold (intentional corrective : Bool) := intentional || !corrective
abbrev outcomes (intentional : Bool) := [true,true,true].map fun c => !withhold intentional c

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 21).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 5 = ["התם", "גברא", "לשלומי", "קא", "מיכוין"] ∧
     (words.drop 11).take 8 = ["דם", "שנטמא", "וזרקו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה"] ∧
     (words.drop 19).take 10 = ["אמר", "לך", "ר\"מ", "הכי", "השתא", "התם", "גברא", "לכפורי", "קא", "מכוין"]) ∧
    (withhold d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 34).take 7 = ["המעשר", "בשבת", "בשוגג", "יאכל", "במזיד", "לא", "יאכל"] ∧
     (words.drop 53).take 10 = ["המטביל", "כלים", "בשבת", "בשוגג", "ישתמש", "בהן", "במזיד", "לא", "ישתמש", "בהן"]) ∧
    (outcomes false = [true,true,true] ∧ outcomes true = [false,false,false]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CorrectiveIntentAndInadvertentActs
