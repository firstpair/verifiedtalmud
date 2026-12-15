import VerifiedTalmud.Catalog
/-! 63a:3–5. One who says “receive this bill for my wife” may retract; if he did not, it is a valid bill. The flags mark retraction and the bill reaching her. There a man knows a husband cannot appoint an agent for receipt, so he meant delivery; here he erred, and a mistaken appointment is not taken as delivery whatever he knew. -/
namespace Talmud.ReceiveThisForMyWife
open Catalog

def paragraph3 : List String := ["א\"ר", "הונא", "בר", "חייא", "תא", "שמע", "האומר", "התקבל", "גט", "זה", "לאשתי", "או", "הולך", "גט", "זה", "לאשתי", "רצה", "לחזור", "יחזור", "טעמא", "דרצה", "הא", "לא", "רצה", "הוי", "גט"]
def paragraph4 : List String := ["ואמאי", "הא", "בעל", "לאו", "בר", "שויא", "שליח", "לקבלה", "הוא", "אלא", "אמרינן", "כיון", "שנתן", "עיניו", "לגרשה", "מימר", "אמר", "תיגרש", "כל", "היכי", "דמגרשה", "הכא", "נמי", "כיון", "שנתן", "עיניו", "לגרשה", "מימר", "אמר", "תיגרש", "כל", "היכי", "דמגרשה"]
def paragraph5 : List String := ["הכי", "השתא", "התם", "אדם", "יודע", "שאין", "שליחות", "לקבלה", "וגמר", "ונתן", "לשם", "הולכה", "הכא", "טעי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev valid (retracted reachedHer : Bool) : Bool := !retracted && reachedHer
abbrev meantDelivery (knowsRule mistaken : Bool) : Bool := knowsRule && !mistaken

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chiya» then decide ((words.drop 0).take 4 = ["א\"ר", "הונא", "בר", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-chiya» = true ∧
     (words.drop 19).take 7 = ["טעמא", "דרצה", "הא", "לא", "רצה", "הוי", "גט"]) ∧
    (valid false true = true ∧ valid true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rav-huna-b-chiya» = true ∧
     (words.drop 62).take 5 = ["אדם", "יודע", "שאין", "שליחות", "לקבלה"]) ∧
    (meantDelivery k true = false ∧ meantDelivery true false = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ReceiveThisForMyWife
