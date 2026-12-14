import VerifiedTalmud.Catalog
/-! 87a:7–10. The first flag marks Rabba’s view, the second that the limbs came down after dawn. Rabba: there is no disqualification of remaining overnight at the top of the altar. Rabba is Rabbah bar Naḥmani, Rava’s teacher. If they came down, Rabba says they go back up and Rava says they do not: so Rava did not accept it. -/
namespace Talmud.LimbsLeftAtopTheAltar
open Catalog

def paragraph7 : List String := ["בעא", "מיניה", "רבא", "מרבה", "לינה", "מועלת", "בראשו", "של", "מזבח", "או", "אינה", "מועלת", "בראשו", "של", "מזבח", "היכי", "דמי", "אילימא", "דלא", "ירדו", "השתא", "לנו", "בעזרה", "אמרת", "דלא", "ירדו", "בראשו", "של", "מזבח", "מיבעיא"]
def paragraph8 : List String := ["ואלא", "דירדו", "לשלחן", "מדמינן", "לה", "דתנן", "אפילו", "הן", "על", "השלחן", "ימים", "רבים", "אין", "בכך", "כלום", "או", "דילמא", "לקרקע", "מדמינן"]
def paragraph9 : List String := ["א\"ל", "אין", "לינה", "בראשו", "של", "מזבח", "קיבלה", "מיניה", "או", "לא", "ת\"ש", "דאיתמר", "איברים", "שלנו", "בעזרה", "מקטר", "והולך", "כל", "הלילה", "לן", "בראשו", "של", "מזבח", "מקטר", "והולך", "לעולם"]
def paragraph10 : List String := ["ירדו", "רבה", "אמר", "יעלו", "רבא", "אמר", "לא", "יעלו", "ש\"מ", "לא", "קיבלה", "מיניה", "ש\"מ:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev ascends (byRabba descended : Bool) := !descended || byRabba

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["בעא", "מיניה", "רבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["מרבה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 50).take 5 = ["אין", "לינה", "בראשו", "של", "מזבח"]) ∧
    (ascends true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 75).take 8 = ["ירדו", "רבה", "אמר", "יעלו", "רבא", "אמר", "לא", "יעלו"]) ∧
    (ascends false true = false ∧ ascends r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LimbsLeftAtopTheAltar
