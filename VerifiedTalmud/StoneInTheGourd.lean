import VerifiedTalmud.Catalog
/-! 125b:4–6. A true flag means the stone does not fall out when the gourd is filled. The first flag selects the view that requires an act and the second records an act. The paragraph does not say which sage holds which view. -/
namespace Talmud.StoneInTheGourd
open Catalog

def paragraph4 : List String := ["אמר", "רבה", "מותבינן", "אשמעתין", "האבן", "שבקירויה", "אם", "ממלאין", "בה", "ואינה", "נופלת", "ממלאין", "בה", "ולא", "היא", "התם", "כיון", "דהדקה", "שויא", "דופן"]
def paragraph5 : List String := ["אמר", "רב", "יוסף", "ומותבינן", "אשמעתין", "אם", "לאו", "אין", "ממלאין", "בה", "ולא", "היא", "התם", "כיון", "דלא", "הדקה", "בטולי", "בטלה"]
def paragraph6 : List String := ["במאי", "קמיפלגי", "מר", "סבר", "בעינן", "מעשה", "ומר", "סבר", "לא", "בעינן", "מעשה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayDraw (staysIn : Bool) := staysIn
abbrev valid (needAct act : Bool) := !needAct || act

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 1 = ["יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 7 = ["אם", "ממלאין", "בה", "ואינה", "נופלת", "ממלאין", "בה"]) ∧
    (mayDraw s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 40).take 9 = ["מר", "סבר", "בעינן", "מעשה", "ומר", "סבר", "לא", "בעינן", "מעשה"]) ∧
    (valid n false = false ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.StoneInTheGourd
