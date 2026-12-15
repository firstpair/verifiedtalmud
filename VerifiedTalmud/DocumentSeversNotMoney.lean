import VerifiedTalmud.Catalog
/-! 24b:5–6. A woman is divorced by a document and not by money, though betrothal can be by money; the flags mark a document and money. From “a scroll of severance”: a scroll severs and nothing else does; the flags mark a document and some other means. -/
namespace Talmud.DocumentSeversNotMoney
open Catalog

def paragraph5 : List String := ["ורבנן", "האי", "וכתב", "מאי", "דרשי", "ביה", "ההוא", "מיבעי", "להו", "בכתיבה", "מתגרשת", "ואינה", "מתגרשת", "בכסף", "ס\"ד", "אמינא", "הואיל", "ואיתקש", "יציאה", "להויה", "מה", "הויה", "בכסף", "אף", "יציאה", "בכסף", "קמ\"ל"]
def paragraph6 : List String := ["ורבי", "יוסי", "הגלילי", "האי", "סברא", "מנא", "ליה", "מספר", "כריתות", "נפקא", "ליה", "ספר", "כורתה", "ואין", "דבר", "אחר", "כורתה"]

def words : List String := paragraph5 ++ paragraph6
abbrev divorces (byDocument moneyGiven : Bool) : Bool := byDocument || (byDocument && moneyGiven)
abbrev severs (document otherThing : Bool) : Bool := document && !otherThing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 27).take 3 = ["ורבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 9).take 5 = ["בכתיבה", "מתגרשת", "ואינה", "מתגרשת", "בכסף"]) ∧
    (divorces false m = false ∧ divorces true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 38).take 6 = ["ספר", "כורתה", "ואין", "דבר", "אחר", "כורתה"]) ∧
    (severs true false = true ∧ severs d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DocumentSeversNotMoney
