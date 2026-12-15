import VerifiedTalmud.Catalog
/-! 15b:5–6. Means 0 is a written document, means 1 is money. The Rabbis derive from “and he shall write her” that a woman is divorced by writing and not by money, although betrothal, which the verse links to divorce, can be by money. Rabbi Yosei HaGelili derives it from “a scroll of severance”: a document severs her and nothing else does. -/
namespace Talmud.ScrollOfSeveranceNotMoney
open Catalog

def paragraph5 : List String := ["ורבנן", "האי", "וכתב", "לה", "מאי", "דרשי", "ביה", "ההוא", "מבעי", "ליה", "בכתיבה", "מתגרשת", "ואינה", "מתגרשת", "בכסף", "סלקא", "דעתך", "אמינא", "הואיל", "ואיתקש", "יציאה", "להויה", "מה", "הויה", "בכסף", "אף", "יציאה", "בכסף", "קמ\"ל"]
def paragraph6 : List String := ["ור'", "יוסי", "הגלילי", "האי", "סברא", "מנא", "ליה", "נפקא", "ליה", "מספר", "כריתות", "ספר", "כורתה", "ואין", "דבר", "אחר", "כורתה"]

def words : List String := paragraph5 ++ paragraph6
abbrev divorces (means : Nat) : Bool := means == 0
abbrev betroths (means : Nat) : Bool := means ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 31).take 1 = ["הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 10).take 5 = ["בכתיבה", "מתגרשת", "ואינה", "מתגרשת", "בכסף"]) ∧
    (divorces 0 = true ∧ divorces 1 = false ∧ betroths 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 40).take 6 = ["ספר", "כורתה", "ואין", "דבר", "אחר", "כורתה"]) ∧
    (divorces 1 = false ∧ divorces 2 = false ∧ divorces 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScrollOfSeveranceNotMoney
