import VerifiedTalmud.Catalog
/-! 15b:3–5. First flag: the item is the bread; second: the intent to eat an olive-bulk spans the lambs and their bread. He asks only whether the lambs join to render the bread piggul. The bread is piggul and the lambs are not. -/
namespace Talmud.LoavesPiggulLambsNot
open Catalog

def paragraph3 : List String := ["ואיכא", "דמתני", "לה", "אכבשים", "בעא", "מיניה", "רבי", "אלעזר", "מרב", "השוחט", "את", "הכבשים", "לאכול", "כזית", "מהן", "ומלחמן", "מהו"]
def paragraph4 : List String := ["לאיפגולי", "כבשים", "לא", "קא", "מיבעיא", "לי", "השתא", "כולו", "מלחם", "לא", "מפגלי", "מהן", "ומלחמן", "מיבעיא", "כי", "קא", "מיבעיא", "לי", "לאיפגולי", "לחם", "מי", "מצטרפי", "כבשים", "לאיפגולי", "ללחם", "או", "לא"]
def paragraph5 : List String := ["א\"ל", "אף", "בזו", "הלחם", "מפוגל", "והכבשים", "אינן", "מפוגלין", "ואמאי", "לימא", "ק\"ו", "ומה", "המפגל", "אינו", "מתפגל", "הבא", "לפגל", "ולא", "פיגל", "אינו", "דין", "שלא", "יתפגל"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev piggul (isBread intentCovers : Bool) : Bool := isBread && intentCovers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["רבי", "אלעזר"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["מרב"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 31).take 9 = ["כי", "קא", "מיבעיא", "לי", "לאיפגולי", "לחם", "מי", "מצטרפי", "כבשים"]) ∧
    (piggul false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 45).take 7 = ["אף", "בזו", "הלחם", "מפוגל", "והכבשים", "אינן", "מפוגלין"]) ∧
    (piggul true true = true ∧ piggul true false = false ∧ piggul false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.LoavesPiggulLambsNot
