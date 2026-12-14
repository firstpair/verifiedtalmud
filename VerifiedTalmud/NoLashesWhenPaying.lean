import VerifiedTalmud.Catalog
/-! 16a:16–18. The flags record a violation and a duty to pay. One is not both flogged and made to pay. A pledge taken from a convert who died without heirs leaves no one to pay, so the answer just given would not exempt from lashes. -/
namespace Talmud.NoLashesWhenPaying
open Catalog

def paragraph16 : List String := ["ותו", "ליכא", "והא", "איכא", "(סימן", "גז\"ל", "משכ\"ן", "ופא\"ה)", "גזל", "דרחמנא", "אמר", "(ויקרא", "יט,", "יג)", "לא", "תגזול", "(ויקרא", "ה,", "כג)", "והשיב", "את", "הגזלה", "משכון", "דרחמנא", "אמר", "(דברים", "כד,", "י)", "לא", "תבא", "אל", "ביתו", "לעבוט", "עבוטו", "השב", "תשיב", "לו", "העבוט", "כבא", "השמש"]
def paragraph17 : List String := ["ומשכחת", "לה", "בקיימו", "ולא", "קיימו", "וביטלו", "ולא", "ביטלו", "התם", "כיון", "דחייב", "בתשלומין", "אין", "לוקה", "ומשלם"]
def paragraph18 : List String := ["מתקיף", "לה", "רבי", "זירא", "הא", "איכא", "משכונו", "של", "גר", "ומת", "הגר"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev flogged (violated pays : Bool) := violated && !pays
abbrev owes (ownerConvert leftHeirs : Bool) := !ownerConvert || leftHeirs

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 58).take 1 = ["זירא"]) else
  false

theorem textualCase (v p : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 19).take 3 = ["והשיב", "את", "הגזלה"] ∧
     (words.drop 49).take 6 = ["כיון", "דחייב", "בתשלומין", "אין", "לוקה", "ומשלם"]) ∧
    (flogged v p = true ↔ v = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

theorem consequence (c h : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 59).take 7 = ["הא", "איכא", "משכונו", "של", "גר", "ומת", "הגר"]) ∧
    (flogged true (owes c h) = true ↔ c = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

end Talmud.NoLashesWhenPaying
