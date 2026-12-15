import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92b:5. If your fellow calls you a donkey, put a saddle on your back. The first flag is being called by the title; the second accepting it. The angel called Hagar “maid of Sarai” and she answered “from Sarai my mistress I flee”, accepting the title. -/
namespace Talmud.HagarAcceptsTheTitle
open Catalog

def words : List String := ["א\"ל", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמור", "רבנן", "חברך", "קרייך", "חמרא", "אוכפא", "לגביך", "מוש", "א\"ל", "דכתיב", "(בראשית", "טז,", "ח)", "ויאמר", "הגר", "שפחת", "שרי", "אי", "מזה", "באת", "ואנה", "תלכי", "ותאמר", "מפני", "שרי", "גברתי", "אנכי", "בורחת"]

abbrev acknowledges (calledSo acceptsIt : Bool) := calledSo && acceptsIt

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 2).take 3 = ["לרבה", "בר", "מרי"]) else
  if p = «hagar» then decide ((words.drop 22).take 1 = ["הגר"]) else
  if p = «sarah» then decide ((words.drop 24).take 1 = ["שרי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     inPassage «hagar» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 10).take 6 = ["חברך", "קרייך", "חמרא", "אוכפא", "לגביך", "מוש"]) ∧
    (acknowledges c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     inPassage «hagar» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 31).take 5 = ["מפני", "שרי", "גברתי", "אנכי", "בורחת"]) ∧
    (acknowledges true true = true ∧ acknowledges false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HagarAcceptsTheTitle
