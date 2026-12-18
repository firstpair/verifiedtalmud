import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 17b:8–9. It tears up a person’s sentence; the second flag marks whether it came before the sentence, which Abaye then shows makes no difference. The verse says “and be healed”; what needs healing is a sentence already passed. -/
namespace Talmud.RepentanceTearsTheDecree
open Catalog

def paragraph8 : List String := ["אמר", "ר'", "יוחנן", "גדולה", "תשובה", "שמקרעת", "גזר", "דינו", "של", "אדם", "שנא'", "(ישעיהו", "ו,", "י)", "השמן", "לב", "העם", "הזה", "ואזניו", "הכבד", "ועיניו", "השע", "פן", "יראה", "בעיניו", "ובאזניו", "ישמע", "ולבבו", "יבין", "ושב", "ורפא", "לו"]
def paragraph9 : List String := ["א\"ל", "רב", "פפא", "לאביי", "ודלמא", "לפני", "גזר", "דין", "א\"ל", "ורפא", "לו", "כתיב", "איזהו", "דבר", "שצריך", "רפואה", "הוי", "אומר", "זה", "גזר", "דין"]

def words : List String := paragraph8 ++ paragraph9
abbrev decreeTorn (repented _beforeDecree : Bool) := repented
abbrev healingMeansDecree (needsHealing isDecree : Bool) := needsHealing && isDecree

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rav-pappa» then decide ((words.drop 33).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 35).take 1 = ["לאביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph8.drop 11).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (b : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 7 = ["גדולה", "תשובה", "שמקרעת", "גזר", "דינו", "של", "אדם"]) ∧
    (decreeTorn true b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (d : Bool) :
    (participant «isaiah» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 44).take 9 = ["איזהו", "דבר", "שצריך", "רפואה", "הוי", "אומר", "זה", "גזר", "דין"]) ∧
    (healingMeansDecree true d = d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RepentanceTearsTheDecree
