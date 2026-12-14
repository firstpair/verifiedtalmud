import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 68b:15–16. The first flag marks seed fit to fertilize, the second that it has dried. Dried seed is no longer fit. The first flag marks a mouse of the field rather than of the town. Only the field mouse is a delicacy; the town mouse is repulsive. -/
namespace Talmud.FieldMouseAndTownMouse
open Catalog

def paragraph15 : List String := ["אלא", "מאי", "אית", "לך", "למימר", "שכבת", "זרע", "אמר", "רחמנא", "בראויה", "להזריע", "ה\"נ", "במותם", "אמר", "רחמנא", "כעין", "מותם"]
def paragraph16 : List String := ["מתקיף", "לה", "רב", "שימי", "מנהרדעא", "ומי", "מאיס", "והלא", "עולה", "על", "שלחן", "של", "מלכים", "אמר", "רב", "שימי", "מנהרדעא", "לא", "קשיא", "הא", "בדדברא", "הא", "בדמתא"]

def words : List String := paragraph15 ++ paragraph16
abbrev seedImpure (fit dry : Bool) := fit && !dry
abbrev servedToKings (field mouse : Bool) := field && mouse

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-of-nehardea» then decide ((words.drop 19).take 4 = ["רב", "שימי", "מנהרדעא", "ומי"]) else
  false

theorem textualCase (f d : Bool) :
    (inPassage «rav-shimi-of-nehardea» = true ∧
     (words.drop 5).take 6 = ["שכבת", "זרע", "אמר", "רחמנא", "בראויה", "להזריע"]) ∧
    (seedImpure f d = true ↔ (f = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-shimi-of-nehardea» = true ∧
     (words.drop 36).take 4 = ["הא", "בדדברא", "הא", "בדמתא"]) ∧
    (servedToKings true true = true ∧ servedToKings false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FieldMouseAndTownMouse
