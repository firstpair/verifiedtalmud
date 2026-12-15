import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 48b:4–5. Rav Eina cites “With joy you shall draw water out of the wells of salvation.” The flags mark the word “joy” in the verse and the drawing of water. Sason cited “They shall obtain joy (sason) and gladness”, where his name comes first; Simḥa answered with “The Jews had gladness (simḥa) and joy”, where his comes first. The list is the order of the two words in the verse. -/
namespace Talmud.SasonAndSimhaTheHeretics
open Catalog

def paragraph4 : List String := ["גמ׳", "מנא", "הנ\"מ", "אמר", "רב", "עינא", "דאמר", "קרא", "(ישעיהו", "יב,", "ג)", "ושאבתם", "מים", "בששון", "וגו'"]
def paragraph5 : List String := ["הנהו", "תרי", "מיני", "חד", "שמיה", "ששון", "וחד", "שמיה", "שמחה", "א\"ל", "ששון", "לשמחה", "אנא", "עדיפנא", "מינך", "דכתיב", "(ישעיהו", "לה,", "י)", "ששון", "ושמחה", "ישיגו", "וגו'", "א\"ל", "שמחה", "לששון", "אנא", "עדיפנא", "מינך", "דכתיב", "(אסתר", "ח,", "יז)", "שמחה", "וששון", "ליהודים", "א\"ל", "ששון", "לשמחה", "חד", "יומא", "שבקוך", "ושויוך", "פרוונקא", "דכתיב", "(ישעיהו", "נה,", "יב)", "כי", "בשמחה", "תצאו", "א\"ל", "שמחה", "לששון", "חד", "יומא", "שבקוך", "ומלו", "בך", "מיא", "דכתיב", "ושאבתם", "מים", "בששון"]

def words : List String := paragraph4 ++ paragraph5
abbrev drawingWithJoy (sasonWord waterDrawn : Bool) : Bool := sasonWord && waterDrawn
abbrev boast (verse : List String) : String := verse.headD ""

def inPassage (p : Person) : Bool :=
  if p = «rav-eina» then decide ((words.drop 4).take 2 = ["רב", "עינא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-eina» = true ∧
     (words.drop 11).take 3 = ["ושאבתם", "מים", "בששון"]) ∧
    (drawingWithJoy true true = true ∧ drawingWithJoy false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-eina» = true ∧
     (words.drop 48).take 3 = ["שמחה", "וששון", "ליהודים"]) ∧
    (boast ["simcha", "sason"] = "simcha" ∧ boast ["sason", "simcha"] = "sason") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SasonAndSimhaTheHeretics
