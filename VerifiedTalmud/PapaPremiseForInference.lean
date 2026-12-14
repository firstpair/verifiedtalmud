import VerifiedTalmud.Catalog
/-! 50b:2–3. The first flag records acceptance of Rav Pappa’s teaching, the second any other source for the same step. The question in the second paragraph asks for another source. The model leaves open whether one exists. -/
namespace Talmud.PapaPremiseForInference
open Catalog

def paragraph2 : List String := ["דבר", "הלמד", "בגזירה", "שוה", "מהו", "שילמד", "בק\"ו", "ק\"ו", "ומה", "היקש", "שאינו", "מלמד", "בהיקש", "אי", "מדרבא", "אי", "מדרבינא", "מלמד", "בקל", "וחומר", "מדתנא", "דבי", "רבי", "ישמעאל", "גז\"ש", "המלמדת", "בהיקש", "מדרב", "פפא", "אינו", "דין", "שתלמד", "בק\"ו"]
def paragraph3 : List String := ["הניחא", "למאן", "דאית", "ליה", "דרב", "פפא", "אלא", "למאן", "דלית", "ליה", "דרב", "פפא", "מאי", "איכא", "למימר"]

def words : List String := paragraph2 ++ paragraph3
abbrev derives (papa other : Bool) := papa || other

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 37).take 2 = ["דרב", "פפא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 23).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 25).take 7 = ["המלמדת", "בהיקש", "מדרב", "פפא", "אינו", "דין", "שתלמד"]) ∧
    (derives true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 39).take 9 = ["אלא", "למאן", "דלית", "ליה", "דרב", "פפא", "מאי", "איכא", "למימר"]) ∧
    (derives false o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.PapaPremiseForInference
