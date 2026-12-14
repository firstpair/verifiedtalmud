import VerifiedTalmud.Catalog
/-! 33b:15. The flags record a known turn to the ways of Israel and a known turn to the ways of their fathers. They differ when neither turn is known. The case with both flags true does not arise in practice. -/
namespace Talmud.SadduceeDaughtersDefault
open Catalog

def words : List String := ["מתני׳", "בנות", "צדוקין", "בזמן", "שנהגו", "ללכת", "בדרכי", "אבותיהן", "הרי", "הן", "ככותיות", "פרשו", "ללכת", "בדרכי", "ישראל", "הרי", "הן", "כישראלית", "רבי", "יוסי", "אומר", "לעולם", "הן", "כישראלית", "עד", "שיפרשו", "ללכת", "בדרכי", "אבותיהן"]

abbrev firstView (toIsrael _toFathers : Bool) := toIsrael
abbrev yoseView (_toIsrael toFathers : Bool) := !toFathers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 1 = ["יוסי"]) else
  false

theorem textualCase (i f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 7 = ["פרשו", "ללכת", "בדרכי", "ישראל", "הרי", "הן", "כישראלית"]) ∧
    (firstView i f = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

theorem consequence (i f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 8 = ["לעולם", "הן", "כישראלית", "עד", "שיפרשו", "ללכת", "בדרכי", "אבותיהן"]) ∧
    (firstView i f ≠ yoseView i f ↔ i = f) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

end Talmud.SadduceeDaughtersDefault
