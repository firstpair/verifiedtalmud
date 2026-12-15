import VerifiedTalmud.Catalog
/-! 14b:7–8. First flag: the hair was consecrated by the sprinkling of the blood; second: the nazirite then became impure. Then he has no remedy. First flag: shaving is indispensable (Rabbi Eliezer, taken as rabbi-eliezer-b-hyrcanus); second: he has already shaved. For Rabbi Eliezer impurity before shaving falls within the term, so it negates his days rather than leaving him without remedy. -/
namespace Talmud.HairConsecratedInTheBlood
open Catalog

def paragraph7 : List String := ["אמר", "רב", "חסדא", "הכל", "מודים", "שאם", "קדש", "שער", "בדם", "אין", "לו", "תקנה"]
def paragraph8 : List String := ["אליבא", "דמאן", "אי", "אליבא", "דרבי", "אליעזר", "כיון", "דאמר", "תגלחת", "מעכבת", "תוך", "מלאת", "היא", "ולסתור", "אלא", "אליבא", "דרבנן", "האמרי", "תגלחת", "לא", "מעכבת", "לעולם", "אליבא", "דרבנן", "ומאי", "אין", "לו", "תקנה", "אין", "לו", "תקנה", "למצות", "גילוח"]

def words : List String := paragraph7 ++ paragraph8
abbrev remedy (hairConsecrated impure : Bool) : Bool := !(hairConsecrated && impure)
abbrev withinTerm (shavingIndispensable shaved : Bool) : Bool := shavingIndispensable && !shaved

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase (h i : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 9 = ["הכל", "מודים", "שאם", "קדש", "שער", "בדם", "אין", "לו", "תקנה"]) ∧
    (remedy true true = false ∧ remedy false i = true ∧ remedy h false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

theorem consequence (s i : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 18).take 4 = ["כיון", "דאמר", "תגלחת", "מעכבת"]) ∧
    (withinTerm true false = true ∧ withinTerm false s = false ∧ withinTerm i true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.HairConsecratedInTheBlood
