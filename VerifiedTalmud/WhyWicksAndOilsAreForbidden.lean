import VerifiedTalmud.Catalog
/-! 21a:4–5. First flag: the fire flickers on the wick; second: the oil is drawn by the wick. The wicks flicker; the oils are not drawn. First flag: Rabba’s answer; second: permitted oil was added. Abaye asked about adding a little permitted oil; Rabba said one may not light, since they are not lit. -/
namespace Talmud.WhyWicksAndOilsAreForbidden
open Catalog

def paragraph4 : List String := ["אמר", "רבה", "פתילות", "שאמרו", "חכמים", "אין", "מדליקין", "בהן", "בשבת", "מפני", "שהאור", "מסכסכת", "בהן", "שמנים", "שאמרו", "חכמים", "אין", "מדליקין", "בהן", "מפני", "שאין", "נמשכין", "אחר", "הפתילה"]
def paragraph5 : List String := ["בעא", "מיניה", "אביי", "מרבה", "שמנים", "שאמרו", "חכמים", "אין", "מדליקין", "בהן", "בשבת", "מהו", "שיתן", "לתוכן", "שמן", "כל", "שהוא", "וידליק", "מי", "גזרינן", "דילמא", "אתי", "לאדלוקי", "בעינייהו", "או", "לא", "א\"ל", "אין", "מדליקין", "מאי", "טעמא", "לפי", "שאין", "מדליקין"]

def words : List String := paragraph4 ++ paragraph5
abbrev wickForbidden (flickers : Bool) (drawn : Bool) : Bool := flickers || !drawn
abbrev mixAllowed (rabbaView : Bool) (addedOil : Bool) : Bool := !rabbaView && addedOil

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 26).take 1 = ["אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 4 = ["מפני", "שהאור", "מסכסכת", "בהן"]) ∧
    (wickForbidden true d = true ∧ wickForbidden false false = true ∧ wickForbidden false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 4 = ["בעא", "מיניה", "אביי", "מרבה"]) ∧
    (mixAllowed true a = false ∧ mixAllowed false true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WhyWicksAndOilsAreForbidden
