import VerifiedTalmud.Catalog
import VerifiedTalmud.OneMomentOrTwoDays
/-! 70a:1, 70a:2, 70a:3, 70a:4. Compare two possible times of effect on the assumption that today is the available day. A ratification that already binds permanently defeats both proposals. Apply the same two possible readings as in Rabba’s question about a day. Assume that time remains after the hour. The inference is consequential only if ratification is temporary. Supplying the words leaves the independent dispute over whether the first act persists. Compare the two readings with the remaining time held fixed. If joining the nazirite undertaking ratifies it indefinitely, the example excludes later annulment even on a theory allowing annulment after a genuinely limited hour. -/
namespace Talmud.RatificationForAnHour
open Catalog

def paragraph1 : List String := ["את\"ל", "הא", "לא", "אמר", "לה", "אמר", "לה", "מופר", "ליכי", "למחר", "מהו", "מי", "אמרינן", "למחר", "לא", "מצי", "מיפר", "דהא", "קיימיה", "לנדריה", "היום", "או", "דלמא", "כיון", "דלא", "אמר", "לה", "קיים", "ליכי", "היום", "כי", "קאמר", "לה", "מופר", "ליכי", "למחר", "מהיום", "קאמר"]
def paragraph2 : List String := ["ואם", "תמצא", "לומר", "אפילו", "הכי", "כיון", "דקיימו", "היום", "למחר", "כמאן", "דאיתיה", "דמי", "(א\"ל)", "קיים", "ליכי", "שעה", "מהו", "מי", "אמרינן", "כמאן", "דאמר", "לה", "מופר", "ליכי", "לאחר", "שעה", "דמי", "או", "דלמא", "הא", "לא", "אמר", "לה"]
def paragraph3 : List String := ["אם", "תמצא", "לומר", "הא", "לא", "אמר", "לה", "מיהו", "אמר", "לה", "מאי", "מי", "אמרינן", "כיון", "דקיימו", "קיימו", "או", "דלמא", "כיון", "דכוליה", "יומא", "בר", "הקמה", "ובר", "הפרה", "הוא", "כי", "אמר", "מופר", "ליכי", "לאחר", "שעה", "מהני"]
def paragraph4 : List String := ["ת\"ש", "הריני", "נזירה", "ושמע", "בעלה", "ואמר", "ואני", "אין", "יכול", "להפר", "ואמאי", "נימא", "ואני", "דאמר", "הוא", "על", "נפשיה", "דהוי", "נזיר", "אבל", "הריני", "נזירה", "דילה", "דשעה", "אחת", "קיימא", "לאחר", "שעה", "אי", "בעי", "ליפר", "אמאי", "אין", "יכול", "להפר", "לאו", "משום", "דכיון", "דקיימו", "קיימו", "לא", "קסבר", "כל", "ואני", "כמאן", "דאמר", "קיים", "ליכי", "לעולם", "דמי"]
def context69bp4 : List String := ["בעי", "רבה", "קיים", "ליכי", "היום", "מהו", "מי", "אמרינן", "כמאן", "דאמר", "לה", "מופר", "ליכי", "למחר", "או", "דלמא", "הא", "לא", "אמר", "לה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4

open OneMomentOrTwoDays
def operative (inTime permanent spoken : Bool) := inTime && !permanent && spoken

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context69bp4.drop 0).take 5 = ["בעי", "רבה", "קיים", "ליכי", "היום"]) else
  false

theorem deferred (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 4 = ["מופר", "ליכי", "למחר", "מהו"] ∧
     (words.drop 36).take 2 = ["מהיום", "קאמר"]) ∧
    (operative true p true ≠ operative false p true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem unstated (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 51).take 4 = ["קיים", "ליכי", "שעה", "מהו"] ∧
     (words.drop 65).take 6 = ["או", "דלמא", "הא", "לא", "אמר", "לה"]) ∧
    (operative true p (supplied false true) ≠ operative true p (supplied false false) ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem express (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 84).take 3 = ["כיון", "דקיימו", "קיימו"] ∧
     (words.drop 99).take 5 = ["מופר", "ליכי", "לאחר", "שעה", "מהני"]) ∧
    (operative t false true ≠ operative t true true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem also (t : Bool) :
    ((words.drop 110).take 4 = ["ואני", "אין", "יכול", "להפר"] ∧
     (words.drop 146).take 8 = ["כל", "ואני", "כמאן", "דאמר", "קיים", "ליכי", "לעולם", "דמי"]) ∧
    (operative t true true = false ∧ (operative t false true = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RatificationForAnHour
