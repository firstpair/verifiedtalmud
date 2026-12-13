import VerifiedTalmud.Catalog
/-! 67b:2–3. Separate coverage of the majority from personal objection. Moving from both conditions to either adds precisely the cases with one condition and preserves the original case. The sole uncovered case lies one change from each added case, yet neither single change gets back to the original rule. Reaching it requires changing both facts. -/
namespace Talmud.YitzhakAndTheLimitOnDecrees
open Catalog

def paragraph2 : List String := ["אמר", "ר'", "יצחק", "דבר", "תורה", "רובו", "המקפיד", "עליו", "חוצץ", "רובו", "ואינו", "מקפיד", "עליו", "אינו", "חוצץ", "וגזרו", "על", "רובו", "שאינו", "מקפיד", "משום", "רובו", "המקפיד", "וגזרו", "על", "מיעוטו", "המקפיד", "משום", "רובו", "המקפיד"]
def paragraph3 : List String := ["ולגזור", "נמי", "על", "מיעוטו", "שאינו", "מקפיד", "משום", "מיעוטו", "המקפיד", "היא", "גופה", "גזרה", "ואנן", "ניקום", "ונגזור", "גזרה", "לגזרה"]

def words : List String := paragraph2 ++ paragraph3
def original (most cares : Bool) := most && cares
def extended (most cares : Bool) := most || cares

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 2).take 1 = ["יצחק"]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 3).take 6 = ["דבר", "תורה", "רובו", "המקפיד", "עליו", "חוצץ"] ∧
     (words.drop 15).take 5 = ["וגזרו", "על", "רובו", "שאינו", "מקפיד"] ∧
     (words.drop 23).take 4 = ["וגזרו", "על", "מיעוטו", "המקפיד"]) ∧
    (extended m c ≠ original m c ↔ m ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (m c : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 33).take 3 = ["מיעוטו", "שאינו", "מקפיד"] ∧
     (words.drop 39).take 3 = ["היא", "גופה", "גזרה"] ∧
     (words.drop 45).take 2 = ["גזרה", "לגזרה"]) ∧
    (extended m c = false ↔ (extended (!m) c = true ∧ extended m (!c) = true ∧ original (!m) c = false ∧ original m (!c) = false ∧ original (!m) (!c) = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.YitzhakAndTheLimitOnDecrees
