import VerifiedTalmud.Catalog
/-! 20a:8–10. In the two specified sin offerings the ruler requires a male goat and the ordinary individual a female. Compare opposite designations. Use status at the offense for the existing obligation. Compare the counterfactual offense after appointment. -/
namespace Talmud.StatusAtTheTimeOfTheOffense
open Catalog

def paragraph8 : List String := ["יחיד", "שהפריש", "שעיר", "לשעירתו", "תיקדוש", "דהאיכא", "שעיר", "נשיא", "אי", "נמי", "נשיא", "שהפריש", "שעירה", "לשעירו", "תיקדוש", "דהא", "יחיד", "מפריש", "שעירה"]
def paragraph9 : List String := ["הני", "תרי", "גופי", "נינהו"]
def paragraph10 : List String := ["חטאו", "עד", "שלא", "נתמנו", "כי", "מפריש", "שעיר", "לשעירתו", "תיקדוש", "דהא", "אילו", "חטא", "השתא", "בר", "איתויי", "שעיר", "הוא", "הא", "לא", "חטא", "לא", "איחייב", "בשעיר"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev suitable (ruler male : Bool) := ruler == male

theorem textualCase (s : Bool) :
    ((words.drop 0).take 4 = ["יחיד", "שהפריש", "שעיר", "לשעירתו"] ∧
     (words.drop 10).take 4 = ["נשיא", "שהפריש", "שעירה", "לשעירו"] ∧
     (words.drop 19).take 4 = ["הני", "תרי", "גופי", "נינהו"]) ∧
    (suitable s (!s) = false ∧ suitable (!s) (!s) = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 23).take 4 = ["חטאו", "עד", "שלא", "נתמנו"] ∧
     (words.drop 40).take 6 = ["הא", "לא", "חטא", "לא", "איחייב", "בשעיר"]) ∧
    (suitable false true = false ∧ suitable false false = true ∧ suitable true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StatusAtTheTimeOfTheOffense
