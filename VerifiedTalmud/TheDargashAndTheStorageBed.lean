import VerifiedTalmud.Catalog
/-! 27a:10–11. Reading every household bed as a sleeping bed would include the dargash, although it need only be stood upright. On the proposed analogy, designation for a use other than sleeping removes the overturning duty even inside the household. -/
namespace Talmud.TheDargashAndTheStorageBed
open Catalog

def paragraph10 : List String := ["אלא", "אי", "קשיא", "הא", "קשיא", "(דתנן)", "דרגש", "אינו", "צריך", "לכפותו", "אלא", "זוקפו", "ואי", "ערסא", "דגדא", "אמאי", "אינו", "צריך", "לכפותו", "הא", "(תנן)", "הכופה", "מטתו", "לא", "מטתו", "בלבד", "הוא", "כופה", "אלא", "כל", "מטות", "שיש", "לו", "בתוך", "ביתו", "כופה"]
def paragraph11 : List String := ["ומאי", "קשיא", "מידי", "דהוה", "אמטה", "המיוחדת", "לכלים", "דתניא", "אם", "היתה", "מטה", "המיוחדת", "לכלים", "אינו", "צריך", "לכפותה"]

def words : List String := paragraph10 ++ paragraph11
abbrev turn136 (household sleeping : Bool) := household && sleeping

theorem textualCase  :
    ((words.drop 6).take 6 = ["דרגש", "אינו", "צריך", "לכפותו", "אלא", "זוקפו"] ∧
     (words.drop 29).take 7 = ["כל", "מטות", "שיש", "לו", "בתוך", "ביתו", "כופה"]) ∧
    (turn136 true true = true ∧ turn136 true true ≠ turn136 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 40).take 3 = ["אמטה", "המיוחדת", "לכלים"] ∧
     (words.drop 49).take 3 = ["אינו", "צריך", "לכפותה"]) ∧
    (turn136 h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheDargashAndTheStorageBed
