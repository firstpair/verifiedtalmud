import VerifiedTalmud.Catalog
/-! 63a:28–29. Track only whether absence of an act is itself a barrier. The cited prohibition concerns leaving a remainder. A distinct positive command is considered separately. Test the effect of a separate impediment conditionally. If it blocks liability, passing the act criterion alone cannot restore it. -/
namespace Talmud.TheCommandFollowingTheProhibition
open Catalog

def paragraph28 : List String := ["ההוא", "כר'", "יהודה", "דאמר", "לאו", "שאין", "בו", "מעשה", "לוקין", "עליו"]
def paragraph29 : List String := ["דתניא", "(שמות", "יב,", "י)", "לא", "תותירו", "ממנו", "עד", "בקר", "בא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה"]

def words : List String := paragraph28 ++ paragraph29
abbrev actionable108 (act allowsOmission : Bool) := act || allowsOmission

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 9 = ["כר'", "יהודה", "דאמר", "לאו", "שאין", "בו", "מעשה", "לוקין", "עליו"] ∧
     (words.drop 14).take 5 = ["לא", "תותירו", "ממנו", "עד", "בקר"]) ∧
    (actionable108 false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (blocked : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 5 = ["לא", "תותירו", "ממנו", "עד", "בקר"] ∧
     (words.drop 19).take 7 = ["בא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה"]) ∧
    ((actionable108 false true && !blocked) = true ↔ blocked = false) := by
  refine ⟨by decide, ?_⟩
  cases blocked <;> decide

end Talmud.TheCommandFollowingTheProhibition
