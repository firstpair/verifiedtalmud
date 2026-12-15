import VerifiedTalmud.Catalog
/-! 83a:27–28. Assume the proposed exception and distinguish the excluded priest from all others. This is the starting hypothesis of an objection. Grant that the partial divorce suffices for the priestly prohibition. The inference for the earlier lifetime depends on extending that principle by severity. The next question examines its scope. -/
namespace Talmud.ThePriestAndTheResidualBond
open Catalog

def paragraph27 : List String := ["דבר", "אחר", "הרי", "שהיה", "זה", "שנאסרה", "עליו", "כהן", "ומת", "המגרש", "לא", "נמצאת", "אלמנה", "אצלו", "וגרושה", "אצל", "כל", "אדם", "וקל", "וחומר", "ומה", "גרושה", "שהיא", "קלה", "אסורה", "משום", "צד", "גירושין", "שבה", "אשת", "איש", "חמורה", "לא", "כל", "שכן"]
def paragraph28 : List String := ["ובמאי", "אילימא", "בעל", "מנת"]

def words : List String := paragraph27 ++ paragraph28
inductive Standing where | wife | widow | divorced deriving DecidableEq
open Standing
abbrev status (excluded dead : Bool) := if excluded then (if dead then widow else wife) else divorced
abbrev spreads (minor monotone : Bool) := minor && monotone

theorem textualCase  :
    ((words.drop 2).take 8 = ["הרי", "שהיה", "זה", "שנאסרה", "עליו", "כהן", "ומת", "המגרש"] ∧
     (words.drop 12).take 6 = ["אלמנה", "אצלו", "וגרושה", "אצל", "כל", "אדם"]) ∧
    (status true true = widow ∧ status false true = divorced ∧ status true false = wife) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 18).take 2 = ["וקל", "וחומר"] ∧
     (words.drop 24).take 11 = ["אסורה", "משום", "צד", "גירושין", "שבה", "אשת", "איש", "חמורה", "לא", "כל", "שכן"] ∧
     (words.drop 35).take 4 = ["ובמאי", "אילימא", "בעל", "מנת"]) ∧
    (spreads true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ThePriestAndTheResidualBond
