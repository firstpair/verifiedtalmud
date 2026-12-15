import VerifiedTalmud.Catalog
/-! 60a:21–22. Encode only the exclusions proposed in the argument about frequent tearing of garments. Track the obligation established by this inference alone. Other combinations fall outside the argument. -/
namespace Talmud.AppellationsAndTheEarlierObligation
open Catalog

def paragraph21 : List String := ["ממאן", "אילימא", "מישראל", "מי", "פקירי", "כולי", "האי", "אלא", "פשיטא", "מעובד", "כוכבים", "ואי", "שם", "המיוחד", "מי", "גמירי", "אלא", "לאו", "בכינוי"]
def paragraph22 : List String := ["ושמע", "מינה", "בזמן", "הזה", "הוא", "דלא", "הא", "מעיקרא", "חייב", "שמע", "מינה:"]

def words : List String := paragraph21 ++ paragraph22
abbrev survives (isIsraelite ineffable : Bool) := !isIsraelite && !ineffable
abbrev recoveredDuty (earlier i n : Bool) := earlier && survives i n

theorem textualCase (i n : Bool) :
    ((words.drop 1).take 6 = ["אילימא", "מישראל", "מי", "פקירי", "כולי", "האי"] ∧
     (words.drop 11).take 8 = ["ואי", "שם", "המיוחד", "מי", "גמירי", "אלא", "לאו", "בכינוי"]) ∧
    (survives i n = true ↔ i = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

theorem consequence (i n : Bool) :
    ((words.drop 21).take 7 = ["בזמן", "הזה", "הוא", "דלא", "הא", "מעיקרא", "חייב"]) ∧
    (recoveredDuty true i n ≠ recoveredDuty false i n ↔ i = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

end Talmud.AppellationsAndTheEarlierObligation
