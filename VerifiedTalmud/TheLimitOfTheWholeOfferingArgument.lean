import VerifiedTalmud.Catalog
/-! 11a:1–2. Take the stated validity of the burnt offering as given. In the absence of another relevant distinction the argument needs the wholly consumed case to be at least as strict. Model the success of this particular comparison. A relevant difference blocks it while leaving the underlying ruling open. -/
namespace Talmud.TheLimitOfTheWholeOfferingArgument
open Catalog

def paragraph1 : List String := ["עולה", "שהיא", "כליל", "נכנס", "דמה", "לפנים", "כשרה", "אשם", "שאינו", "כליל", "לא", "כ\"ש"]
def paragraph2 : List String := ["מה", "לעולה", "שכן", "אינה", "מכפרת"]

def words : List String := paragraph1 ++ paragraph2
abbrev transfer110 (wholeControls relevantDifference : Bool) := wholeControls && !relevantDifference

theorem textualCase (w : Bool) :
    ((words.drop 0).take 7 = ["עולה", "שהיא", "כליל", "נכנס", "דמה", "לפנים", "כשרה"] ∧
     (words.drop 7).take 5 = ["אשם", "שאינו", "כליל", "לא", "כ\"ש"]) ∧
    (transfer110 w false = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 7).take 3 = ["אשם", "שאינו", "כליל"] ∧
     (words.drop 12).take 5 = ["מה", "לעולה", "שכן", "אינה", "מכפרת"]) ∧
    (transfer110 w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheLimitOfTheWholeOfferingArgument
