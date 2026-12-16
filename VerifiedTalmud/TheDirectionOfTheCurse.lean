import VerifiedTalmud.Catalog
/-! 49a:1. Compare the two roles in the forced choice of the maxim. The recipient is preferred to the speaker. The explanation assumes a curse returns to its speaker. With that premise the speaker bears one even if no other person curses him. -/
namespace Talmud.TheDirectionOfTheCurse
open Catalog

def words : List String := ["תהא", "לוטא", "ולא", "תהא", "לאטה"]

abbrev counsel226 (receives utters : Bool) := receives && !utters
abbrev bears226 (receives utters : Bool) := receives || utters

theorem textualCase  :
    ((words.drop 0).take 5 = ["תהא", "לוטא", "ולא", "תהא", "לאטה"]) ∧
    (counsel226 true false = true ∧ counsel226 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 2).take 3 = ["ולא", "תהא", "לאטה"]) ∧
    (bears226 r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheDirectionOfTheCurse
