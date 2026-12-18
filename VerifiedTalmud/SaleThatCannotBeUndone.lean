import VerifiedTalmud.Catalog
/-! 68a:3. The flag says whether the act is irreversible. One that cannot be undone, like slaughter. -/
namespace Talmud.SaleThatCannotBeUndone
open Catalog

def words : List String := ["ת\"ש", "(שמות", "כא,", "לז)", "וטבחו", "או", "מכרו", "מה", "טביחה", "שאינה", "חוזרת", "אף", "מכירה", "שאינה", "חוזרת"]

abbrev fourOrFive2945 (irreversible : Bool) : Bool := irreversible

theorem textualCase  :
    ((words.drop 4).take 3 = ["וטבחו", "או", "מכרו"]) ∧
    (fourOrFive2945 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 8 = ["מה", "טביחה", "שאינה", "חוזרת", "אף", "מכירה", "שאינה", "חוזרת"]) ∧
    (fourOrFive2945 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaleThatCannotBeUndone
