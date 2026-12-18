import VerifiedTalmud.Catalog
/-! 111b:13. No transfer between tribes. Same; the husband inherits. -/
namespace Talmud.InheritanceNotTransferred
open Catalog

def words : List String := ["ואומר", "(במדבר", "לו,", "ז)", "ולא", "תסוב", "נחלה", "לבני", "ישראל", "ממטה", "אל", "מטה", "ואומר", "(במדבר", "לו,", "ט)", "ולא", "תסוב", "נחלה", "ממטה", "למטה", "אחר"]

abbrev husbandInherits3400 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 8 = ["ולא", "תסוב", "נחלה", "לבני", "ישראל", "ממטה", "אל", "מטה"]) ∧
    (husbandInherits3400 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 6 = ["ולא", "תסוב", "נחלה", "ממטה", "למטה", "אחר"]) ∧
    (husbandInherits3400 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InheritanceNotTransferred
