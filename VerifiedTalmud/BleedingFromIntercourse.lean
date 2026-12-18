import VerifiedTalmud.Catalog
/-! 65b:20. Count the occurrences of bleeding so far. No more; she is divorced. -/
namespace Talmud.BleedingFromIntercourse
open Catalog

def words : List String := ["תנו", "רבנן", "הרואה", "דם", "מחמת", "תשמיש", "משמשת", "פעם", "ראשונה", "ושניה", "ושלישית", "מכאן", "ואילך", "לא", "תשמש", "עד", "שתתגרש"]

abbrev allowed2548 (occurrences : Nat) : Bool := occurrences < 3

theorem textualCase  :
    ((words.drop 2).take 9 = ["הרואה", "דם", "מחמת", "תשמיש", "משמשת", "פעם", "ראשונה", "ושניה", "ושלישית"]) ∧
    (allowed2548 0 = true ∧ allowed2548 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["מכאן", "ואילך", "לא", "תשמש", "עד", "שתתגרש"]) ∧
    (allowed2548 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BleedingFromIntercourse
