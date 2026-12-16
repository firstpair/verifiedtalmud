import VerifiedTalmud.Catalog
/-! 77b:13. The suggested hand analogy requires the woman to be near her courtyard. Assume other conditions satisfied. The agency reading permits acquisition at a distance. This is the initial explanation of the dispute. -/
namespace Talmud.CourtyardAsHandOrAgent
open Catalog

def words : List String := ["לימא", "בהא", "קמיפלגי", "דמר", "סבר", "חצר", "משום", "ידה", "אתרבאי", "ומר", "סבר", "חצר", "משום", "שליחות", "אתרבאי"]

abbrev acquires129 (agency nearby : Bool) := agency || nearby

theorem textualCase (n : Bool) :
    ((words.drop 5).take 4 = ["חצר", "משום", "ידה", "אתרבאי"]) ∧
    (acquires129 false n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    ((words.drop 11).take 4 = ["חצר", "משום", "שליחות", "אתרבאי"]) ∧
    (acquires129 false n ≠ acquires129 true n ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.CourtyardAsHandOrAgent
