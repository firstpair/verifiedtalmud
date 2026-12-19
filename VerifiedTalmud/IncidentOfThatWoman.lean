import VerifiedTalmud.Catalog
/-! 80b:12. That incident. Woman brought out. -/
namespace Talmud.IncidentOfThatWoman
open Catalog

def words : List String := ["ורבנן", "כי", "ההוא", "מעשה", "דההיא", "איתתא", "דהוה", "עובדא", "ואפיקתיה"]

abbrev incident4900 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ורבנן", "כי", "ההוא", "מעשה"]) ∧
    (incident4900 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["דההיא", "איתתא", "דהוה", "עובדא", "ואפיקתיה"]) ∧
    (incident4900 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncidentOfThatWoman
