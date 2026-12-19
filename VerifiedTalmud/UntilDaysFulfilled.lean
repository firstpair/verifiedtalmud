import VerifiedTalmud.Catalog
/-! 6b:5. Say. Fulfilled. -/
namespace Talmud.UntilDaysFulfilled
open Catalog

def words : List String := ["לימא", "כתנאי", "(במדבר", "ו,", "ה)", "עד", "מלאת", "הימים"]

abbrev tannaitic5620 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["לימא", "כתנאי"]) ∧
    (tannaitic5620 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["עד", "מלאת", "הימים"]) ∧
    (tannaitic5620 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilDaysFulfilled
