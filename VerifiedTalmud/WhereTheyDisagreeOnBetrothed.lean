import VerifiedTalmud.Catalog
/-! 58a:14. About what. Holds. -/
namespace Talmud.WhereTheyDisagreeOnBetrothed
open Catalog

def words : List String := ["במאי", "קא", "מיפלגי", "ר\"א", "סבר"]

abbrev asked4642 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["במאי", "קא", "מיפלגי"]) ∧
    (asked4642 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["ר\"א", "סבר"]) ∧
    (asked4642 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereTheyDisagreeOnBetrothed
