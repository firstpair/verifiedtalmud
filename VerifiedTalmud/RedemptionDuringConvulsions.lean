import VerifiedTalmud.Catalog
/-! 30a:9. The objection assumes standing and valuation are required. The cited rule supplies a counterexample when all remaining requirements are met. For either completed case in the baraita, living status is retained for this purpose. Other requirements still matter. -/
namespace Talmud.RedemptionDuringConvulsions
open Catalog

def words : List String := ["וכי", "תימא", "בעי", "העמדה", "והערכה", "והתנן", "שחט", "בה", "שנים", "או", "רוב", "שנים", "ועדיין", "היא", "מפרכסת", "הרי", "היא", "כחיה", "לכל", "דבריה"]

abbrev eligible573 (convulsing otherConditions : Bool) := convulsing && otherConditions

theorem textualCase  :
    ((words.drop 0).take 5 = ["וכי", "תימא", "בעי", "העמדה", "והערכה"]) ∧
    (eligible573 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 12).take 8 = ["ועדיין", "היא", "מפרכסת", "הרי", "היא", "כחיה", "לכל", "דבריה"]) ∧
    (eligible573 true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RedemptionDuringConvulsions
