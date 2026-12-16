import VerifiedTalmud.Catalog
/-! 88a:1. The preceding page addresses space below the first column. The response requires space above the second to exclude removal of a date there. Compare the two-margin answer with inspection of the first lower margin alone. This tests the specific cutting objections. -/
namespace Talmud.TheMarginsBetweenTwoColumns
open Catalog

def words : List String := ["הכא", "נמי", "כשיש", "ריוח", "מלמעלה"]

abbrev intact620 (belowFirst aboveSecond : Bool) := belowFirst && aboveSecond

theorem textualCase (a : Bool) :
    ((words.drop 0).take 5 = ["הכא", "נמי", "כשיש", "ריוח", "מלמעלה"]) ∧
    (intact620 true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b a : Bool) :
    ((words.drop 0).take 5 = ["הכא", "נמי", "כשיש", "ריוח", "מלמעלה"]) ∧
    (intact620 b a ≠ b ↔ b = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.TheMarginsBetweenTwoColumns
