import VerifiedTalmud.Catalog
/-! 72b:1. The basket counts on the first reading. A substantial covering is assumed sufficient on either standard. The custom described in this context demands more than the basket alone. -/
namespace Talmud.TwoStandardsForTheBasket
open Catalog

def words : List String := ["קלתה", "שפיר", "דמי", "דת", "יהודית", "אפילו", "קלתה", "נמי", "אסור"]

abbrev enough661 (custom basket full : Bool) := full || (basket && !custom)

theorem textualCase (b f : Bool) :
    ((words.drop 0).take 3 = ["קלתה", "שפיר", "דמי"]) ∧
    (enough661 false b f = true ↔ b = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

theorem consequence (b f : Bool) :
    ((words.drop 3).take 6 = ["דת", "יהודית", "אפילו", "קלתה", "נמי", "אסור"]) ∧
    (enough661 false b f ≠ enough661 true b f ↔ b = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

end Talmud.TwoStandardsForTheBasket
