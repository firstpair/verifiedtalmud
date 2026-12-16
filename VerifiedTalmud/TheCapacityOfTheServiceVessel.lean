import VerifiedTalmud.Catalog
/-! 22a:1. The contrast begins on 21b with vessels that hold a quarter-log. Across both capacities the baraita requires a service vessel. In the reply immediately following, a small vessel can be a conduit for a separately adequate Basin. Its capacity need not determine whether the Basin holds enough for four priests. -/
namespace Talmud.TheCapacityOfTheServiceVessel
open Catalog

def words : List String := ["בין", "שאין", "בהן", "רביעית", "ובלבד", "שיהו", "כלי", "שרת"]

abbrev candidate975 (service quarter : Bool) := service && (quarter || !quarter)
abbrev conduit975 (service quarter basin : Bool) := candidate975 service quarter && basin

theorem textualCase (s q : Bool) :
    ((words.drop 0).take 8 = ["בין", "שאין", "בהן", "רביעית", "ובלבד", "שיהו", "כלי", "שרת"]) ∧
    (candidate975 s q = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases q <;> decide

theorem consequence (b : Bool) :
    ((words.drop 4).take 4 = ["ובלבד", "שיהו", "כלי", "שרת"]) ∧
    (conduit975 true false b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheCapacityOfTheServiceVessel
