import VerifiedTalmud.Catalog
/-! 24a:1. The remainder no longer requires a vessel. The testimony adds its combination for impurity by rabbinic law. Among the contents under discussion, needing the vessel controls the Torah rule. -/
namespace Talmud.CombiningMealOfferingRemainders
open Catalog

def words : List String := ["לא", "נצרכא", "אלא", "לשירי", "מנחה", "דאורייתא", "צריך", "לכלי", "הכלי", "מצרפו", "שא\"צ", "לכלי", "אין", "כלי", "מצרפו"]

abbrev combines567 (rabbinic needsVessel remainder : Bool) := needsVessel || (rabbinic && remainder)

theorem textualCase (r : Bool) :
    ((words.drop 0).take 5 = ["לא", "נצרכא", "אלא", "לשירי", "מנחה"]) ∧
    (combines567 r false true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (v r : Bool) :
    ((words.drop 5).take 10 = ["דאורייתא", "צריך", "לכלי", "הכלי", "מצרפו", "שא\"צ", "לכלי", "אין", "כלי", "מצרפו"]) ∧
    (combines567 false v r = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases r <;> decide

end Talmud.CombiningMealOfferingRemainders
