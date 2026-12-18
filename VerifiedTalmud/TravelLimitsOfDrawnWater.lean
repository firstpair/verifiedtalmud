import VerifiedTalmud.Catalog
/-! 39a:12. For one destination each input records membership in the corresponding travel area. Compare owner and townspeople holding the drawer fixed. Test the same destination for all three types. The public water follows whoever fills the vessel. -/
namespace Talmud.TravelLimitsOfDrawnWater
open Catalog

def words : List String := ["מתני׳", "בור", "של", "יחיד", "כרגלי", "היחיד", "ושל", "אנשי", "אותה", "העיר", "כרגלי", "אנשי", "אותה", "העיר", "ושל", "עולי", "בבל", "כרגלי", "הממלא:"]

abbrev reach2129 (privateWell town owner residents drawer : Bool) := if privateWell then owner else if town then residents else drawer

theorem textualCase (o r d : Bool) :
    ((words.drop 1).take 13 = ["בור", "של", "יחיד", "כרגלי", "היחיד", "ושל", "אנשי", "אותה", "העיר", "כרגלי", "אנשי", "אותה", "העיר"]) ∧
    (reach2129 true false o r d ≠ reach2129 false true o r d ↔ o ≠ r) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> cases d <;> decide

theorem consequence (o r d : Bool) :
    ((words.drop 14).take 5 = ["ושל", "עולי", "בבל", "כרגלי", "הממלא:"]) ∧
    ((reach2129 false false o r d = true ∧ reach2129 true false o r d = false ∧ reach2129 false true o r d = false) ↔ d = true ∧ o = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> cases d <;> decide

end Talmud.TravelLimitsOfDrawnWater
