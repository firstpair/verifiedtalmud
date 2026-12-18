import VerifiedTalmud.Catalog
/-! 21a:1. Assume the owner controls the house and the tenant lacks power to consecrate it. The second flag records a tenant occupying it under a paying lease. Compare two occupied rentals. Test whether exactly one of the declarations redirects the rent. -/
namespace Talmud.TheOccupantAndTheConsecratingLandlord
open Catalog

def words : List String := ["הקדישו", "הדר", "בו", "מעלה", "שכר", "להקדש", "הקדישו", "הדר", "בו", "היכי", "מצי", "מקדיש", "לה", "(ויקרא", "כז,", "ב)", "איש", "כי", "יקדיש", "ביתו", "קדש", "אמר", "רחמנא", "מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו", "הכי", "קאמר", "הקדישו", "משכיר", "הדר", "בו", "מעלה", "שכר", "להקדש"]

abbrev treasury1983 (owner occupant : Bool) := owner && occupant

theorem textualCase (t : Bool) :
    ((words.drop 23).take 6 = ["מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו"]) ∧
    (treasury1983 true t ≠ treasury1983 false t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 29).take 9 = ["הכי", "קאמר", "הקדישו", "משכיר", "הדר", "בו", "מעלה", "שכר", "להקדש"]) ∧
    (treasury1983 a true ≠ treasury1983 b true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheOccupantAndTheConsecratingLandlord
