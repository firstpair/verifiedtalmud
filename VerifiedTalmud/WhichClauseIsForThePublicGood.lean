import VerifiedTalmud.Catalog
/-! 53a:18. The first component is liability. The second marks the exemption attributed to public policy in this explanation. On this reading the final phrase explains why inadvertent actors are exempt. It attaches to the negative liability outcome. -/
namespace Talmud.WhichClauseIsForThePublicGood
open Catalog

def words : List String := ["הכי", "נמי", "קאמר", "מזידין", "חייבין", "הא", "שוגגין", "פטורין", "מפני", "תיקון", "העולם"]

abbrev decision122 (deliberate : Bool) := (deliberate,!deliberate)

theorem textualCase  :
    ((words.drop 0).take 8 = ["הכי", "נמי", "קאמר", "מזידין", "חייבין", "הא", "שוגגין", "פטורין"]) ∧
    (decision122 true = (true,false) ∧ decision122 false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 6).take 5 = ["שוגגין", "פטורין", "מפני", "תיקון", "העולם"]) ∧
    ((decision122 d).2 = true ↔ (decision122 d).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhichClauseIsForThePublicGood
