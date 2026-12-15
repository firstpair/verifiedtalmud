import VerifiedTalmud.Catalog
/-! 37b:1. The first flag marks food that shrivels and improves, the second coals covered with ashes. Here it is different because he covered the coals, and that is why it may be left. The first flag marks coals covered with ashes, the second that they reignited. The case needed stating where the covered coals reignited: it does not revert to the original prohibition. -/
namespace Talmud.CoveredCoalsThatReignited
open Catalog

def words : List String := ["שמע", "מינה", "מצטמק", "ויפה", "לו", "מותר", "שאני", "הכא", "דקטמה", "אי", "הכי", "מאי", "למימרא", "הובערה", "איצטריכא", "ליה", "מהו", "דתימא", "כיון", "דהובערה", "הדרא", "לה", "למילתא", "קמייתא", "קמשמע", "לן"]

abbrev mayLeave (shrivelsImproves covered : Bool) : Bool := covered || !shrivelsImproves
abbrev stillPermitted (covered reignited : Bool) : Bool := covered || !reignited

theorem textualCase (c : Bool) :
    ((words.drop 6).take 3 = ["שאני", "הכא", "דקטמה"]) ∧
    (mayLeave true c = c ∧ mayLeave false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    ((words.drop 13).take 3 = ["הובערה", "איצטריכא", "ליה"]) ∧
    (stillPermitted true r = true ∧ stillPermitted false true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CoveredCoalsThatReignited
