import VerifiedTalmud.Catalog
/-! 27b:1. Lends. Harmed himself. -/
namespace Talmud.LendingRazorToKillHimself
open Catalog

def words : List String := ["סבר", "שיולי", "משאיל", "לו", "כי", "היכי", "דמשאיל", "לו", "משאיל", "לאיניש", "אחרינא", "ואתא", "ההוא", "גברא", "לאורועי", "נפשיה"]

abbrev lends4715 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["סבר", "שיולי", "משאיל", "לו"]) ∧
    (lends4715 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["ואתא", "ההוא", "גברא", "לאורועי", "נפשיה"]) ∧
    (lends4715 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LendingRazorToKillHimself
