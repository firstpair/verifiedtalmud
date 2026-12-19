import VerifiedTalmud.Catalog
/-! 24a:15. Until he comes. Until known. -/
namespace Talmud.UntilHeComes
open Catalog

def words : List String := ["ותו", "אי", "כרבנן", "מאי", "עד", "יבא", "ויורה", "צדק", "לכם", "עד", "שיודע", "לך", "דבר", "מיבעי", "ליה"]

abbrev asked5416 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 5 = ["עד", "יבא", "ויורה", "צדק", "לכם"]) ∧
    (asked5416 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["עד", "שיודע", "לך", "דבר", "מיבעי", "ליה"]) ∧
    (asked5416 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilHeComes
