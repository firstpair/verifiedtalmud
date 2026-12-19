import VerifiedTalmud.Catalog
/-! 36b:1. To all of them. To all. -/
namespace Talmud.ReturnToTheEarlierOne
open Catalog

def words : List String := ["יחזיר", "לשלפניו", "לכולם", "מבעי", "ליה"]

abbrev all3713 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["יחזיר", "לשלפניו"]) ∧
    (all3713 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["לכולם", "מבעי", "ליה"]) ∧
    (all3713 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturnToTheEarlierOne
