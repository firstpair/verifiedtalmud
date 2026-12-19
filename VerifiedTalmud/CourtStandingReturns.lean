import VerifiedTalmud.Catalog
/-! 7a:1. Inferred. The standing can return. -/
namespace Talmud.CourtStandingReturns
open Catalog

def words : List String := ["מכלל", "דתנא", "קמא", "סבר", "ניתן", "לחזרת", "עמידת", "ב\"ד"]

abbrev returns3767 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["מכלל", "דתנא", "קמא", "סבר"]) ∧
    (returns3767 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ניתן", "לחזרת", "עמידת", "ב\"ד"]) ∧
    (returns3767 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtStandingReturns
