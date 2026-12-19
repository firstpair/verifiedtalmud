import VerifiedTalmud.Catalog
/-! 12a:6. Written. Asked. -/
namespace Talmud.BetweenTheEveningsIncense
open Catalog

def words : List String := ["ובין", "הערבים", "דכתיב", "גבי", "קטרת", "ונרות", "למה", "לי"]

abbrev extra4913 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ובין", "הערבים"]) ∧
    (extra4913 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 6 = ["דכתיב", "גבי", "קטרת", "ונרות", "למה", "לי"]) ∧
    (extra4913 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetweenTheEveningsIncense
