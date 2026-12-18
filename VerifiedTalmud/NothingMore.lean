import VerifiedTalmud.Catalog
/-! 36b:1. No. Nothing. -/
namespace Talmud.NothingMore
open Catalog

def words : List String := ["ותו", "לא", "מידי"]

abbrev further3116 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["ותו"]) ∧
    (further3116 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["לא", "מידי"]) ∧
    (further3116 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NothingMore
