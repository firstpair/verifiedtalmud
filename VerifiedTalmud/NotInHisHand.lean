import VerifiedTalmud.Catalog
/-! 74a:1. Not. No. -/
namespace Talmud.NotInHisHand
open Catalog

def words : List String := ["הכא", "לאו", "בידו"]

abbrev inHand4179 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["הכא"]) ∧
    (inHand4179 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["לאו", "בידו"]) ∧
    (inHand4179 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotInHisHand
