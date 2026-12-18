import VerifiedTalmud.Catalog
/-! 102b:1. The flag says whether the blemish is temporary. He receives a share. -/
namespace Talmud.BlemishedPriestTakesAShare
open Catalog

def words : List String := ["כי", "טמא", "מה", "טמא", "כמה", "דלא", "טהור", "לא", "אכיל", "אף", "האי", "נמי", "כמה", "דלא", "מתקן", "לא", "אכיל", "קא", "משמע", "לן:"]

abbrev share3218 (temporaryBlemish : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 9 = ["כי", "טמא", "מה", "טמא", "כמה", "דלא", "טהור", "לא", "אכיל"]) ∧
    (share3218 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 3 = ["קא", "משמע", "לן:"]) ∧
    (share3218 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishedPriestTakesAShare
