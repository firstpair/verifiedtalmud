import VerifiedTalmud.Catalog
/-! 35b:1. Has. Undecidable. -/
namespace Talmud.NeitherHasClaim
open Catalog

def words : List String := ["אית", "ליה", "דררא", "דממונא", "ולההוא", "אית", "ליה", "דררא", "דממונא", "הכא", "אי", "דמר", "לא", "דמר", "ואי", "דמר", "לא", "דמר"]

abbrev decided4419 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["אית", "ליה", "דררא", "דממונא"]) ∧
    (decided4419 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["הכא", "אי", "דמר", "לא", "דמר"]) ∧
    (decided4419 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeitherHasClaim
