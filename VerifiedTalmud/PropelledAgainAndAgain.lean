import VerifiedTalmud.Catalog
/-! 61a:1. The flag says whether he propels it repeatedly. By him again and again. -/
namespace Talmud.PropelledAgainAndAgain
open Catalog

def words : List String := ["התם", "דקאזיל", "מיניה", "ומיניה:"]

abbrev concern3312 (pushedRepeatedly : Bool) : Bool := pushedRepeatedly

theorem textualCase  :
    ((words.drop 0).take 1 = ["התם"]) ∧
    (concern3312 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["דקאזיל", "מיניה", "ומיניה:"]) ∧
    (concern3312 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PropelledAgainAndAgain
