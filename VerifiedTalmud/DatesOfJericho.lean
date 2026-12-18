import VerifiedTalmud.Catalog
/-! 146b:1. The flag says whether he entered for consummation. He does not inherit. -/
namespace Talmud.DatesOfJericho
open Catalog

def words : List String := ["אמרה", "ליה", "מן", "יהיב", "לן", "מכותבות", "דיריחו", "ואכלנא", "ביה", "נפל", "עלה", "חורבה", "ומתה", "אמרו", "חכמים", "הואיל", "ולא", "נכנס", "אחריה", "אלא", "לבודקה", "מתה", "אינו", "יורשה:"]

abbrev inherits3274 (consummation : Bool) : Bool := consummation

theorem textualCase  :
    ((words.drop 2).take 5 = ["מן", "יהיב", "לן", "מכותבות", "דיריחו"]) ∧
    (inherits3274 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 9 = ["הואיל", "ולא", "נכנס", "אחריה", "אלא", "לבודקה", "מתה", "אינו", "יורשה:"]) ∧
    (inherits3274 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DatesOfJericho
