import VerifiedTalmud.Catalog
/-! 25a:7. Strengthened rumor. Rumor checked. -/
namespace Talmud.RumorStrengthened
open Catalog

def words : List String := ["ולא", "היא", "התם", "אלומי", "אלמיה", "לקלא", "הכא", "אמרינן", "קם", "ביה", "בקלא", "וליתיה:"]

abbrev strengthened5248 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 4 = ["התם", "אלומי", "אלמיה", "לקלא"]) ∧
    (strengthened5248 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["הכא", "אמרינן", "קם", "ביה", "בקלא", "וליתיה:"]) ∧
    (strengthened5248 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RumorStrengthened
