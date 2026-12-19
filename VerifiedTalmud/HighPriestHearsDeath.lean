import VerifiedTalmud.Catalog
/-! 35b:1. Death. Not. -/
namespace Talmud.HighPriestHearsDeath
open Catalog

def words : List String := ["ושמע", "שמת", "לו", "מת", "יכול", "יטמא", "אמרת", "לא", "יטמא"]

abbrev defile5433 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["ושמע", "שמת", "לו", "מת"]) ∧
    (defile5433 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["אמרת", "לא", "יטמא"]) ∧
    (defile5433 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HighPriestHearsDeath
