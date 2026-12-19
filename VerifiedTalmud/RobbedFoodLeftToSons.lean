import VerifiedTalmud.Catalog
/-! 111b:1. The flag says whether it lasts. Pay. -/
namespace Talmud.RobbedFoodLeftToSons
open Catalog

def words : List String := ["מתני׳", "הגוזל", "ומאכיל", "את", "בניו", "והניח", "לפניהם", "פטורין", "מלשלם", "ואם", "היה", "דבר", "שיש", "בו", "אחריות", "חייבין", "לשלם:"]

abbrev pay4094 (lasting : Bool) : Bool := lasting

theorem textualCase  :
    ((words.drop 1).take 8 = ["הגוזל", "ומאכיל", "את", "בניו", "והניח", "לפניהם", "פטורין", "מלשלם"]) ∧
    (pay4094 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["ואם", "היה", "דבר", "שיש", "בו", "אחריות", "חייבין", "לשלם:"]) ∧
    (pay4094 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RobbedFoodLeftToSons
