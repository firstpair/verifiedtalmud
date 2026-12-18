import VerifiedTalmud.Catalog
/-! 47b:1. The flag says whether one applies “since”. He would be exempt. -/
namespace Talmud.PlowingWithManyProhibitions
open Catalog

def words : List String := ["ושביעית", "ביום", "טוב", "כהן", "ונזיר", "אבית", "הטומאה", "ואי", "אמרינן", "הואיל", "אחרישה", "לא", "ליחייב", "הואיל", "וחזי", "לכיסוי", "דם", "ציפור"]

abbrev exempt3254 (since : Bool) : Bool := since

theorem textualCase  :
    ((words.drop 0).take 7 = ["ושביעית", "ביום", "טוב", "כהן", "ונזיר", "אבית", "הטומאה"]) ∧
    (exempt3254 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["ואי", "אמרינן", "הואיל", "אחרישה", "לא", "ליחייב"]) ∧
    (exempt3254 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlowingWithManyProhibitions
