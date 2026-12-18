import VerifiedTalmud.Catalog
/-! 16a:13. The flag says whether the animal case is like Shabbat. The animal is like Shabbat. -/
namespace Talmud.AnimalLikeShabbat
open Catalog

def words : List String := ["אמר", "לי", "הבא", "על", "הבהמה", "יוכיח", "אמרתי", "לו", "הבהמה", "כשבת:"]

abbrev proofValid3345 (likeShabbat : Bool) : Bool := !likeShabbat

theorem textualCase  :
    ((words.drop 0).take 6 = ["אמר", "לי", "הבא", "על", "הבהמה", "יוכיח"]) ∧
    (proofValid3345 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["אמרתי", "לו", "הבהמה", "כשבת:"]) ∧
    (proofValid3345 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnimalLikeShabbat
