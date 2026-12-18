import VerifiedTalmud.Catalog
/-! 69b:6. Measured in egg-bulks. With an egg-bulk each of cumin and sesame, five egg-bulks. -/
namespace Talmud.RemedyForHeartPain
open Catalog

def words : List String := ["לצרחא", "דליבא", "ליתי", "תלת", "ביעי", "נינייא", "וביעתא", "דכמונא", "וביעתא", "דשומשימי", "וליכול"]

abbrev mint2414 : Nat := 3
abbrev total2414 : Nat := mint2414 + 1 + 1

theorem textualCase  :
    ((words.drop 2).take 4 = ["ליתי", "תלת", "ביעי", "נינייא"]) ∧
    (mint2414 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["וביעתא", "דכמונא", "וביעתא", "דשומשימי"]) ∧
    (total2414 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemedyForHeartPain
