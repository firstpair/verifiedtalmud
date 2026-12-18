import VerifiedTalmud.Catalog
/-! 28a:1. The flags say whether he is a priest and the place a small village. A small village is like a neighborhood. -/
namespace Talmud.SmallVillageLikeANeighborhood
open Catalog

def words : List String := ["ואם", "היה", "כהן", "לא", "תדור", "עמו", "במבוי", "אם", "היה", "כפר", "קטן", "זה", "היה", "מעשה", "ואמרו", "כפר", "קטן", "נידון", "כשכונה"]

abbrev mayLive3004 (priest smallVillage : Bool) : Bool := !(priest && smallVillage)

theorem textualCase  :
    ((words.drop 0).take 7 = ["ואם", "היה", "כהן", "לא", "תדור", "עמו", "במבוי"]) ∧
    (mayLive3004 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["ואמרו", "כפר", "קטן", "נידון", "כשכונה"]) ∧
    (mayLive3004 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SmallVillageLikeANeighborhood
