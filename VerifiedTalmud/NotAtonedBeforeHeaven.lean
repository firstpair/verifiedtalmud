import VerifiedTalmud.Catalog
/-! 6b:1. Not before Heaven. Heaven. -/
namespace Talmud.NotAtonedBeforeHeaven
open Catalog

def words : List String := ["לא", "כיפר", "קמי", "שמיא"]

abbrev atonedBeforeHeaven3380 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["לא", "כיפר"]) ∧
    (atonedBeforeHeaven3380 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["קמי", "שמיא"]) ∧
    (atonedBeforeHeaven3380 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotAtonedBeforeHeaven
