import VerifiedTalmud.Catalog
/-! 115a:4. At the canopy. A burned man. -/
namespace Talmud.FireAtTheWedding
open Catalog

def words : List String := ["ההוא", "גברא", "דבשילהי", "הלוליה", "איתלי", "נורא", "בי", "גנני", "אמרה", "להו", "דביתהו", "חזו", "גבראי", "חזו", "גבראי", "אתו", "חזו", "גברא", "חרוכא", "דשדי", "ופסתא", "דידא", "דשדיא"]

abbrev burned4242 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 4 = ["איתלי", "נורא", "בי", "גנני"]) ∧
    (burned4242 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["אתו", "חזו", "גברא", "חרוכא"]) ∧
    (burned4242 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FireAtTheWedding
