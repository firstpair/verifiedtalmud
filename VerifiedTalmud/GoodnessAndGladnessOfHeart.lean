import VerifiedTalmud.Catalog
/-! 11a:12. The verse supplies rejoicing in goodness. The proposed identification still lacks the full phrase concerning the heart. The difference is exactly the presence of goodness without the heart qualifier in this verbal argument. -/
namespace Talmud.GoodnessAndGladnessOfHeart
open Catalog

def words : List String := ["ואימא", "בכורים", "דכתיב", "(דברים", "כו,", "יא)", "ושמחת", "בכל", "הטוב", "טוב", "איקרי", "טוב", "לבב", "לא", "איקרי"]

abbrev match515 (good heart : Bool) := good && heart

theorem textualCase  :
    ((words.drop 0).take 2 = ["ואימא", "בכורים"] ∧
     (words.drop 6).take 3 = ["ושמחת", "בכל", "הטוב"]) ∧
    (match515 true false = false ∧ match515 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g h : Bool) :
    ((words.drop 9).take 6 = ["טוב", "איקרי", "טוב", "לבב", "לא", "איקרי"]) ∧
    (g ≠ match515 g h ↔ g = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases h <;> decide

end Talmud.GoodnessAndGladnessOfHeart
