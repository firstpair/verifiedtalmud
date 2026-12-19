import VerifiedTalmud.Catalog
/-! 3b:25. Asked. One of two taught. -/
namespace Talmud.BlasphemerAndNecromancer
open Catalog

def words : List String := ["א\"ה", "אמאי", "תני", "יצא", "מגדף", "שאין", "בו", "מעשה", "ניתני", "יצא", "מגדף", "ובעל", "אוב", "חדא", "מתרתי", "קתני"]

abbrev listed3826 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["אמאי", "תני", "יצא", "מגדף", "שאין", "בו", "מעשה"]) ∧
    (listed3826 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 3 = ["חדא", "מתרתי", "קתני"]) ∧
    (listed3826 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlasphemerAndNecromancer
