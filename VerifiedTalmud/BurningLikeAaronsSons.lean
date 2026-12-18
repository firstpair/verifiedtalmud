import VerifiedTalmud.Catalog
/-! 75a:14. The flag says whether the burning follows the sons of Aaron. Burning the soul with the body intact. -/
namespace Talmud.BurningLikeAaronsSons
open Catalog

def words : List String := ["וכ\"ש", "אש", "עצמה", "ונקיף", "לה", "חבילי", "זמורות", "ונקלה", "אתיא", "שריפה", "שריפה", "מבני", "אהרן", "מה", "להלן", "שריפת", "נשמה", "וגוף", "קיים", "אף", "כאן", "שריפת", "נשמה", "וגוף", "קיים"]

abbrev bodyIntact2283 (bySons : Bool) := bySons

theorem textualCase  :
    ((words.drop 3).take 5 = ["ונקיף", "לה", "חבילי", "זמורות", "ונקלה"]) ∧
    (bodyIntact2283 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 12 = ["מה", "להלן", "שריפת", "נשמה", "וגוף", "קיים", "אף", "כאן", "שריפת", "נשמה", "וגוף", "קיים"]) ∧
    (bodyIntact2283 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurningLikeAaronsSons
