import VerifiedTalmud.Catalog
/-! 10a:1. Asked. Food for others. -/
namespace Talmud.FoodGivenToOthers
open Catalog

def words : List String := ["אי", "הכי", "בשר", "בחלב", "מאי", "איריא", "דהיתה", "לה", "שעת", "הכושר", "תיפוק", "לי", "דאוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "הוא"]

abbrev food4503 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 4 = ["בשר", "בחלב", "מאי", "איריא"]) ∧
    (food4503 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 8 = ["תיפוק", "לי", "דאוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "הוא"]) ∧
    (food4503 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoodGivenToOthers
