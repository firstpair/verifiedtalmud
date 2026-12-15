import VerifiedTalmud.Catalog
/-! 81a:7. Take the contrast between present rabbinic and Temple-era biblical obligation as the suggested answer under examination. False in the first slot represents breast and thigh. The objection observes that biblical teruma already supplies a negative case. -/
namespace Talmud.TerumaWithinOneCategory
open Catalog

def words : List String := ["הכא", "במאי", "עסקינן", "בתרומה", "בזמן", "הזה", "דרבנן", "אבל", "בזמן", "שבהמ\"ק", "קיים", "מאי", "לא", "אדתני", "אין", "מאכילה", "בחזה", "ושוק", "ליפלוג", "וליתני", "בדידה", "בד\"א", "בתרומה", "דרבנן", "אבל", "בתרומה", "דאורייתא", "לא"]

abbrev permits (teruma rabbinic : Bool) := teruma && rabbinic

theorem textualCase (r : Bool) :
    ((words.drop 3).take 4 = ["בתרומה", "בזמן", "הזה", "דרבנן"] ∧
     (words.drop 7).take 6 = ["אבל", "בזמן", "שבהמ\"ק", "קיים", "מאי", "לא"]) ∧
    (permits true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 14).take 4 = ["אין", "מאכילה", "בחזה", "ושוק"] ∧
     (words.drop 18).take 3 = ["ליפלוג", "וליתני", "בדידה"] ∧
     (words.drop 24).take 4 = ["אבל", "בתרומה", "דאורייתא", "לא"]) ∧
    (permits false r = permits true false ∧ permits true true ≠ permits true false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TerumaWithinOneCategory
