import VerifiedTalmud.Catalog
/-! 105a:4. Compare division restricted to possible clarification with division in both disputed cases. The rental statement admits either clarification or retraction. Restrict the broad reading to the two examples compared in this argument. -/
namespace Talmud.ClarificationOrCertainRetraction
open Catalog

def words : List String := ["אי", "מהתם", "הוה", "אמינא", "התם", "הוא", "דאיכא", "למימר", "מיהדר", "קא", "הדר", "ביה", "ואיכא", "למימר", "פרושי", "קא", "מפרש", "אבל", "הכא", "דודאי", "קא", "הדר", "ביה", "אימא", "לא", "קא", "משמע", "לן"]

abbrev divide (broad clarificationPossible : Bool) := broad || clarificationPossible

theorem textualCase (b : Bool) :
    ((words.drop 8).take 9 = ["מיהדר", "קא", "הדר", "ביה", "ואיכא", "למימר", "פרושי", "קא", "מפרש"]) ∧
    (divide b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 17).take 11 = ["אבל", "הכא", "דודאי", "קא", "הדר", "ביה", "אימא", "לא", "קא", "משמע", "לן"]) ∧
    (divide b false = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ClarificationOrCertainRetraction
