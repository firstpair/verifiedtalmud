import VerifiedTalmud.Catalog
/-! 12b:11. The pair records whether the opening and the end of the verse are read strictly. The question assumes exactly one is. The reply settles the choice by the general pattern. The model only tracks which half is strict. -/
namespace Talmud.ExactEndOfVerse
open Catalog

def words : List String := ["מאי", "חזית", "דאמרת", "סיפיה", "דקרא", "דוקא", "דלמא", "רישא", "דוקא", "לא", "מצית", "אמרת", "מה", "מצינו", "בכל", "מקום", "מכשיר", "למעלה", "אף", "כאן", "מכשיר", "למעלה"]

abbrev exact (endExact : Bool) : Bool × Bool := (!endExact, endExact)

theorem textualCase (a : Bool) :
    ((words.drop 0).take 9 = ["מאי", "חזית", "דאמרת", "סיפיה", "דקרא", "דוקא", "דלמא", "רישא", "דוקא"]) ∧
    ((exact a).1 ≠ (exact a).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 12).take 10 = ["מה", "מצינו", "בכל", "מקום", "מכשיר", "למעלה", "אף", "כאן", "מכשיר", "למעלה"]) ∧
    (exact a = exact b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ExactEndOfVerse
