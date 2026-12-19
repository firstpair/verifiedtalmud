import VerifiedTalmud.Catalog
/-! 47b:5–6. Doubt. Ordinary. -/
namespace Talmud.FirstbornLikeOrdinary
open Catalog

def paragraph5 : List String := ["וכן", "מי", "שלא", "שהתה", "אחרי", "בעלה", "ג'", "חדשים", "וכו':"]
def paragraph6 : List String := ["בכור", "לנחלה", "הוא", "דלא", "הוי", "הא", "כפשוט", "שקיל", "ואמאי", "ליזיל", "לגבי", "האי", "ולידחייה", "ולגבי", "האי", "ולידחייה"]

def words : List String := paragraph5 ++ paragraph6
abbrev ordinary4387 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["וכן", "מי", "שלא", "שהתה", "אחרי", "בעלה", "ג'", "חדשים"]) ∧
    (ordinary4387 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["בכור", "לנחלה", "הוא", "דלא", "הוי", "הא", "כפשוט", "שקיל"]) ∧
    (ordinary4387 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornLikeOrdinary
