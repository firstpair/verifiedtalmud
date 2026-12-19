import VerifiedTalmud.Catalog
/-! 14b:1. Drink first. Already erased. -/
namespace Talmud.ScrollErasedFirst
open Catalog

def words : List String := ["משקה", "ואח\"כ", "מקריב", "את", "מנחתה", "דאי", "משום", "מגילה", "הא", "אימחיקא", "לה"]

abbrev drinkFirst4068 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["משקה", "ואח\"כ", "מקריב", "את", "מנחתה"]) ∧
    (drinkFirst4068 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["דאי", "משום", "מגילה", "הא", "אימחיקא", "לה"]) ∧
    (drinkFirst4068 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScrollErasedFirst
