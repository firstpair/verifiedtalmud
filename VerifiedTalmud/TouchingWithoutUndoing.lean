import VerifiedTalmud.Catalog
/-! 33b:1. Asked. No. -/
namespace Talmud.TouchingWithoutUndoing
open Catalog

def words : List String := ["או", "דילמא", "נוגעת", "היתה", "ולא", "סתרה"]

abbrev undone4459 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["או", "דילמא", "נוגעת", "היתה"]) ∧
    (undone4459 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["ולא", "סתרה"]) ∧
    (undone4459 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TouchingWithoutUndoing
