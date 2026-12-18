import VerifiedTalmud.Catalog
/-! 3b:1. In years; the flags are height and duration. Both. -/
namespace Talmud.GreaterInYears
open Catalog

def words : List String := ["בשנים", "ואיתא", "להא", "ואיתא", "להא"]

abbrev both3394 (taller longer : Bool) : Bool := taller && longer

theorem textualCase  :
    ((words.drop 0).take 1 = ["בשנים"]) ∧
    (both3394 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["ואיתא", "להא", "ואיתא", "להא"]) ∧
    (both3394 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GreaterInYears
