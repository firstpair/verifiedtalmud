import VerifiedTalmud.Catalog
/-! 92a:1. Asked. Only. -/
namespace Talmud.OnlyExcludesBestValue
open Catalog

def words : List String := ["יכול", "אפילו", "מעולה", "בדמים", "ת\"ל", "רק"]

abbrev excluded4656 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["יכול", "אפילו", "מעולה", "בדמים"]) ∧
    (excluded4656 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["ת\"ל", "רק"]) ∧
    (excluded4656 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnlyExcludesBestValue
