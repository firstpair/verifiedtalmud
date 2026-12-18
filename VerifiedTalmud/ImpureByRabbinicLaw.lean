import VerifiedTalmud.Catalog
/-! 58a:1. Rabbinic. Rabbinic only. -/
namespace Talmud.ImpureByRabbinicLaw
open Catalog

def words : List String := ["מדרבנן"]

abbrev level3295 : String := "rabbinic"

theorem textualCase  :
    ((words.drop 0).take 1 = ["מדרבנן"]) ∧
    (level3295 = "rabbinic") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["מדרבנן"]) ∧
    (level3295 ≠ "Torah") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureByRabbinicLaw
