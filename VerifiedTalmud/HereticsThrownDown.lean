import VerifiedTalmud.Catalog
/-! 26b:1. Correct. Lowered. -/
namespace Talmud.HereticsThrownDown
open Catalog

def words : List String := ["ולא", "מורידין", "אבל", "המינין", "והמסורות", "והמומרים", "היו", "מורידין", "ולא", "מעלין"]

abbrev lowered4154 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ולא", "מורידין"]) ∧
    (lowered4154 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 8 = ["אבל", "המינין", "והמסורות", "והמומרים", "היו", "מורידין", "ולא", "מעלין"]) ∧
    (lowered4154 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HereticsThrownDown
