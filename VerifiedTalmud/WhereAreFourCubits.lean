import VerifiedTalmud.Catalog
/-! 48a:13. Where written? Asked. -/
namespace Talmud.WhereAreFourCubits
open Catalog

def words : List String := ["והני", "ד'", "אמות", "היכא", "כתיבא"]

abbrev asked3783 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["והני", "ד'", "אמות"]) ∧
    (asked3783 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["היכא", "כתיבא"]) ∧
    (asked3783 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereAreFourCubits
