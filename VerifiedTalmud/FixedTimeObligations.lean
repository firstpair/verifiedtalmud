import VerifiedTalmud.Catalog
/-! 117b:1. Yes. Fixed. -/
namespace Talmud.FixedTimeObligations
open Catalog

def words : List String := ["וחובות", "שקבוע", "להן", "זמן"]

abbrev fixed4482 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["וחובות"]) ∧
    (fixed4482 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["שקבוע", "להן", "זמן"]) ∧
    (fixed4482 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FixedTimeObligations
