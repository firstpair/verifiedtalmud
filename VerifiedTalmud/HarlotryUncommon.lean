import VerifiedTalmud.Catalog
/-! 17b:1. Concern. No. -/
namespace Talmud.HarlotryUncommon
open Catalog

def words : List String := ["זנות", "לא", "שכיחא"]

abbrev common5419 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["זנות"]) ∧
    (common5419 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["לא", "שכיחא"]) ∧
    (common5419 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HarlotryUncommon
