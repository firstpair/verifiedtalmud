import VerifiedTalmud.Catalog
/-! 122a:1. Asked. Asked. -/
namespace Talmud.AccordingToWhom
open Catalog

def words : List String := ["אליבא", "דמאן"]

abbrev asked3698 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["אליבא"]) ∧
    (asked3698 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["דמאן"]) ∧
    (asked3698 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AccordingToWhom
