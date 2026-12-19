import VerifiedTalmud.Catalog
/-! 53a:1. Not from before you. You be burned. -/
namespace Talmud.LestYouBeBurned
open Catalog

def words : List String := ["שלא", "תתחיל", "מפניך", "שמא", "תכוה"]

abbrev careful3625 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["שלא", "תתחיל", "מפניך"]) ∧
    (careful3625 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["שמא", "תכוה"]) ∧
    (careful3625 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LestYouBeBurned
