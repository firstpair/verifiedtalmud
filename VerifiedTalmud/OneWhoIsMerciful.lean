import VerifiedTalmud.Catalog
/-! 35b:1. One who is merciful. Yes. -/
namespace Talmud.OneWhoIsMerciful
open Catalog

def words : List String := ["במי", "שהוא", "רחום", "קאמר"]

abbrev merciful3488 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["במי", "שהוא", "רחום"]) ∧
    (merciful3488 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["קאמר"]) ∧
    (merciful3488 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWhoIsMerciful
