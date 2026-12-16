import VerifiedTalmud.Catalog
/-! 39b:1. The interpretation excludes Israel from this particular collective designation even under a broader initial grouping. The restriction removes a candidate precisely when originally counted and identified as Israel. It adds no new members. -/
namespace Talmud.ReckoningAmongTheNations
open Catalog

def words : List String := ["(במדבר", "כג,", "ט)", "ובגוים", "לא", "יתחשב"]

abbrev included459 (isIsrael amongNations : Bool) := amongNations && !isIsrael

theorem textualCase (g : Bool) :
    ((words.drop 3).take 3 = ["ובגוים", "לא", "יתחשב"]) ∧
    (included459 true g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (i g : Bool) :
    ((words.drop 3).take 3 = ["ובגוים", "לא", "יתחשב"]) ∧
    (included459 i g ≠ g ↔ g = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases g <;> decide

end Talmud.ReckoningAmongTheNations
