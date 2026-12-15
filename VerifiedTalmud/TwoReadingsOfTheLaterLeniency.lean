import VerifiedTalmud.Catalog
/-! 14a:14–15. The two coordinates are the earlier and later judgments. The proposal removes definite status but retains the stain category. Order the three possible judgments by severity. Both accounts descend by one category and the endpoint of the first is the starting point of the second. -/
namespace Talmud.TwoReadingsOfTheLaterLeniency
open Catalog

def paragraph14 : List String := ["איבעיא", "להו", "היכי", "קאמר", "כל", "ימיו", "טימא", "משום", "נדה", "ולעת", "זקנתו", "טיהר", "משום", "נדה", "וטימא", "משום", "כתם"]
def paragraph15 : List String := ["או", "דלמא", "כל", "ימיו", "טימא", "משום", "כתם", "ולעת", "זקנתו", "טיהר", "מולא", "כלום"]

def words : List String := paragraph14 ++ paragraph15
inductive Status where | clear | stain | definite deriving DecidableEq
open Status
abbrev change (first : Bool) := if first then (definite,stain) else (stain,clear)
abbrev grade : Status → Nat | clear => 0 | stain => 1 | definite => 2

theorem textualCase  :
    ((words.drop 4).take 13 = ["כל", "ימיו", "טימא", "משום", "נדה", "ולעת", "זקנתו", "טיהר", "משום", "נדה", "וטימא", "משום", "כתם"]) ∧
    ((change true).1 = definite ∧ (change true).2 ≠ clear ∧ (change true).2 = stain) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 17).take 12 = ["או", "דלמא", "כל", "ימיו", "טימא", "משום", "כתם", "ולעת", "זקנתו", "טיהר", "מולא", "כלום"]) ∧
    (grade (change f).1 = grade (change f).2 + 1 ∧ (change true).2 = (change false).1) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoReadingsOfTheLaterLeniency
