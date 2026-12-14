import VerifiedTalmud.Catalog
/-! 93a:15. Assign the middle person to exactly one side and keep the two pairs fixed. The halakhic question remains open. Compare the two possible directions without assuming that either group may rely on the middle person. -/
namespace Talmud.MiddleCourtyardAllocation
open Catalog

def words : List String := ["ואם", "תימצי", "לומר", "חד", "להכא", "נפיק", "וחד", "להכא", "נפיק", "שנים", "בזה", "ושנים", "בזה", "ואחד", "באמצעי", "מהו", "הכא", "ודאי", "אי", "להכא", "נפיק", "תלתא", "הוו", "ואי", "להכא", "נפיק", "תלתא", "הוו", "או", "דילמא", "אימר", "להכא", "נפיק", "ואימר", "להכא", "נפיק"]

abbrev counts (left : Bool) := if left then (3,2) else (2,3)

theorem textualCase (l : Bool) :
    ((words.drop 9).take 6 = ["שנים", "בזה", "ושנים", "בזה", "ואחד", "באמצעי"]) ∧
    ((counts l).1 + (counts l).2 = 5 ∧ ((counts l).1 = 3 ↔ (counts l).2 ≠ 3)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 18).take 10 = ["אי", "להכא", "נפיק", "תלתא", "הוו", "ואי", "להכא", "נפיק", "תלתא", "הוו"]) ∧
    (((counts a).1 = (counts b).2) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MiddleCourtyardAllocation
