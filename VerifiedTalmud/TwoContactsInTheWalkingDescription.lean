import VerifiedTalmud.Catalog
/-! 44b:18. The description of priestly disqualifications covers contact at either the ankles or the knees while walking. The two examples each meet the stated description independently. The rest of the list continues on 45a. -/
namespace Talmud.TwoContactsInTheWalkingDescription
open Catalog

def words : List String := ["מתני׳", "מקיש", "בקרסוליו", "ובארכבותיו"]

abbrev listed336 (ankles knees : Bool) := ankles || knees

theorem textualCase (a k : Bool) :
    ((words.drop 0).take 4 = ["מתני׳", "מקיש", "בקרסוליו", "ובארכבותיו"]) ∧
    (listed336 a k = true ↔ a = true ∨ k = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

theorem consequence  :
    ((words.drop 1).take 3 = ["מקיש", "בקרסוליו", "ובארכבותיו"]) ∧
    (listed336 true false = true ∧ listed336 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoContactsInTheWalkingDescription
