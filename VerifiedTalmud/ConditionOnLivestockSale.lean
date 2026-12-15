import VerifiedTalmud.Catalog
/-! 20b:16. Model only whether the stated condition supplies an exception. Leave the dilemma unresolved. One reading relies on the condition and the other does not. Track that particular ground only. -/
namespace Talmud.ConditionOnLivestockSale
open Catalog

def words : List String := ["איבעיא", "להו", "בהמה", "על", "מנת", "לשחוט", "מהו"]

abbrev conditionalException (stipulated trustCondition : Bool) := stipulated && trustCondition
abbrev remainingConcern (stipulated trustCondition : Bool) := !(conditionalException stipulated trustCondition)

theorem textualCase (s : Bool) :
    ((words.drop 2).take 5 = ["בהמה", "על", "מנת", "לשחוט", "מהו"]) ∧
    (conditionalException s true ≠ conditionalException s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    ((words.drop 0).take 7 = ["איבעיא", "להו", "בהמה", "על", "מנת", "לשחוט", "מהו"]) ∧
    (remainingConcern true t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ConditionOnLivestockSale
