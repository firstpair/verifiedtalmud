import VerifiedTalmud.Catalog
/-! 79b:4–5. Model the risk to an observer who sees the reversal without knowing of a prior court stipulation. This is an objection. Under equal visibility and equal ignorance both changes invite mistaken generalization, though the mistakes differ. -/
namespace Talmud.WhatObserversInferAboutLibations
open Catalog

def paragraph4 : List String := ["וליתנו", "עליהן", "דניפקו", "לחולין", "גזירה", "שמא", "יאמרו", "מוציאין", "מכלי", "שרת", "לחול"]
def paragraph5 : List String := ["השתא", "נמי", "גזירה", "שמא", "יאמרו", "נסכים", "שהפרישן", "לשום", "זבח", "זה", "כשרין", "לשום", "זבח", "אחר"]

def words : List String := paragraph4 ++ paragraph5
abbrev appearance1363 (seesChange knowsCondition : Bool) := seesChange && !knowsCondition

theorem textualCase (knows : Bool) :
    ((words.drop 4).take 7 = ["גזירה", "שמא", "יאמרו", "מוציאין", "מכלי", "שרת", "לחול"]) ∧
    (appearance1363 true knows = true ↔ knows = false) := by
  refine ⟨by decide, ?_⟩
  cases knows <;> decide

theorem consequence (release transfer : Bool) :
    ((words.drop 11).take 5 = ["השתא", "נמי", "גזירה", "שמא", "יאמרו"] ∧
     (words.drop 21).take 4 = ["כשרין", "לשום", "זבח", "אחר"]) ∧
    (appearance1363 release false ≠ appearance1363 transfer false ↔ release ≠ transfer) := by
  refine ⟨by decide, ?_⟩
  cases release <;> cases transfer <;> decide

end Talmud.WhatObserversInferAboutLibations
