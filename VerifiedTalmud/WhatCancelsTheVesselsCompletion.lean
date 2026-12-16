import VerifiedTalmud.Catalog
/-! 59b:1. The first field records the cited rule. Further physical work can undo either basis for completion. Thought alone undoes neither. The second field allows thought to cancel thought. This is the challenge to the cited rule. -/
namespace Talmud.WhatCancelsTheVesselsCompletion
open Catalog

def words : List String := ["מעשה", "מוציא", "מיד", "מעשה", "ומיד", "מחשבה", "מחשבה", "אין", "מוציאה", "לא", "מיד", "מעשה", "ולא", "מיד", "מחשבה", "בשלמא", "מיד", "מעשה", "לא", "מפקה", "דלא", "אתי", "דיבור", "ומבטל", "מעשה", "אלא", "מיד", "מחשבה", "מיהא", "תפיק"]

abbrev cancels675 (laterAct earlierAct : Bool) := (laterAct, laterAct || !earlierAct)

theorem textualCase (l e : Bool) :
    ((words.drop 0).take 15 = ["מעשה", "מוציא", "מיד", "מעשה", "ומיד", "מחשבה", "מחשבה", "אין", "מוציאה", "לא", "מיד", "מעשה", "ולא", "מיד", "מחשבה"]) ∧
    ((cancels675 l e).1 = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

theorem consequence (l e : Bool) :
    ((words.drop 25).take 5 = ["אלא", "מיד", "מחשבה", "מיהא", "תפיק"]) ∧
    ((cancels675 l e).1 ≠ (cancels675 l e).2 ↔ l = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

end Talmud.WhatCancelsTheVesselsCompletion
