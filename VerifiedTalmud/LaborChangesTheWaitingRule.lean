import VerifiedTalmud.Catalog
/-! 7a:15. This historical judicial rule distinguishes pregnancy before labor from labor in progress. Hold all other possible grounds for delay fixed. The passage explains its distinction in terms of a separate body once delivery begins. Model only the interval until birth in the cited case. -/
namespace Talmud.LaborChangesTheWaitingRule
open Catalog

def words : List String := ["ישבה", "על", "המשבר", "וכו':", "מ\"ט", "כיון", "דעקר", "גופא", "אחרינא", "הוא:"]

def context7ap11 : List String := ["מתני׳", "האשה", "שיצאה", "ליהרג", "אין", "ממתינין", "לה", "עד", "שתלד", "האשה", "שישבה", "על", "המשבר", "ממתינין", "לה", "עד", "שתלד", "האשה", "שנהרגה", "נהנין", "בשערה", "בהמה", "שנהרגה", "אסורה", "בהנאה:"]
def postpone (inLabor birthComplete : Bool) := inLabor && !birthComplete

theorem textualCase  :
    ((words.drop 0).take 4 = ["ישבה", "על", "המשבר", "וכו':"]) ∧
    ((context7ap11.drop 9).take 8 = ["האשה", "שישבה", "על", "המשבר", "ממתינין", "לה", "עד", "שתלד"] ∧ (postpone false false = false ∧ postpone true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (labor doneBirth : Bool) :
    ((words.drop 5).take 5 = ["כיון", "דעקר", "גופא", "אחרינא", "הוא:"]) ∧
    ((context7ap11.drop 9).take 8 = ["האשה", "שישבה", "על", "המשבר", "ממתינין", "לה", "עד", "שתלד"] ∧ (postpone labor doneBirth = true ↔ labor = true ∧ doneBirth = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases labor <;> cases doneBirth <;> decide

end Talmud.LaborChangesTheWaitingRule
