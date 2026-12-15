import VerifiedTalmud.Catalog
/-! 69a:16–18. Fix the permission of ordinary milk and vary whether slaughter could remove the underlying prohibition. Track the proposed dependency on remedy and leave the exceptional case undecided. -/
namespace Talmud.MilkAndThePossibilityOfRemedy
open Catalog

def paragraph16 : List String := ["אלא", "כל", "מכח", "לא", "אמרינן", "דשרי"]
def paragraph17 : List String := ["והכי", "קמיבעיא", "לן", "מהו", "לגמוע", "את", "חלבו", "חלב", "דעלמא", "לא", "כאבר", "מן", "החי", "דמי", "ושרי", "האי", "נמי", "ל\"ש"]
def paragraph18 : List String := ["או", "דלמא", "התם", "אית", "ליה", "תקנתא", "לאיסוריה", "בשחיטה", "הכא", "לית", "ליה", "תקנתא", "לאיסוריה", "בשחיטה", "תיקו:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev milkAnalogy (ordinaryPermitted remedy requiredRemedy : Bool) := ordinaryPermitted && (remedy || !requiredRemedy)

theorem textualCase (r : Bool) :
    ((words.drop 13).take 11 = ["חלב", "דעלמא", "לא", "כאבר", "מן", "החי", "דמי", "ושרי", "האי", "נמי", "ל\"ש"]) ∧
    (milkAnalogy true r false = true ∧ milkAnalogy false r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 26).take 6 = ["התם", "אית", "ליה", "תקנתא", "לאיסוריה", "בשחיטה"] ∧
     (words.drop 32).take 7 = ["הכא", "לית", "ליה", "תקנתא", "לאיסוריה", "בשחיטה", "תיקו:"]) ∧
    (milkAnalogy true r true ≠ milkAnalogy true r false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MilkAndThePossibilityOfRemedy
