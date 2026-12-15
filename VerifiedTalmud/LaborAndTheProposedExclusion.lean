import VerifiedTalmud.Catalog
/-! 36b:15–16. Compare a general involuntary-cause exclusion with one withholding the exclusion from labor. Track the premise of the objection alone without extending it to the next discussion. -/
namespace Talmud.LaborAndTheProposedExclusion
open Catalog

def paragraph15 : List String := ["אדרבה", "מטהר", "אני", "באונס", "שכן", "אונס", "בזב", "טהור", "השתא", "מיהא", "באשה", "קיימינן", "ואונס", "באשה", "לא", "אשכחן"]
def paragraph16 : List String := ["ואיבעית", "אימא", "מאי", "דעתיך", "לטהורי", "באונס", "ולטמויי", "בולד", "אין", "לך", "אונס", "גדול", "מזה"]

def words : List String := paragraph15 ++ paragraph16
abbrev involuntary (labor other : Bool) := labor || other
abbrev selective (labor other : Bool) := involuntary labor other && !labor

theorem textualCase (l o : Bool) :
    ((words.drop 20).take 4 = ["לטהורי", "באונס", "ולטמויי", "בולד"] ∧
     (words.drop 24).take 5 = ["אין", "לך", "אונס", "גדול", "מזה"]) ∧
    (involuntary l o ≠ selective l o ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 24).take 5 = ["אין", "לך", "אונס", "גדול", "מזה"]) ∧
    (involuntary true o = true ∧ selective true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LaborAndTheProposedExclusion
