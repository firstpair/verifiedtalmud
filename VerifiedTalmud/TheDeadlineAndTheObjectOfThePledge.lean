import VerifiedTalmud.Catalog
/-! 43b:13–14. The first reading uses maturity alone to distinguish the effective transfer in the first case from its absence in the second. Fix the first pledge as the person himself. Compare a second pledge of the underlying asset with a right only to its produce. The model tests the proposed distinction before maturity. -/
namespace Talmud.TheDeadlineAndTheObjectOfThePledge
open Catalog

def paragraph13 : List String := ["קשיא", "זמן", "אזמן", "ל\"ק", "הא", "דמטא", "זמניה", "הא", "דלא", "מטא", "זמניה"]
def paragraph14 : List String := ["אלא", "גבי", "עבד", "דמטא", "זמניה", "צריכא", "למימר", "אלא", "אידי", "ואידי", "דלא", "מטא", "זמניה", "ול\"ק", "הא", "לגופא", "והא", "לפירא"]

def words : List String := paragraph13 ++ paragraph14
abbrev byTime (due : Bool) := due
abbrev byObject (due principal : Bool) := due || principal

theorem textualCase (a b : Bool) :
    ((words.drop 0).take 11 = ["קשיא", "זמן", "אזמן", "ל\"ק", "הא", "דמטא", "זמניה", "הא", "דלא", "מטא", "זמניה"]) ∧
    ((byTime a = true ∧ byTime b = false) ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (p : Bool) :
    ((words.drop 18).take 6 = ["אלא", "אידי", "ואידי", "דלא", "מטא", "זמניה"] ∧
     (words.drop 25).take 4 = ["הא", "לגופא", "והא", "לפירא"]) ∧
    (byObject false true ≠ byObject false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheDeadlineAndTheObjectOfThePledge
