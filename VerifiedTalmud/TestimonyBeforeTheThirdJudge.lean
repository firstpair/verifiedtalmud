import VerifiedTalmud.Catalog
/-! 21b:7. Consider a panel of three. Count distinct judges receiving testimony. This tests the proposed weaker condition without adopting it as a ruling. With no testimony both tests fail. The need for a statement in the special case cannot by itself establish universal coverage. -/
namespace Talmud.TestimonyBeforeTheThirdJudge
open Catalog

def words : List String := ["ודיינין", "שאין", "מכירין", "חתימות", "ידי", "עדים", "צריכין", "להעיד", "בפני", "כל", "אחד", "ואחד", "דלמא", "לעולם", "אימא", "לך", "אין", "צריכין", "ושאני", "הכא", "דלא", "קא", "מקיימא", "הגדה", "כלל"]

abbrev some169 (heard total : Nat) := 0 < heard ∧ heard ≤ total
abbrev every169 (heard total : Nat) := heard = total

theorem textualCase (h : Nat) :
    ((words.drop 6).take 6 = ["צריכין", "להעיד", "בפני", "כל", "אחד", "ואחד"] ∧
     (words.drop 12).take 6 = ["דלמא", "לעולם", "אימא", "לך", "אין", "צריכין"]) ∧
    ((some169 h 3 ∧ ¬ every169 h 3) ↔ h = 1 ∨ h = 2) := by
  refine ⟨by decide, ?_⟩
  unfold some169 every169
  omega

theorem consequence  :
    ((words.drop 18).take 7 = ["ושאני", "הכא", "דלא", "קא", "מקיימא", "הגדה", "כלל"]) ∧
    (¬ some169 0 3 ∧ ¬ every169 0 3 ∧ some169 1 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TestimonyBeforeTheThirdJudge
