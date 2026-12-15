import VerifiedTalmud.Catalog
/-! 5a:4–5. Consider only the proposed start of the removal obligation. The verse’s day restriction independently rules out night. Use the aligned explanation of equal halves. Count elapsed units from dawn, with positive half-day length h. -/
namespace Talmud.DaylightDividedOnTheFourteenth
open Catalog

def paragraph4 : List String := ["ואימא", "לרבות", "ליל", "י\"ד", "לביעור", "ביום", "כתיב"]
def paragraph5 : List String := ["ואימא", "מצפרא", "אך", "חלק"]

def words : List String := paragraph4 ++ paragraph5
abbrev due (day : Bool) (elapsed half : Nat) := day = true ∧ half ≤ elapsed

theorem textualCase (e h : Nat) :
    ((words.drop 0).take 7 = ["ואימא", "לרבות", "ליל", "י\"ד", "לביעור", "ביום", "כתיב"]) ∧
    (¬ due false e h) := by
  refine ⟨by decide, ?_⟩
  simp [due]

theorem consequence (h t : Nat) :
    ((words.drop 7).take 4 = ["ואימא", "מצפרא", "אך", "חלק"]) ∧
    (0 < h → ¬ due true 0 h ∧ (¬ due true t h ∧ due true (t+1) h ↔ t+1 = h)) := by
  refine ⟨by decide, ?_⟩
  simp [due] <;> omega

end Talmud.DaylightDividedOnTheFourteenth
