import VerifiedTalmud.Catalog
/-! 32b:4–5. Represent the first case by the earlier order of the gullet event, with the two times as gullet and windpipe respectively. The second objection uses strict temporal order independently of the redundancy objection. -/
namespace Talmud.TwoObjectionsToTheEarlierReading
open Catalog

def paragraph4 : List String := ["אימא", "וכבר", "שחט", "את", "הוושט", "מעיקרא"]
def paragraph5 : List String := ["אמר", "ליה", "שתי", "תשובות", "בדבר", "חדא", "דהיינו", "קמייתא", "ועוד", "הא", "תנן", "ואח\"כ"]

def words : List String := paragraph4 ++ paragraph5
abbrev revised56 (first second : Nat) := first < second
abbrev literal56 (first second : Nat) := second < first

theorem textualCase (g w : Nat) :
    ((words.drop 0).take 6 = ["אימא", "וכבר", "שחט", "את", "הוושט", "מעיקרא"] ∧
     (words.drop 11).take 3 = ["חדא", "דהיינו", "קמייתא"]) ∧
    (revised56 g w ↔ g + 1 ≤ w) := by
  refine ⟨by decide, ?_⟩
  unfold revised56
  omega

theorem consequence (g w : Nat) :
    ((words.drop 14).take 4 = ["ועוד", "הא", "תנן", "ואח\"כ"]) ∧
    (revised56 g w → ¬ literal56 g w) := by
  refine ⟨by decide, ?_⟩
  unfold revised56 literal56
  omega

end Talmud.TwoObjectionsToTheEarlierReading
