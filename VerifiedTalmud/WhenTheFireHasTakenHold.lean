import VerifiedTalmud.Catalog
/-! 46a:4–5. Read the first qualification as limited to disqualified limbs and the second as covering both classes. Hold the other requirements fixed. Assume the disqualification is of the sort discussed, where prior burning matters. -/
namespace Talmud.WhenTheFireHasTakenHold
open Catalog

def paragraph4 : List String := ["ודוקא", "שמשלה", "בהן", "האור", "אבל", "לא", "משלה", "בהן", "האור", "לא"]
def paragraph5 : List String := ["איכא", "דאמרי", "אחד", "כשירין", "ואחד", "פסולין", "אי", "משלה", "בהן", "האור", "אין", "ואי", "לא", "לא"]

def words : List String := paragraph4 ++ paragraph5
abbrev separate (second valid begun : Bool) := begun || (valid && !second)

theorem textualCase (v b : Bool) :
    ((words.drop 0).take 4 = ["ודוקא", "שמשלה", "בהן", "האור"] ∧
     (words.drop 12).take 4 = ["אחד", "כשירין", "ואחד", "פסולין"]) ∧
    (separate false v b ≠ separate true v b ↔ v = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases b <;> decide

theorem consequence (s b : Bool) :
    ((words.drop 16).take 8 = ["אי", "משלה", "בהן", "האור", "אין", "ואי", "לא", "לא"]) ∧
    (separate s false b = b) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.WhenTheFireHasTakenHold
