import VerifiedTalmud.Catalog
/-! 97a:1–2. Fix recovery before slaughter. The reading used in the refutation requires substitution afterward, excluding simultaneous events. Compare the initial and final readings while keeping recovery before slaughter. Exactly one describes each possible substitution time. -/
namespace Talmud.RavaPassoverSubstitutionTiming
open Catalog

def paragraph1 : List String := ["יכול", "אף", "לפני", "הפסח", "כן", "תלמוד", "לומר", "הוא", "הוא", "קרב", "ואין", "תמורת", "הפסח", "קריבה"]
def paragraph2 : List String := ["היכי", "דמי", "אילימא", "שנמצא", "קודם", "שחיטה", "והמיר", "בו", "קודם", "שחיטה", "פשיטא", "למה", "לי", "קרא", "אלא", "לאו", "שנמצא", "קודם", "שחיטה", "והמיר", "בו", "אחר", "שחיטה", "תיובתא", "דרבא", "תיובתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev proposedCase (foundBefore exchangedBefore : Bool) := foundBefore && !exchangedBefore

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 38).take 1 = ["דרבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 7 = ["שנמצא", "קודם", "שחיטה", "והמיר", "בו", "אחר", "שחיטה"] ∧
     (words.drop 37).take 3 = ["תיובתא", "דרבא", "תיובתא"]) ∧
    (proposedCase true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 8 = ["שנמצא", "קודם", "שחיטה", "והמיר", "בו", "קודם", "שחיטה", "פשיטא"]) ∧
    (proposedCase true b ≠ (true && b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RavaPassoverSubstitutionTiming
