import VerifiedTalmud.Catalog
/-! 9a:4–5. Assume an unblemished original and a blemished replacement. Track legal effect only and hold other conditions fixed. Use distinct event times and test whether consecration preceded the original animal’s blemish. -/
namespace Talmud.BlemishTimingInSubstitution
open Catalog

def paragraph4 : List String := ["גמ׳", "מנא", "הני", "מילי", "דתנו", "רבנן", "(ויקרא", "כז,", "י)", "בהמה", "בבהמה", "מכאן", "שממירין", "מן", "הצאן", "על", "הבקר", "ומן", "הבקר", "על", "הצאן", "מן", "הכבשים", "על", "העזים", "ומן", "העזים", "על", "הכבשים", "ומן", "הזכרים", "על", "הנקבות", "ומן", "הנקבות", "על", "הזכרים", "ומן", "בעלי", "מומין", "על", "התמימים", "ומן", "התמימים", "על", "בעלי", "מומין"]
def paragraph5 : List String := ["יכול", "אפילו", "קדם", "מום", "להקדישן", "ת\"ל", "לא", "יחליפנו", "ולא", "ימיר", "אותו", "טוב", "ברע", "או", "רע", "בטוב", "ואיזהו", "טוב", "ברע", "בעלי", "מומין", "שקדם", "הקדישן", "את", "מומן"]

def words : List String := paragraph4 ++ paragraph5
abbrev effective (originalBlemished : Bool) (consecration defect : Nat) := originalBlemished = false ∨ consecration < defect

theorem textualCase (c d : Nat) :
    ((words.drop 37).take 10 = ["ומן", "בעלי", "מומין", "על", "התמימים", "ומן", "התמימים", "על", "בעלי", "מומין"]) ∧
    (effective false c d) := by
  refine ⟨by decide, ?_⟩
  exact Or.inl rfl

theorem consequence (c d : Nat) :
    ((words.drop 47).take 5 = ["יכול", "אפילו", "קדם", "מום", "להקדישן"] ∧
     (words.drop 66).take 6 = ["בעלי", "מומין", "שקדם", "הקדישן", "את", "מומן"]) ∧
    (c ≠ d → (¬ effective true c d ↔ d < c)) := by
  refine ⟨by decide, ?_⟩
  simp [effective]; omega

end Talmud.BlemishTimingInSubstitution
