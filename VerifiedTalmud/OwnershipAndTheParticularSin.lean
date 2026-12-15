import VerifiedTalmud.Catalog
/-! 28a:1–2. In this regular sin-offering comparison the father’s offering fails the personal requirement regardless of the offense. For one’s own offering the second phrase still requires the designated offense. The test covers only these two conditions. -/
namespace Talmud.OwnershipAndTheParticularSin
open Catalog

def paragraph1 : List String := ["בזמן", "שהן", "סתומין", "ולא", "בזמן", "שהן", "מפורשין", "ת\"ל", "(ויקרא", "ד,", "כג)", "קרבנו", "בקרבנו", "הוא", "יוצא", "ואינו", "יוצא", "בקרבן", "אביו"]
def paragraph2 : List String := ["יכול", "לא", "יצא", "במעות", "שהפריש", "אפי'", "מן", "הקלה", "על", "הקלה", "מן", "החמורה", "על", "החמורה", "אבל", "יוצא", "בקרבן", "שהפריש", "לעצמו", "מן", "הקלה", "על", "החמורה", "מן", "החמורה", "על", "הקלה", "ת\"ל", "(ויקרא", "ד,", "כג)", "קרבנו", "על", "חטאתו", "עד", "שיהא", "קרבנו", "לשום", "חטאו"]

def words : List String := paragraph1 ++ paragraph2
abbrev matchesOffering (own sameSin : Bool) := own && sameSin

theorem textualCase (s : Bool) :
    ((words.drop 12).take 7 = ["בקרבנו", "הוא", "יוצא", "ואינו", "יוצא", "בקרבן", "אביו"]) ∧
    (matchesOffering false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 50).take 8 = ["קרבנו", "על", "חטאתו", "עד", "שיהא", "קרבנו", "לשום", "חטאו"]) ∧
    (matchesOffering true s = s ∧ matchesOffering true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OwnershipAndTheParticularSin
