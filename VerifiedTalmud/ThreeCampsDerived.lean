import VerifiedTalmud.Catalog
/-! 105b:15–16. Number the camps in order. The first is already known, and the repeated phrase adds one. Each repeated phrase adds one camp to the count. -/
namespace Talmud.ThreeCampsDerived
open Catalog

def paragraph15 : List String := ["כשהוא", "אומר", "בפר", "העדה", "(ויקרא", "ד,", "יב)", "מחוץ", "למחנה", "שאין", "צריך", "לומר", "שהרי", "כבר", "נאמר", "(ויקרא", "ד,", "כא)", "כאשר", "שרף", "את", "הפר", "הראשון", "ליתן", "לו", "מחנה", "שניה"]
def paragraph16 : List String := ["כשהוא", "אומר", "מחוץ", "למחנה", "בדשן", "שאצ\"ל", "שהרי", "כבר", "נאמר", "(ויקרא", "ד,", "יב)", "על", "שפך", "הדשן", "ישרף", "ליתן", "לו", "מחנה", "שלישית"]

def words : List String := paragraph15 ++ paragraph16


theorem textualCase (first second : Nat) :
    ((words.drop 23).take 4 = ["ליתן", "לו", "מחנה", "שניה"]) ∧
    (first = 1 → second = first + 1 → second = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    ((words.drop 43).take 4 = ["ליתן", "לו", "מחנה", "שלישית"]) ∧
    (a = 1 → b = a + 1 → c = b + 1 → c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeCampsDerived
