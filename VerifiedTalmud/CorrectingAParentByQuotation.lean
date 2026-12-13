import VerifiedTalmud.Catalog
/-! 32a:13. In Shmuel’s instruction to Rav Yehuda, removing a direct accusation suffices only if the replacement avoids a corrective assertion that would still cause distress. Of the modeled forms, only one avoids both the explicit charge and the direct assertion of error. This captures the two successive exclusions in the dialogue. -/
namespace Talmud.CorrectingAParentByQuotation
open Catalog

def words : List String := ["א\"ל", "שמואל", "לרב", "יהודה", "שיננא", "לא", "תימא", "ליה", "לאבוך", "הכי", "דתניא", "הרי", "שהיה", "אביו", "עובר", "על", "דברי", "תורה", "אל", "יאמר", "לו", "אבא", "עברת", "על", "דברי", "תורה", "אלא", "אומר", "לו", "אבא", "כך", "כתוב", "בתורה", "כך", "כתוב", "בתורה", "צעורי", "קא", "מצער", "ליה", "אלא", "אומר", "לו", "אבא", "מקרא", "כתוב", "בתורה", "כך"]

def acceptable (accuses asserts : Bool) := !accuses && !asserts

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["לרב", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 18).take 8 = ["אל", "יאמר", "לו", "אבא", "עברת", "על", "דברי", "תורה"] ∧
     (words.drop 33).take 7 = ["כך", "כתוב", "בתורה", "צעורי", "קא", "מצער", "ליה"]) ∧
    (acceptable false a ≠ acceptable true a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 40).take 8 = ["אלא", "אומר", "לו", "אבא", "מקרא", "כתוב", "בתורה", "כך"]) ∧
    (acceptable a b = true ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CorrectingAParentByQuotation
