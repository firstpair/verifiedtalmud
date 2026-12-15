import VerifiedTalmud.Catalog
/-! 89b:8–10. For residents of the larger roof the coordinates track access to the large and small roofs. Equal flags represent the two symmetric configurations. Hold the large partition fit for residence. Absence of a qualifying small partition is treated as withdrawal. -/
namespace Talmud.TheLargeRoofAndTheWithdrawalOfTheSmall
open Catalog

def paragraph8 : List String := ["א\"ל", "אנא", "הכי", "אמרי", "לכו", "ל\"ש", "אלא", "שיש", "מחיצה", "על", "זה", "ומחיצה", "על", "זה", "דגדול", "מישתרי", "בגיפופי", "וקטן", "נפרץ", "במלואו", "אבל", "אין", "מחיצה", "לא", "על", "זה", "ולא", "על", "זה", "שניהן", "אסורין"]
def paragraph9 : List String := ["והא", "דיורין", "אמרת", "לן", "אי", "אמרי", "לכו", "דיורין", "הכי", "אמרי", "לכו", "ל\"ש", "אלא", "שיש", "מחיצה", "ראויה", "לדירה", "על", "זה", "ומחיצה", "ראויה", "לדירה", "על", "זה", "דגדול", "מישתרי", "בגיפופי", "וקטן", "נפרץ", "במלואו"]
def paragraph10 : List String := ["אבל", "יש", "מחיצה", "ראויה", "לדירה", "על", "הגדול", "ואין", "ראויה", "לדירה", "על", "הקטן", "אפילו", "קטן", "שרי", "לבני", "גדול", "מאי", "טעמא", "כיון", "דלא", "עבוד", "מחיצה", "סלוקי", "סליקו", "נפשייהו", "מהכא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev largeRights57 (big small : Bool) := (big,big && !small)

theorem textualCase (b : Bool) :
    ((words.drop 14).take 6 = ["דגדול", "מישתרי", "בגיפופי", "וקטן", "נפרץ", "במלואו"] ∧
     (words.drop 20).take 11 = ["אבל", "אין", "מחיצה", "לא", "על", "זה", "ולא", "על", "זה", "שניהן", "אסורין"]) ∧
    (largeRights57 b b = (b,false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    ((words.drop 61).take 12 = ["אבל", "יש", "מחיצה", "ראויה", "לדירה", "על", "הגדול", "ואין", "ראויה", "לדירה", "על", "הקטן"] ∧
     (words.drop 73).take 5 = ["אפילו", "קטן", "שרי", "לבני", "גדול"]) ∧
    (largeRights57 true s = (true,true) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheLargeRoofAndTheWithdrawalOfTheSmall
