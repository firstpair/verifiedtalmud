import VerifiedTalmud.Catalog
/-! 17a:5–6. Model a watch member outside the duty family. The possible need for daytime assistance accounts for the distinction. Continuous service removes the nighttime allowance for the duty family. -/
namespace Talmud.WatchAndDutyFamilyWineRestrictions
open Catalog

def paragraph5 : List String := ["שלש", "תעניות", "הראשונות", "אנשי", "משמר", "מתענין", "ולא", "משלימין", "כו':", "תנו", "רבנן", "מפני", "מה", "אמרו", "אנשי", "משמר", "מותרין", "לשתות", "יין", "בלילות", "אבל", "לא", "בימים", "שמא", "תכבד", "העבודה", "על", "אנשי", "בית", "אב", "ויבואו", "ויסייעו", "להם"]
def paragraph6 : List String := ["מפני", "מה", "אמרו", "אנשי", "בית", "אב", "לא", "ביום", "ולא", "בלילה", "מפני", "שהן", "עסוקין", "תמיד", "בעבודה"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayDrink67 (onDuty night : Bool) := !onDuty && night

theorem textualCase (n : Bool) :
    ((words.drop 14).take 9 = ["אנשי", "משמר", "מותרין", "לשתות", "יין", "בלילות", "אבל", "לא", "בימים"] ∧
     (words.drop 23).take 3 = ["שמא", "תכבד", "העבודה"]) ∧
    (mayDrink67 false n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    ((words.drop 36).take 12 = ["אנשי", "בית", "אב", "לא", "ביום", "ולא", "בלילה", "מפני", "שהן", "עסוקין", "תמיד", "בעבודה"]) ∧
    (mayDrink67 true n = false ∧ (mayDrink67 true n ≠ mayDrink67 false n ↔ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WatchAndDutyFamilyWineRestrictions
