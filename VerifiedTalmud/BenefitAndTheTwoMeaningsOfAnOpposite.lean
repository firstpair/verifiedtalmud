import VerifiedTalmud.Catalog
/-! 27b:4–6. The second flag distinguishes doing harm from refraining. The first selects a mandatory act. Keep the numbered identity of Yehuda ben Beteira open. Track only the availability of a valid inverse oath on the proposed examples. -/
namespace Talmud.BenefitAndTheTwoMeaningsOfAnOpposite
open Catalog

def paragraph4 : List String := ["א\"ר", "יהודה", "בן", "בתירא", "מה", "אם", "הרשות", "כו':", "ורבנן", "שפיר", "קאמרי", "ליה", "לר'", "יהודה", "בן", "בתירא"]
def paragraph5 : List String := ["ור\"י", "בן", "בתירא", "אמר", "לך", "אטו", "הטבת", "אחרים", "לאו", "אע\"ג", "דליתא", "בכלל", "הרעת", "אחרים", "ורבי", "רחמנא", "הכא", "נמי", "בקיום", "מצוה", "אע\"ג", "דליתיה", "בביטול", "מצוה", "רבייה", "רחמנא"]
def paragraph6 : List String := ["ורבנן", "התם", "איתיה", "בלא", "איטיב", "הכא", "מי", "איתיה", "בלא", "אקיים:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev negative (duty harm : Bool) := !duty && !harm

theorem textualCase (d : Bool) :
    ((words.drop 21).take 9 = ["אטו", "הטבת", "אחרים", "לאו", "אע\"ג", "דליתא", "בכלל", "הרעת", "אחרים"] ∧
     (words.drop 43).take 4 = ["התם", "איתיה", "בלא", "איטיב"]) ∧
    (negative d true ≠ negative d false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (h : Bool) :
    ((words.drop 43).take 9 = ["התם", "איתיה", "בלא", "איטיב", "הכא", "מי", "איתיה", "בלא", "אקיים:"]) ∧
    (negative false h ≠ negative true h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BenefitAndTheTwoMeaningsOfAnOpposite
