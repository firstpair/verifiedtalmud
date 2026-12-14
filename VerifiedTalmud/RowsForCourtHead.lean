import VerifiedTalmud.Catalog
/-! 13b:7–8. Count one row on each side. The flag records that they have the understanding to listen. Those who do face their father. -/
namespace Talmud.RowsForCourtHead
open Catalog

def paragraph7 : List String := ["ת\"ר", "כשהנשיא", "נכנס", "כל", "העם", "עומדים", "ואין", "יושבים", "עד", "שאומר", "להם", "שבו", "כשאב", "ב\"ד", "נכנס", "עושים", "לו", "שורה", "אחת", "מכאן", "ושורה", "אחת", "מכאן", "עד", "שישב", "במקומו", "כשחכם", "נכנס", "אחד", "עומד", "ואחד", "יושב", "עד", "שישב", "במקומו", "בני", "חכמים", "ותלמידי", "חכמים", "בזמן", "שרבים", "צריכים", "להם", "מפסיעין", "על", "ראשי", "העם", "יצא", "לצורך", "יכנס", "וישב", "במקומו"]
def paragraph8 : List String := ["בני", "ת\"ח", "שממונים", "אביהם", "פרנס", "על", "הצבור", "בזמן", "שיש", "להם", "דעת", "לשמוע", "נכנסים", "ויושבים", "לפני", "אביהם", "ואחוריהם", "כלפי", "העם", "בזמן", "שאין", "להם", "דעת", "לשמוע", "נכנסים", "ויושבים", "לפני", "אביהם", "ופניהם", "כלפי", "העם", "רבי", "אלעזר", "בר", "ר'", "[צדוק]", "אומר", "אף", "בבית", "המשתה", "עושים", "אותם", "סניפין"]

def words : List String := paragraph7 ++ paragraph8
abbrev facesPeople (understands : Bool) := !understands

theorem textualCase (a b : Nat) :
    ((words.drop 17).take 6 = ["שורה", "אחת", "מכאן", "ושורה", "אחת", "מכאן"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (u : Bool) :
    ((words.drop 68).take 3 = ["ואחוריהם", "כלפי", "העם"] ∧
     (words.drop 80).take 3 = ["ופניהם", "כלפי", "העם"]) ∧
    (facesPeople u = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.RowsForCourtHead
