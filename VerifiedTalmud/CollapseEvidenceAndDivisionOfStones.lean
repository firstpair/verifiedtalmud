import VerifiedTalmud.Catalog
/-! 116b:1–4. Use some true for upper, some false for lower and none for unresolved. Assume only the two described collapse modes. Treat inspectable debris and available informed witnesses as alternative ways to learn the mode. -/
namespace Talmud.CollapseEvidenceAndDivisionOfStones
open Catalog

def paragraph1 : List String := ["מתני׳", "הבית", "והעלייה", "של", "שנים", "שנפלו", "שניהם", "חולקין", "בעצים", "ובאבנים", "ובעפר", "ורואין", "אלו", "אבנים", "העשויות", "להשתבר", "אם", "היה", "אחד", "מהן", "מכיר", "מקצת", "אבניו", "נוטלן", "ועולות", "לו", "מן", "החשבון:"]
def paragraph2 : List String := ["גמ׳", "מדקתני", "רואין", "מכלל", "דאיכא", "למיקם", "עלייהו", "אי", "בחבסא", "נפיל", "אי", "בחבטא", "נפיל"]
def paragraph3 : List String := ["אי", "הכי", "רישא", "אמאי", "חולקין", "נחזי", "אי", "בחבטא", "נפיל", "עלייתא", "איתבור", "אי", "בחבסא", "נפיל", "תתייתא", "איתבור"]
def paragraph4 : List String := ["לא", "צריכא", "דנפיל", "בליליא", "וליחזינהו", "בצפרא", "דפנינהו", "וליחזי", "מאן", "פנינהו", "ולישייליה", "דפנינהו", "בני", "רשות", "הרבים", "ואזלו", "לעלמא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev evidence (seen debris witnesses : Bool) := seen || debris || witnesses
abbrev brokenUpper (known impact : Bool) : Option Bool := if known then some impact else none

theorem textualCase (k : Bool) :
    ((words.drop 47).take 10 = ["אי", "בחבטא", "נפיל", "עלייתא", "איתבור", "אי", "בחבסא", "נפיל", "תתייתא", "איתבור"]) ∧
    (brokenUpper k true ≠ brokenUpper k false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (d w i : Bool) :
    ((words.drop 59).take 2 = ["דנפיל", "בליליא"] ∧
     (words.drop 68).take 6 = ["דפנינהו", "בני", "רשות", "הרבים", "ואזלו", "לעלמא"]) ∧
    (brokenUpper (evidence false d w) i = none ↔ d = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> cases i <;> decide

end Talmud.CollapseEvidenceAndDivisionOfStones
