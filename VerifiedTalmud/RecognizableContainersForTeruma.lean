import VerifiedTalmud.Catalog
/-! 62a:7–10. Treat the wish to complete separation properly as the reason to care about the warning. Compare literal ownership with suitability through immunity to impurity for the listed materials. -/
namespace Talmud.RecognizableContainersForTeruma
open Catalog

def paragraph7 : List String := ["אמר", "מר", "נוטל", "הימנה", "כדי", "חלה", "ומניחה", "בכפישא", "או", "באנחותא", "וכשבא", "ע\"ה", "ליטול", "נוטל", "את", "שתיהן", "ואינו", "חושש", "וליחוש", "דילמא", "נגע", "בה", "דאמרי'", "ליה", "חזי", "אי", "נגעת", "בה", "הדרא", "לטיבלא"]
def paragraph8 : List String := ["וליחוש", "דילמא", "לא", "איכפת", "ליה", "השתא", "לתקוני", "קא", "מיכוין", "מיכפת", "לא", "איכפת", "ליה"]
def paragraph9 : List String := ["אמר", "מר", "נוטל", "הימנה", "כדי", "תרומה", "ומניחה", "בכליו", "של", "חבר", "וכשבא", "ע\"ה", "ליטול", "נוטל", "את", "שתיהן", "ואינו", "חושש", "וליחוש", "דילמא", "נגע", "בה", "בשלמא", "התם", "אית", "ליה", "היכרא", "הכא", "מאי", "היכרא", "אית", "ליה", "דמנח", "ליה", "בכלי", "גללים", "בכלי", "אבנים", "בכלי", "אדמה"]
def paragraph10 : List String := ["א\"ה", "מאי", "איריא", "דחבר", "אפי'", "דעם", "הארץ", "נמי", "ה\"נ", "קאמר", "בכלים", "של", "עם", "הארץ", "הראויין", "להשתמש", "בהן", "חבר:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev deterrent (recognizes cares : Bool) := recognizes && cares
abbrev suitable (immune ownerIsHaver requireOwner : Bool) := immune && (ownerIsHaver || !requireOwner)

theorem textualCase (c : Bool) :
    ((words.drop 24).take 6 = ["חזי", "אי", "נגעת", "בה", "הדרא", "לטיבלא"] ∧
     (words.drop 35).take 4 = ["השתא", "לתקוני", "קא", "מיכוין"]) ∧
    (deterrent true c ≠ deterrent false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i h : Bool) :
    ((words.drop 77).take 6 = ["בכלי", "גללים", "בכלי", "אבנים", "בכלי", "אדמה"] ∧
     (words.drop 93).take 8 = ["בכלים", "של", "עם", "הארץ", "הראויין", "להשתמש", "בהן", "חבר:"]) ∧
    (suitable i h false ≠ suitable i h true ↔ i = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases h <;> decide

end Talmud.RecognizableContainersForTeruma
