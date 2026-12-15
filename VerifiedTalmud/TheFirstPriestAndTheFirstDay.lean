import VerifiedTalmud.Catalog
/-! 4a:6–9. Count days for the High Priest on a later occasion. The comparison with the red heifer priest also describes sprinkling throughout the seven days. Compare the hypothetical restrictions to the first occasion and to the first High Priest. The second citation is introduced against these restrictions. -/
namespace Talmud.TheFirstPriestAndTheFirstDay
open Catalog

def paragraph6 : List String := ["מכאן", "אמרו", "שבעת", "ימים", "קודם", "יוה\"כ", "מפרישין", "כהן", "גדול", "מביתו", "ללשכת", "פרהדרין", "וכשם", "שמפרישין", "כ\"ג", "כך", "מפרישין", "כהן", "השורף", "את", "הפרה", "ללשכה", "שעל", "פני", "הבירה", "צפונה", "מזרחה", "ואחד", "זה", "ואחד", "זה", "מזין", "עליו", "כל", "שבעה", "מכל", "חטאות", "שהיו", "שם"]
def paragraph7 : List String := ["ואם", "תאמר", "במלואים", "דם", "הכא", "מים", "אמרת", "נכנסו", "מים", "תחת", "דם", "ואומר", "כאשר", "עשה", "ביום", "הזה", "צוה", "ה'", "לעשות", "לכפר", "עליכם", "לעשות", "אלו", "מעשה", "פרה", "לכפר", "אלו", "מעשה", "יוה\"כ"]
def paragraph8 : List String := ["והאי", "בזאת", "מיבעי", "ליה", "לגופיה", "בפר", "בן", "בקר", "לחטאת", "ואיל", "לעולה", "אמרי", "אי", "לקרבן", "לחודיה", "לימא", "קרא", "בזה", "או", "באלה", "מאי", "בזאת", "שמעת", "מינה", "תרתי"]
def paragraph9 : List String := ["מאי", "ואומר", "וכי", "תימא", "יוה\"כ", "קמא", "הוא", "דבעי", "פרישה", "כדאשכחן", "במלואים", "אבל", "ביוה\"כ", "דעלמא", "לא", "אי", "נמי", "כ\"ג", "קמא", "הוא", "דבעי", "פרישה", "אבל", "כ\"ג", "בעלמא", "לא", "ת\"ש", "כאשר", "עשה", "וכו'"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev days (firstDayOnly firstPriestOnly firstDay firstPriest : Bool) : Nat := if (!firstDayOnly || firstDay) && (!firstPriestOnly || firstPriest) then 7 else 0

theorem textualCase  :
    ((words.drop 2).take 7 = ["שבעת", "ימים", "קודם", "יוה\"כ", "מפרישין", "כהן", "גדול"] ∧
     (words.drop 27).take 8 = ["ואחד", "זה", "ואחד", "זה", "מזין", "עליו", "כל", "שבעה"]) ∧
    (days false false false false = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d p : Bool) :
    ((words.drop 97).take 5 = ["יוה\"כ", "קמא", "הוא", "דבעי", "פרישה"] ∧
     (words.drop 110).take 5 = ["כ\"ג", "קמא", "הוא", "דבעי", "פרישה"] ∧
     (words.drop 119).take 4 = ["ת\"ש", "כאשר", "עשה", "וכו'"]) ∧
    (days true false d p ≠ days false true d p ↔ d ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.TheFirstPriestAndTheFirstDay
