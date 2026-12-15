import VerifiedTalmud.Catalog
/-! 50b:6–9. Read the four coins as four classes of payment. Keep the preceding discussions of occupations separate. The three reasons concern apparent Sabbath wages, inability to waive a loss and reliance on an exceptional event. Limit the comparison to this paragraph. -/
namespace Talmud.FourPaymentsAndThreeExplanations
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "המצפה", "לשכר", "אשתו", "וריחים", "אינו", "רואה", "סימן", "ברכה", "לעולם", "שכר", "אשתו", "מתקולתא", "ריחייא", "אגרתא", "אבל", "עבדה", "ומזבנה", "אישתבוחי", "משתבח", "בה", "קרא", "דכתיב", "(משלי", "לא,", "כד)", "סדין", "עשתה", "ותמכור:"]
def paragraph7 : List String := ["ת\"ר", "המשתכר", "בקנים", "ובקנקנים", "אינו", "רואה", "סימן", "ברכה", "לעולם", "מאי", "טעמא", "כיון", "דנפיש", "אפחזייהו", "שלטא", "בהו", "עינא:", "תנו", "רבנן", "תגרי", "סימטא", "ומגדלי", "בהמה", "דקה", "וקוצצי", "אילנות", "טובות", "ונותנין", "עיניהן", "בחלק", "יפה", "אינו", "רואה", "סימן", "ברכה", "לעולם", "מאי", "טעמא", "דתהו", "ביה", "אינשי:"]
def paragraph8 : List String := ["ת\"ר", "ד'", "פרוטות", "אין", "בהן", "סימן", "ברכה", "לעולם", "שכר", "כותבין", "ושכר", "מתורגמנין", "ושכר", "יתומים", "ומעות", "הבאות", "ממדינת", "הים"]
def paragraph9 : List String := ["בשלמא", "שכר", "מתורגמנין", "משום", "דמיחזי", "כשכר", "שבת", "ומעות", "יתומים", "נמי", "לאו", "בני", "מחילה", "נינהו", "מעות", "הבאות", "ממדינת", "הים", "משום", "דלאו", "כל", "יומא", "מתרחיש", "ניסא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
inductive Payment where | scribe | interpreter | orphanFunds | overseas deriving DecidableEq
open Payment
abbrev listed := [scribe,interpreter,orphanFunds,overseas]
abbrev explained := [interpreter,orphanFunds,overseas]

theorem textualCase  :
    ((words.drop 72).take 7 = ["ד'", "פרוטות", "אין", "בהן", "סימן", "ברכה", "לעולם"] ∧
     (words.drop 79).take 10 = ["שכר", "כותבין", "ושכר", "מתורגמנין", "ושכר", "יתומים", "ומעות", "הבאות", "ממדינת", "הים"]) ∧
    (listed.length = 4 ∧ listed.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Payment) :
    ((words.drop 92).take 4 = ["משום", "דמיחזי", "כשכר", "שבת"] ∧
     (words.drop 99).take 4 = ["לאו", "בני", "מחילה", "נינהו"] ∧
     (words.drop 107).take 6 = ["משום", "דלאו", "כל", "יומא", "מתרחיש", "ניסא"]) ∧
    ((p ∈ listed ∧ p ∉ explained) ↔ p = scribe) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FourPaymentsAndThreeExplanations
