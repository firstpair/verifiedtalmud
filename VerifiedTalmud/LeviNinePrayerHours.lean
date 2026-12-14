import VerifiedTalmud.Catalog
/-! 32b:21–24. Use one hour before, one for prayer and one after. The stated total determines the number of sessions uniquely. Conversely, fixing three identical sessions with the two waiting hours leaves one hour of prayer per session. -/
namespace Talmud.LeviNinePrayerHours
open Catalog

def paragraph21 : List String := ["מנא", "הני", "מילי", "א\"ר", "יהושע", "ב\"ל", "אמר", "קרא", "(תהלים", "פד,", "ה)", "אשרי", "יושבי", "ביתך"]
def paragraph22 : List String := ["ואמר", "ר'", "יהושע", "ב\"ל", "המתפלל", "צריך", "לשהות", "שעה", "אחת", "אחר", "תפלתו", "שנא'", "(תהלים", "קמ,", "יד)", "אך", "צדיקים", "יודו", "לשמך", "ישבו", "ישרים", "את", "פניך"]
def paragraph23 : List String := ["תניא", "נמי", "הכי", "המתפלל", "צריך", "שישהא", "שעה", "אחת", "קודם", "תפלתו", "ושעה", "אחת", "אחר", "תפלתו", "קודם", "תפלתו", "מנין", "שנא'", "אשרי", "יושבי", "ביתך", "לאחר", "תפלתו", "מנין", "דכתיב", "אך", "צדיקים", "יודו", "לשמך", "ישבו", "ישרים", "את", "פניך"]
def paragraph24 : List String := ["תנו", "רבנן", "חסידים", "הראשונים", "היו", "שוהין", "שעה", "אחת", "ומתפללין", "שעה", "אחת", "וחוזרין", "ושוהין", "שעה", "אחת", "וכי", "מאחר", "ששוהין", "תשע", "שעות", "ביום", "בתפלה", "תורתן", "היאך", "משתמרת", "ומלאכתן", "היאך", "נעשית"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
def hours (sessions duration : Nat) := sessions * (1 + duration + 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 4).take 1 = ["יהושע"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 16).take 9 = ["יהושע", "ב\"ל", "המתפלל", "צריך", "לשהות", "שעה", "אחת", "אחר", "תפלתו"] ∧
     (words.drop 75).take 10 = ["שוהין", "שעה", "אחת", "ומתפללין", "שעה", "אחת", "וחוזרין", "ושוהין", "שעה", "אחת"]) ∧
    (hours n 1 = 9 ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold hours
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 43).take 8 = ["שעה", "אחת", "קודם", "תפלתו", "ושעה", "אחת", "אחר", "תפלתו"] ∧
     (words.drop 88).take 4 = ["תשע", "שעות", "ביום", "בתפלה"]) ∧
    (hours 3 d = 9 ↔ d = 1) := by
  refine ⟨by decide, ?_⟩
  unfold hours
  omega

end Talmud.LeviNinePrayerHours
