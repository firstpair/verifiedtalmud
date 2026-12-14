import VerifiedTalmud.Catalog
/-! 24b:12–13. The flags mark use before and after the blow; use that remains means no loss of a limb. One might think a weak eye counts for nothing; the rule is that if it was usable before and is lost now, he goes free. -/
namespace Talmud.WeakenedEyeOfTheSlave
open Catalog

def paragraph12 : List String := ["ת\"ר", "הכהו", "על", "עינו", "וכהתה", "על", "שינו", "ונדדה", "אם", "יכול", "להשתמש", "בהן", "עכשיו", "אין", "עבד", "יוצא", "בהן", "לחירות", "ואם", "לאו", "עבד", "יוצא", "בהן", "לחירות", "תניא", "אידך", "הרי", "שהיתה", "עינו", "כהויה", "וסמאה", "שינו", "נדודה", "והפילה", "אם", "יכול", "להשתמש", "בהן", "כבר", "עבד", "יוצא", "בהן", "לחירות", "ואם", "לאו", "אין", "עבד", "יוצא", "בהן", "לחירות"]
def paragraph13 : List String := ["וצריכא", "דאי", "אשמועינן", "הך", "קמייתא", "משום", "דמעיקרא", "נהורא", "בריא", "והשתא", "נהורא", "כחישא", "אבל", "הכא", "דמעיקרא", "נמי", "נהורא", "כחישא", "אימא", "לא"]

def words : List String := paragraph12 ++ paragraph13
abbrev freedByInjury (usableBefore usableNow : Bool) := usableBefore && !usableNow

theorem textualCase (b : Bool) :
    ((words.drop 8).take 10 = ["אם", "יכול", "להשתמש", "בהן", "עכשיו", "אין", "עבד", "יוצא", "בהן", "לחירות"]) ∧
    (freedByInjury b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (u : Bool) :
    ((words.drop 64).take 6 = ["דמעיקרא", "נמי", "נהורא", "כחישא", "אימא", "לא"]) ∧
    (freedByInjury u false = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.WeakenedEyeOfTheSlave
