import VerifiedTalmud.Catalog
/-! 18b:2–3. The first flag says there is peace, the second that there is persecution. With peace they are days of joy; with persecution they are fasts; with neither, fasting is optional. The first flag says calamities were multiplied on that day, the second that there is peace. Because the calamities multiplied, the fast holds whenever there is no peace. -/
namespace Talmud.FastDaysInTimesOfPeace
open Catalog

def paragraph2 : List String := ["אמר", "רב", "פפא", "הכי", "קאמר", "בזמן", "שיש", "שלום", "יהיו", "לששון", "ולשמחה", "יש", "גזרת", "המלכות", "צום", "אין", "גזרת", "המלכות", "ואין", "שלום", "רצו", "מתענין", "רצו", "אין", "מתענין"]
def paragraph3 : List String := ["אי", "הכי", "ט\"ב", "נמי", "אמר", "רב", "פפא", "שאני", "ט'", "באב", "הואיל", "והוכפלו", "בו", "צרות", "דאמר", "מר", "בט'", "באב", "חרב", "הבית", "בראשונה", "ובשניה", "ונלכדה", "ביתר", "ונחרשה", "העיר"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustFast (peace persecution : Bool) := !peace && persecution
abbrev ninthOfAvFast (troublesMultiplied peace : Bool) := troublesMultiplied && !peace

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 5 = ["אמר", "רב", "פפא", "הכי", "קאמר"]) else
  false

theorem textualCase (p g : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 11).take 4 = ["יש", "גזרת", "המלכות", "צום"]) ∧
    (mustFast p g = true ↔ p = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

theorem consequence (m p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 32).take 7 = ["שאני", "ט'", "באב", "הואיל", "והוכפלו", "בו", "צרות"]) ∧
    (ninthOfAvFast m p = true ↔ m = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.FastDaysInTimesOfPeace
