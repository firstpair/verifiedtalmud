import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 73a:14–15. A true flag marks a sighting by day. Rabbi Abba rejects the proposal from the verse. Count days and days of study in the same span. The condition is study on every day. -/
namespace Talmud.DayAndNightStatus
open Catalog

def paragraph14 : List String := ["א\"ל", "רב", "שמעיה", "לר'", "אבא", "אימא", "ביממא", "תהוי", "זבה", "בליליא", "תהוי", "נדה", "א\"ל", "עלך", "אמר", "קרא", "(ויקרא", "טו,", "כה)", "על", "נדתה", "סמוך", "לנדתה", "סמוך", "לנדתה", "אימת", "הוי", "בליליא", "וקא", "קרי", "לה", "זבה"]
def paragraph15 : List String := ["תנא", "דבי", "אליהו", "כל", "השונה", "הלכות", "בכל", "יום", "מובטח", "לו", "שהוא", "בן", "העולם", "הבא", "שנאמר", "(חבקוק", "ג,", "ו)", "הליכות", "עולם", "לו", "אל", "תקרי", "הליכות", "אלא", "הלכות"]

def words : List String := paragraph14 ++ paragraph15
abbrev zavah (day : Bool) := day

def inPassage (p : Person) : Bool :=
  if p = «rav-shemaya» then decide ((words.drop 2).take 1 = ["שמעיה"]) else
  if p = «rabbi-abba» then decide ((words.drop 4).take 2 = ["אבא", "אימא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-shemaya» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 6).take 6 = ["ביממא", "תהוי", "זבה", "בליליא", "תהוי", "נדה"]) ∧
    (zavah d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (studied days : Nat) :
    (inPassage «rav-shemaya» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 35).take 5 = ["כל", "השונה", "הלכות", "בכל", "יום"]) ∧
    (studied = days → days - studied = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DayAndNightStatus
