import VerifiedTalmud.Catalog
/-! 119b:5–11. Local custom can grant them to the comber. Making a filled cushion is a separate route through transformation. Cuttings and detached pieces belong to the owner. Material washed away in water belongs to the tanner. -/
namespace Talmud.OwnershipOfTextileAndLeatherRemnants
open Catalog

def paragraph5 : List String := ["ומשויהו", "לארכו", "אבל", "לא", "לרחבו", "והתניא", "איפכא", "לא", "קשיא", "הא", "בגלימא", "הא", "בהמיוני"]
def paragraph6 : List String := ["ת\"ר", "אין", "לוקחין", "מן", "הסורק", "מוכין", "מפני", "שאינו", "שלו", "ובמקום", "שנהגו", "להיות", "שלו", "לוקחין", "ובכל", "מקום", "לוקחין", "מהן", "כר", "מלא", "מוכין", "וכסת", "מלאה", "מוכין", "מאי", "טעמא", "קננהו", "בשינוי"]
def paragraph7 : List String := ["ת\"ר", "אין", "לוקחין", "מגרדי", "לא", "אירין", "ולא", "נירין", "ולא", "פונקלין", "ולא", "שיורי", "פקיעות"]
def paragraph8 : List String := ["אבל", "לוקחין", "מהן", "בגד", "מנומר", "ערב", "ושתי", "טווי", "ואריג"]
def paragraph9 : List String := ["אמרי", "השתא", "טווי", "שקלי", "ארוג", "מבעיא", "מאי", "אריג", "תיכי"]
def paragraph10 : List String := ["ת\"ר", "אין", "לוקחין", "מן", "הצבע", "לא", "אותות", "ולא", "דוגמות", "ולא", "תלושים", "של", "צמר", "אבל", "לוקחין", "מהן", "בגד", "צבוע", "טווי", "בגדים", "השתא", "טווי", "שקיל", "בגדים", "מיבעיא", "מאי", "בגדים", "נמטי"]
def paragraph11 : List String := ["ת\"ר", "הנותן", "עורות", "לעבדן", "הקיצועין", "והתלושין", "הרי", "אלו", "של", "בעל", "הבית", "והעולה", "ומשטף", "במים", "הרי", "אלו", "שלו:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev buy236 (custom changed : Bool) := custom || changed
abbrev tanner236 (washedAway : Bool) := if washedAway then "tanner" else "owner"

theorem textualCase (c t : Bool) :
    ((words.drop 14).take 8 = ["אין", "לוקחין", "מן", "הסורק", "מוכין", "מפני", "שאינו", "שלו"] ∧
     (words.drop 22).take 5 = ["ובמקום", "שנהגו", "להיות", "שלו", "לוקחין"] ∧
     (words.drop 39).take 2 = ["קננהו", "בשינוי"]) ∧
    (buy236 c t = false ↔ c = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem consequence  :
    ((words.drop 104).take 13 = ["הקיצועין", "והתלושין", "הרי", "אלו", "של", "בעל", "הבית", "והעולה", "ומשטף", "במים", "הרי", "אלו", "שלו:"]) ∧
    (tanner236 false = "owner" ∧ tanner236 true = "tanner") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OwnershipOfTextileAndLeatherRemnants
