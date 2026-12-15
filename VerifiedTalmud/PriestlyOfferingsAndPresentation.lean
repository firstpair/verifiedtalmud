import VerifiedTalmud.Catalog
/-! 60a:6–8. Record presentation first and waving second. Restrict the rule to the listed presentation-only class. Remove presentation where no handful is taken and retain the original waving requirement. -/
namespace Talmud.PriestlyOfferingsAndPresentation
open Catalog

def paragraph6 : List String := ["מתני׳", "יש", "טעונות", "הגשה", "ואין", "טעונות", "תנופה", "הגשה", "ותנופה", "תנופה", "ולא", "הגשה", "לא", "תנופה", "ולא", "הגשה"]
def paragraph7 : List String := ["ואלו", "טעונות", "הגשה", "ואין", "טעונות", "תנופה", "מנחת", "הסולת", "והמחבת", "ומרחשת", "והחלות", "והרקיקין", "מנחת", "כהנים", "ומנחת", "כהן", "משיח", "מנחת", "נכרים", "מנחת", "נשים", "ומנחת", "חוטא"]
def paragraph8 : List String := ["רבי", "שמעון", "אומר", "מנחת", "כהנים", "ומנחת", "כהן", "משיח", "אין", "בהן", "הגשה", "לפי", "שאין", "בהן", "קמיצה", "וכל", "שאין", "בהן", "קמיצה", "אין", "בהן", "הגשה:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev rites (shimon handful : Bool) := (!shimon || handful, false)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 39).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 6 = ["יש", "טעונות", "הגשה", "ואין", "טעונות", "תנופה"] ∧
     (words.drop 28).take 5 = ["מנחת", "כהנים", "ומנחת", "כהן", "משיח"]) ∧
    (rites false h = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 39).take 15 = ["רבי", "שמעון", "אומר", "מנחת", "כהנים", "ומנחת", "כהן", "משיח", "אין", "בהן", "הגשה", "לפי", "שאין", "בהן", "קמיצה"] ∧
     (words.drop 54).take 7 = ["וכל", "שאין", "בהן", "קמיצה", "אין", "בהן", "הגשה:"]) ∧
    (rites true h ≠ rites false h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PriestlyOfferingsAndPresentation
