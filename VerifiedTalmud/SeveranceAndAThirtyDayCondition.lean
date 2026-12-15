import VerifiedTalmud.Catalog
/-! 15b:7–9. Use false for the perpetual restrictions and true for the thirty-day versions. Compare only these examples. Compare Rabbi Yosei HaGelili’s use of the expanded word with the Rabbis’ use of the phrase. Pair each basis with the common severance test. -/
namespace Talmud.SeveranceAndAThirtyDayCondition
open Catalog

def paragraph7 : List String := ["ורבנן", "האי", "ספר", "כריתות", "מיבעי", "ליה", "לדבר", "הכורת", "בינו", "לבינה", "לכדתניא", "הרי", "זה", "גיטך", "על", "מנת", "שלא", "תשתי", "יין", "על", "מנת", "שלא", "תלכי", "לבית", "אביך", "לעולם", "אין", "זה", "כריתות", "כל", "שלשים", "יום", "הרי", "זה", "כריתות"]
def paragraph8 : List String := ["ורבי", "יוסי", "הגלילי", "נפקא", "ליה", "מכרת", "כריתות"]
def paragraph9 : List String := ["ורבנן", "כרת", "כריתות", "לא", "דרשי:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev severance (finite : Bool) := finite
abbrev explanation (galilean : Bool) := if galilean then "מכרת כריתות" else "ספר כריתות"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 35).take 3 = ["ורבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 25).take 10 = ["לעולם", "אין", "זה", "כריתות", "כל", "שלשים", "יום", "הרי", "זה", "כריתות"]) ∧
    (severance false = false ∧ severance true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 35).take 7 = ["ורבי", "יוסי", "הגלילי", "נפקא", "ליה", "מכרת", "כריתות"] ∧
     (words.drop 42).take 5 = ["ורבנן", "כרת", "כריתות", "לא", "דרשי:"]) ∧
    ((explanation true, severance d) ≠ (explanation false, severance d) ∧ (explanation true, severance d).2 = (explanation false, severance d).2) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SeveranceAndAThirtyDayCondition
