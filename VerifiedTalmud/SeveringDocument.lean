import VerifiedTalmud.Catalog
/-! 21b:6–7. A true flag marks a written document; anything else is the false case. A true flag marks a condition binding her forever; a limit of thirty days is the false case. -/
namespace Talmud.SeveringDocument
open Catalog

def paragraph6 : List String := ["ואידך", "נפקא", "ליה", "(דברים", "כד,", "א)", "מספר", "כריתות", "ספר", "כורתה", "ואין", "דבר", "אחר", "כורתה"]
def paragraph7 : List String := ["ואידך", "מיבעי", "ליה", "דבר", "הכורת", "בינו", "לבינה", "כדתניא", "הרי", "זה", "גיטיך", "על", "מנת", "שלא", "תשתי", "יין", "על", "מנת", "שלא", "תלכי", "לבית", "אביך", "לעולם", "אין", "זה", "כריתות", "עד", "שלשים", "יום", "הרי", "זה", "כריתות"]

def words : List String := paragraph6 ++ paragraph7
abbrev severs (written : Bool) := written
abbrev severance (forever : Bool) := !forever

theorem textualCase (w : Bool) :
    ((words.drop 8).take 6 = ["ספר", "כורתה", "ואין", "דבר", "אחר", "כורתה"]) ∧
    (severs w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f : Bool) :
    ((words.drop 40).take 6 = ["עד", "שלשים", "יום", "הרי", "זה", "כריתות"]) ∧
    (severance f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SeveringDocument
