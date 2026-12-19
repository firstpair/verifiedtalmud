import VerifiedTalmud.Catalog
/-! 24b:7–9. The flag says whether forever. Severs. -/
namespace Talmud.SeveringConditionDivorce
open Catalog

def paragraph7 : List String := ["ואידך", "ההוא", "מיבעי", "ליה", "לדבר", "הכורת", "בינו", "לבינה", "כדתניא", "הרי", "זה", "גיטיך", "על", "מנת", "שלא", "תשתי", "יין", "ועל", "מנת", "שלא", "תלכי", "לבית", "אביך", "לעולם", "אין", "זה", "כריתות", "כל", "שלשים", "יום", "הרי", "זה", "כריתות"]
def paragraph8 : List String := ["ואידך", "מכרת", "כריתות", "נפקא", "ואידך", "כרת", "כריתות", "לא", "דרשי:"]
def paragraph9 : List String := ["מתני׳", "העושה", "סוכתו", "בין", "האילנות", "והאילנות", "דפנות", "לה", "כשרה:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev severs5057 (forever : Bool) : Bool := !forever

theorem textualCase  :
    ((words.drop 23).take 4 = ["לעולם", "אין", "זה", "כריתות"]) ∧
    (severs5057 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 6 = ["כל", "שלשים", "יום", "הרי", "זה", "כריתות"]) ∧
    (severs5057 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeveringConditionDivorce
