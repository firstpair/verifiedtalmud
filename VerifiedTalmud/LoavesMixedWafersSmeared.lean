import VerifiedTalmud.Catalog
/-! 75a:7–9. The first flag marks loaves rather than wafers, the second mixing rather than smearing. Loaves require mixing and wafers do not, despite the inference from smearing. Wafers are smeared and loaves are not. Rava adds that otherwise the Torah would somewhere have written smeared loaves and mixed wafers. -/
namespace Talmud.LoavesMixedWafersSmeared
open Catalog

def paragraph7 : List String := ["החלות", "טעונות", "בלילה", "ורקיקין", "משיחה:", "תנו", "רבנן", "חלות", "בלולות", "ולא", "רקיקין", "בלולין", "שיכול", "והלא", "דין", "הוא", "ומה", "חלות", "שאינן", "טעונות", "משיחה", "טעונות", "בלילה", "רקיקין", "שטעונין", "משיחה", "אינו", "דין", "שטעונין", "בלילה", "תלמוד", "לומר", "חלות", "בלולות", "ולא", "רקיקין", "בלולין"]
def paragraph8 : List String := ["רקיקין", "משוחין", "ולא", "חלות", "משוחות", "שיכול", "והלא", "דין", "הוא", "ומה", "רקיקין", "שאינן", "טעונין", "בלילה", "טעונין", "משיחה", "חלות", "שטעונות", "בלילה", "אינו", "דין", "שטעונות", "משיחה", "תלמוד", "לומר", "רקיקין", "משוחים", "ולא", "חלות", "משוחות"]
def paragraph9 : List String := ["מאי", "תלמודא", "אמר", "רבא", "לא", "לישתמיט", "ולכתוב", "חלות", "משוחות", "ורקיקין", "בלולין:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev required (loaf mixing : Bool) := loaf == mixing

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 69).take 4 = ["אמר", "רבא", "לא", "לישתמיט"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 5 = ["חלות", "בלולות", "ולא", "רקיקין", "בלולין"]) ∧
    (required true true = true ∧ required false true = false ∧ required l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 37).take 5 = ["רקיקין", "משוחין", "ולא", "חלות", "משוחות"]) ∧
    (required false false = true ∧ required true false = false ∧ required l false = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LoavesMixedWafersSmeared
