import VerifiedTalmud.Catalog
/-! 91b:7–9. Compare readings of the source offered in this dispute. A missing inference does not establish permission. Both readings accept the cited fatal case. Leave the identification of the disputant unsettled. -/
namespace Talmud.ScopeOfTheBloodVerse
open Catalog

def paragraph7 : List String := ["אלא", "תנאי", "היא", "דאיכא", "למ\"ד", "אין", "אדם", "רשאי", "לחבל", "בעצמו", "ואיכא", "מ\"ד", "אדם", "רשאי", "לחבל", "בעצמו"]
def paragraph8 : List String := ["מאן", "תנא", "דשמעת", "ליה", "דאמר", "אין", "אדם", "רשאי", "לחבל", "בעצמו", "אילימא", "האי", "תנא", "הוא", "דתניא", "(בראשית", "ט,", "ה)", "ואך", "את", "דמכם", "לנפשותיכם", "אדרש", "ר'", "אלעזר", "אומר", "מיד", "נפשותיכם", "אדרש", "את", "דמכם"]
def paragraph9 : List String := ["ודלמא", "קטלא", "שאני"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev coveredByVerse (fatal broader : Bool) := fatal || broader

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 40).take 1 = ["אלעזר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 3).take 13 = ["דאיכא", "למ\"ד", "אין", "אדם", "רשאי", "לחבל", "בעצמו", "ואיכא", "מ\"ד", "אדם", "רשאי", "לחבל", "בעצמו"]) ∧
    (coveredByVerse f false ≠ coveredByVerse f true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 42).take 5 = ["מיד", "נפשותיכם", "אדרש", "את", "דמכם"] ∧
     (words.drop 47).take 3 = ["ודלמא", "קטלא", "שאני"]) ∧
    (coveredByVerse true b = true ∧ coveredByVerse false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ScopeOfTheBloodVerse
