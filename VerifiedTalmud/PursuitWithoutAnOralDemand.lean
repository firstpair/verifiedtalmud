import VerifiedTalmud.Catalog
/-! 32a:1–7. Compare the rejected inference with the direct demand requirement. Fix denial and all other conditions. Compare the broader deposit ground with a literal speech requirement. -/
namespace Talmud.PursuitWithoutAnOralDemand
open Catalog

def paragraph1 : List String := ["עד", "שישמעו", "מפי", "התובע"]
def paragraph2 : List String := ["רץ", "אחריהן", "איצטריכא", "ליה", "סלקא", "דעתך", "אמינא", "כיון", "דרץ", "אחריהן", "כמאן", "דאמר", "להו", "דמי", "קמ\"ל"]
def paragraph3 : List String := ["והא", "נמי", "תנינא", "שבועת", "העדות", "כיצד", "אמר", "לעדים", "בואו", "והעידוני", "שבועה", "כו'", "אמר", "אין", "לא", "אמר", "לא"]
def paragraph4 : List String := ["אמר", "לאו", "דוקא"]
def paragraph5 : List String := ["דאי", "לא", "תימא", "הכי", "גבי", "פקדון", "דקתני", "שבועת", "הפקדון", "כיצד", "אמר", "לו", "תן", "לי", "פקדון", "שיש", "לי", "בידך", "ה\"נ", "אמר", "אין", "לא", "אמר", "לא", "הא", "(ויקרא", "ה,", "כא)", "וכחש", "בעמיתו", "כל", "דהו"]
def paragraph6 : List String := ["אלא", "אמר", "לאו", "דוקא", "הכא", "נמי", "לאו", "דוקא"]
def paragraph7 : List String := ["האי", "מאי", "אי", "אמרת", "בשלמא", "אמר", "דהכא", "דוקא", "תנא", "התם", "אטו", "הכא", "אלא", "אי", "אמרת", "לא", "אמר", "דהתם", "דוקא", "ולא", "אמר", "דהכא", "דוקא", "אמר", "אמר", "למה", "לי", "למיתנייה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev requestEvidence (speech pursuit allowInference : Bool) := speech || (pursuit && allowInference)
abbrev denialGround (denied speech requiredDemand : Bool) := denied && (speech || !requiredDemand)

theorem textualCase (s p : Bool) :
    ((words.drop 0).take 4 = ["עד", "שישמעו", "מפי", "התובע"] ∧
     (words.drop 11).take 8 = ["כיון", "דרץ", "אחריהן", "כמאן", "דאמר", "להו", "דמי", "קמ\"ל"]) ∧
    (requestEvidence s p true ≠ requestEvidence s p false ↔ s = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (s : Bool) :
    ((words.drop 36).take 3 = ["אמר", "לאו", "דוקא"] ∧
     (words.drop 67).take 4 = ["וכחש", "בעמיתו", "כל", "דהו"]) ∧
    (denialGround true s false ≠ denialGround true s true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PursuitWithoutAnOralDemand
