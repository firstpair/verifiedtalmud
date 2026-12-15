import VerifiedTalmud.Catalog
/-! 36a:5–7. The rejected reading combines occurrences into one liability. The adopted reading counts each separately. The concluding analogy extends separate counting to the second population. Each further occurrence adds one. -/
namespace Talmud.EachOccurrenceAndTheSharedTerm
open Catalog

def paragraph5 : List String := ["השתא", "נמי", "נימא", "הפסיק", "הענין", "ואי", "משום", "ג\"ש", "מיבעי", "ליה", "לכדתניא", "לא", "יקרחו", "יכול", "אפילו", "קרח", "ארבע", "וחמש", "קרחות", "לא", "יהא", "חייב", "אלא", "אחת", "ת\"ל", "קרחה", "לחייב", "על", "כל", "אחת", "ואחת"]
def paragraph6 : List String := ["בראשם", "מה", "ת\"ל", "לפי", "שנאמר", "(דברים", "יד,", "א)", "לא", "תתגודדו", "ולא", "תשימו", "קרחה", "בין", "עיניכם", "למת", "יכול", "לא", "יהא", "חייב", "אלא", "על", "בין", "העינים", "מנין", "לרבות", "כל", "הראש", "תלמוד", "לומר", "בראשם", "לחייב", "על", "הראש", "כבין", "העינים"]
def paragraph7 : List String := ["ואין", "לי", "אלא", "כהנים", "שריבה", "בהם", "הכתוב", "מצות", "יתירות", "ישראל", "מנלן", "נאמר", "כאן", "קרחה", "ונאמר", "להלן", "קרחה", "מה", "כאן", "חייב", "על", "כל", "קרחה", "וקרחה", "וחייב", "על", "הראש", "כבין", "העינים", "אף", "להלן", "חייב", "על", "כל", "קרחה", "וקרחה", "וחייב", "על", "הראש", "כבין", "העינים"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev countCases (perOccurrence : Bool) (n : Nat) := if perOccurrence then n else min n 1

theorem textualCase  :
    ((words.drop 16).take 8 = ["ארבע", "וחמש", "קרחות", "לא", "יהא", "חייב", "אלא", "אחת"] ∧
     (words.drop 26).take 5 = ["לחייב", "על", "כל", "אחת", "ואחת"]) ∧
    (countCases false 4 = countCases false 5 ∧ countCases true 4 = 4 ∧ countCases true 5 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 78).take 6 = ["נאמר", "כאן", "קרחה", "ונאמר", "להלן", "קרחה"] ∧
     (words.drop 96).take 7 = ["אף", "להלן", "חייב", "על", "כל", "קרחה", "וקרחה"]) ∧
    (countCases true (n+1) = countCases true n + 1) := by
  refine ⟨by decide, ?_⟩
  simp [countCases]

end Talmud.EachOccurrenceAndTheSharedTerm
