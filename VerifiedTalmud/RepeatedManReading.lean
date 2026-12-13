import VerifiedTalmud.Catalog
/-! 71a:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.RepeatedManReading
open Catalog

def words : List String := ["אמר", "מר", "ר\"ע", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(ויקרא", "כב,", "ד)", "איש", "איש", "לרבות", "את", "הערל", "ואימא", "לרבות", "את", "האונן", "א\"ר", "יוסי", "בר'", "חנינא", "אמר", "קרא", "(ויקרא", "כב,", "י)", "וכל", "זר", "זרות", "אמרתי", "לך", "ולא", "אנינות"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-akiva» then atWords ["ר\"ע"] else
  if p = «rabbi-yose-b-chanina» then atWords ["יוסי", "בר'", "חנינא"] else
  []

theorem premise :
    witness «rabbi-akiva» = [2] ∧
    atWords ["איש", "איש", "לרבות", "את", "הערל"] = [12] ∧
    atWords ["ואימא", "לרבות", "את", "האונן"] = [17] := by decide

theorem analysis :
    witness «rabbi-yose-b-chanina» = [22] ∧
    atWords ["וכל", "זר"] = [30] ∧
    atWords ["זרות", "אמרתי", "לך", "ולא", "אנינות"] = [32] := by decide

end Talmud.RepeatedManReading
