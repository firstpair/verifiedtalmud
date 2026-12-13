import VerifiedTalmud.Catalog
/-! 67a:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.JosephWithinCamp
open Catalog

def words : List String := ["ולא", "טמא", "מת", "בלבד", "אמרו", "אלא", "אפילו", "מת", "עצמו", "שנאמר", "(שמות", "יג,", "יט)", "ויקח", "משה", "את", "עצמות", "יוסף", "עמו", "עמו", "במחיצתו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «moses» then atWords ["משה"] else
  if p = «joseph» then atWords ["יוסף"] else
  []

theorem evidence :
    witness «moses» = [14] ∧
    witness «joseph» = [17] ∧
    atWords ["טמא", "מת"] = [1] ∧
    atWords ["אפילו", "מת", "עצמו"] = [6] ∧
    atWords ["ויקח", "משה", "את", "עצמות", "יוסף"] = [13] := by decide

theorem boundary :
    witness «moses» = [14] ∧
    witness «joseph» = [17] ∧
    atWords ["עמו"] = [18, 19] ∧
    atWords ["עמו", "במחיצתו"] = [19] := by decide

end Talmud.JosephWithinCamp
