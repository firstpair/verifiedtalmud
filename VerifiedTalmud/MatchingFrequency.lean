import VerifiedTalmud.Catalog
/-! 47b:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.MatchingFrequency
open Catalog

def words : List String := ["אמר", "אביי", "תיקנו", "מצוי", "למצוי", "ושאינו", "מצוי", "לשאינו", "מצוי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  []

theorem usual :
    witness «abaye» = [1] ∧
    atWords ["תיקנו", "מצוי", "למצוי"] = [2] ∧
    atWords ["מצוי"] = [3, 6, 8] := by decide

theorem unusual :
    witness «abaye» = [1] ∧
    atWords ["ושאינו", "מצוי"] = [5] ∧
    atWords ["לשאינו", "מצוי"] = [7] := by decide

end Talmud.MatchingFrequency
