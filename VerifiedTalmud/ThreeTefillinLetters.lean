import VerifiedTalmud.Catalog
/-! 62a:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ThreeTefillinLetters
open Catalog

def words : List String := ["התם", "משום", "שי\"ן", "דאמר", "אביי", "שי\"ן", "של", "תפילין", "הלכה", "למשה", "מסיני", "ואמר", "אביי", "ד'", "של", "תפילין", "הלכה", "למשה", "מסיני", "ואמר", "אביי", "יו\"ד", "של", "תפילין", "הלכה", "למשה", "מסיני:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  if p = «moses» then atWords ["למשה"] else
  []

theorem sequence :
    witness «abaye» = [4, 12, 20] ∧
    witness «moses» = [9, 17, 25] ∧
    atWords ["אביי"] = [4, 12, 20] ∧
    atWords ["הלכה", "למשה"] = [8, 16, 24] := by decide

theorem letters :
    witness «abaye» = [4, 12, 20] ∧
    witness «moses» = [9, 17, 25] ∧
    atWords ["שי\"ן", "של", "תפילין"] = [5] ∧
    atWords ["ד'", "של", "תפילין"] = [13] ∧
    atWords ["יו\"ד", "של", "תפילין"] = [21] := by decide

end Talmud.ThreeTefillinLetters
