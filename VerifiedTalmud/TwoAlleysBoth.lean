import VerifiedTalmud.Catalog
/-! 49a:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoAlleysBoth
open Catalog

def words : List String := ["ואזדא", "שמואל", "לטעמיה", "דאמר", "שמואל", "חצר", "שבין", "שני", "מבואות", "עירבה", "עם", "שניהם", "אסורה", "עם", "שניהם"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  []

theorem setting :
    witness «shmuel-(amora)» = [1, 4] ∧
    atWords ["שמואל"] = [1, 4] ∧
    atWords ["חצר", "שבין", "שני", "מבואות"] = [5] := by decide

theorem result :
    witness «shmuel-(amora)» = [1, 4] ∧
    atWords ["עם", "שניהם"] = [10, 13] ∧
    atWords ["עירבה", "עם", "שניהם"] = [9] ∧
    atWords ["אסורה", "עם", "שניהם"] = [12] := by decide

end Talmud.TwoAlleysBoth
