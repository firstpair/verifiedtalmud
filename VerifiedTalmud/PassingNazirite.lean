import VerifiedTalmud.Catalog
/-! 2b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.PassingNazirite
open Catalog

def words : List String := ["האומר", "אהא", "הרי", "זה", "נזיר:", "דלמא", "אהא", "בתענית", "קאמר", "אמר", "שמואל", "כגון", "שהיה", "נזיר", "עובר", "לפניו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  []

theorem ambiguity :
    witness «shmuel-(amora)» = [10] ∧
    atWords ["אהא"] = [1, 6] ∧
    atWords ["אהא", "בתענית"] = [6] := by decide

theorem contextGiven :
    witness «shmuel-(amora)» = [10] ∧
    atWords ["אמר", "שמואל"] = [9] ∧
    atWords ["שהיה", "נזיר", "עובר", "לפניו"] = [12] := by decide

end Talmud.PassingNazirite
