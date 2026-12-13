import VerifiedTalmud.Catalog
/-! 35b:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.CornersAnalogy
open Catalog

def words : List String := ["אמר", "אביי", "להשחתה", "לא", "מצית", "אמרת", "דיליף", "פאת", "פאת", "מבני", "אהרן", "מה", "להלן", "נשים", "פטורות", "אף", "כאן", "נשים", "פטורות"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  if p = «aaron» then atWords ["אהרן"] else
  []

theorem wordPair :
    witness «abaye» = [1] ∧
    witness «aaron» = [10] ∧
    atWords ["פאת"] = [7, 8] ∧
    atWords ["מבני", "אהרן"] = [9] := by decide

theorem exemption :
    witness «abaye» = [1] ∧
    witness «aaron» = [10] ∧
    atWords ["מה", "להלן", "נשים", "פטורות"] = [11] ∧
    atWords ["אף", "כאן", "נשים", "פטורות"] = [15] := by decide

end Talmud.CornersAnalogy
