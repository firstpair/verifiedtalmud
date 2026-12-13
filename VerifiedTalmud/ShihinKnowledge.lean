import VerifiedTalmud.Catalog
/-! 68a:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ShihinKnowledge
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "שלש", "מאות", "מיני", "שדים", "היו", "בשיחין", "ושידה", "עצמה", "איני", "יודע", "מה", "היא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yochanan-b-napacha» then atWords ["רבי", "יוחנן"] else
  []

theorem premise :
    witness «rabbi-yochanan-b-napacha» = [1] ∧
    atWords ["שלש", "מאות", "מיני", "שדים"] = [3] ∧
    atWords ["היו", "בשיחין"] = [7] := by decide

theorem analysis :
    witness «rabbi-yochanan-b-napacha» = [1] ∧
    atWords ["ושידה", "עצמה"] = [9] ∧
    atWords ["איני", "יודע", "מה", "היא"] = [11] := by decide

end Talmud.ShihinKnowledge
