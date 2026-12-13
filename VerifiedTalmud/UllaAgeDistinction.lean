import VerifiedTalmud.Catalog
/-! 32a:1. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.UllaAgeDistinction
open Catalog

def words : List String := ["וקיימא", "לן", "דאינו", "לוקה", "ומשלם", "אמר", "עולא", "לא", "קשיא", "כאן", "באחותו", "נערה", "כאן", "באחותו", "בוגרת"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «ulla» then atWords ["אמר", "עולא"] else
  []

theorem premise :
    witness «ulla» = [5] ∧
    atWords ["דאינו", "לוקה", "ומשלם"] = [2] ∧
    atWords ["לא", "קשיא"] = [7] := by decide

theorem analysis :
    witness «ulla» = [5] ∧
    atWords ["כאן", "באחותו", "נערה"] = [9] ∧
    atWords ["כאן", "באחותו", "בוגרת"] = [12] := by decide

end Talmud.UllaAgeDistinction
