import VerifiedTalmud.Catalog
/-! 23a:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ReservedEssentials
open Catalog

def words : List String := ["ורב", "יהודה", "אמר", "שמואל", "והוא", "ששייר", "מקום", "התורף", "וכן", "א\"ר", "חגא", "משמיה", "דעולא", "והוא", "ששייר", "מקום", "התורף", "ור\"א", "היא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["ורב", "יהודה"] else
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  if p = «ulla» then atWords ["דעולא"] else
  []

theorem firstReport :
    witness «rav-yehudah-b-yechezkel» = [0] ∧
    witness «shmuel-(amora)» = [3] ∧
    atWords ["ורב", "יהודה", "אמר", "שמואל"] = [0] ∧
    atWords ["והוא", "ששייר", "מקום", "התורף"] = [4, 13] := by decide

theorem secondReport :
    witness «shmuel-(amora)» = [3] ∧
    witness «ulla» = [12] ∧
    atWords ["משמיה", "דעולא"] = [11] ∧
    atWords ["והוא", "ששייר", "מקום", "התורף"] = [4, 13] := by decide

end Talmud.ReservedEssentials
