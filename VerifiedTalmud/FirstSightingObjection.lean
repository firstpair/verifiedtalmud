import VerifiedTalmud.Catalog
/-! 67b:1. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.FirstSightingObjection
open Catalog

def words : List String := ["כי", "האי", "גוונא", "זב", "נמי", "טמויי", "מטמי", "באונס", "כדרב", "הונא", "דאמר", "רב", "הונא", "ראיה", "ראשונה", "של", "זב", "מטמאה", "באונס"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-huna» then atWords ["דאמר", "רב", "הונא"] else
  []

theorem premise :
    witness «rav-huna» = [10] ∧
    atWords ["ראיה", "ראשונה", "של", "זב"] = [13] ∧
    atWords ["מטמאה", "באונס"] = [17] := by decide

theorem analysis :
    witness «rav-huna» = [10] ∧
    atWords ["כי", "האי", "גוונא", "זב", "נמי", "טמויי", "מטמי", "באונס"] = [0] ∧
    atWords ["כדרב", "הונא"] = [8] := by decide

end Talmud.FirstSightingObjection
