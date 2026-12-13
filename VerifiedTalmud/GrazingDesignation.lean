import VerifiedTalmud.Catalog
/-! 25b:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.GrazingDesignation
open Catalog

def words : List String := ["הכי", "נמי", "וכי", "אתא", "קרא", "לדרב", "דאמר", "רב", "הונא", "אמר", "רב", "אשם", "שניתק", "לרעייה", "ושחטו", "לשם", "עולה", "כשר"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-huna» then atWords ["רב", "הונא"] else
  if p = «rav» then atWords ["אמר", "רב", "אשם"] else
  []

theorem prior :
    witness «rav-huna» = [7] ∧
    witness «rav» = [9] ∧
    atWords ["רב", "הונא", "אמר", "רב"] = [7] ∧
    atWords ["אשם", "שניתק", "לרעייה"] = [11] := by decide

theorem outcome :
    witness «rav-huna» = [7] ∧
    witness «rav» = [9] ∧
    atWords ["שניתק", "לרעייה"] = [12] ∧
    atWords ["ושחטו", "לשם", "עולה", "כשר"] = [14] := by decide

end Talmud.GrazingDesignation
