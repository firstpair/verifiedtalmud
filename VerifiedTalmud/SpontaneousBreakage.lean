import VerifiedTalmud.Catalog
/-! 41b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SpontaneousBreakage
open Catalog

def words : List String := ["אתמר", "עבודת", "כוכבים", "שנשתברה", "מאיליה", "רבי", "יוחנן", "אמר", "אסורה", "רשב\"ל", "אמר", "מותרת"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yochanan-b-napacha» then atWords ["רבי", "יוחנן"] else
  if p = «rabbi-shimon-b-lakish» then atWords ["רשב\"ל"] else
  []

theorem circumstance :
    witness «rabbi-yochanan-b-napacha» = [5] ∧
    witness «rabbi-shimon-b-lakish» = [9] ∧
    atWords ["עבודת", "כוכבים"] = [1] ∧
    atWords ["שנשתברה", "מאיליה"] = [3] ∧
    atWords ["אמר"] = [7, 10] := by decide

theorem answers :
    witness «rabbi-yochanan-b-napacha» = [5] ∧
    witness «rabbi-shimon-b-lakish» = [9] ∧
    atWords ["רבי", "יוחנן", "אמר", "אסורה"] = [5] ∧
    atWords ["רשב\"ל", "אמר", "מותרת"] = [9] := by decide

end Talmud.SpontaneousBreakage
