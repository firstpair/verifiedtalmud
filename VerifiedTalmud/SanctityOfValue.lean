import VerifiedTalmud.Catalog
/-! 100b:11. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SanctityOfValue
open Catalog

def words : List String := ["גמ׳", "אמר", "שמואל", "ואפילו", "הן", "טהורין", "נפדין", "מאי", "טעמא", "כמה", "דלא", "קדשי", "בכלי", "קדושת", "דמים", "נינהו", "וקדושת", "דמים", "נפדין"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  []

theorem purity :
    witness «shmuel-(amora)» = [2] ∧
    atWords ["ואפילו", "הן", "טהורין", "נפדין"] = [3] ∧
    atWords ["נפדין"] = [6, 18] := by decide

theorem vessel :
    witness «shmuel-(amora)» = [2] ∧
    atWords ["כמה", "דלא", "קדשי", "בכלי"] = [9] ∧
    atWords ["קדושת", "דמים", "נינהו"] = [13] ∧
    atWords ["וקדושת", "דמים", "נפדין"] = [16] := by decide

end Talmud.SanctityOfValue
