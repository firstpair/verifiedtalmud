import VerifiedTalmud.Catalog
/-! 88b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoDeathOrders
open Catalog

def words : List String := ["כרבי", "שמעון", "בן", "לקיש", "דאמר", "לא", "שנא", "מת", "הבן", "בחיי", "האב", "דלא", "אתו", "לידיה", "דבן", "לא", "שנא", "מת", "האב", "בחיי", "הבן", "דאתו", "לידיה", "דבן", "קנה", "לוקח"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-shimon-b-lakish» then atWords ["שמעון", "בן", "לקיש"] else
  []

theorem order :
    witness «rabbi-shimon-b-lakish» = [1] ∧
    atWords ["לא", "שנא"] = [5, 15] ∧
    atWords ["מת", "הבן", "בחיי", "האב"] = [7] ∧
    atWords ["מת", "האב", "בחיי", "הבן"] = [17] := by decide

theorem purchase :
    witness «rabbi-shimon-b-lakish» = [1] ∧
    atWords ["דלא", "אתו", "לידיה", "דבן"] = [11] ∧
    atWords ["דאתו", "לידיה", "דבן"] = [21] ∧
    atWords ["קנה", "לוקח"] = [24] := by decide

end Talmud.TwoDeathOrders
