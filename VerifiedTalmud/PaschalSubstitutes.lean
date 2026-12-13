import VerifiedTalmud.Catalog
/-! 37b:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.PaschalSubstitutes
open Catalog

def words : List String := ["ותנן", "אמר", "רבי", "יהושע", "שמעתי", "שתמורת", "פסח", "קריבה", "ותמורת", "פסח", "אינה", "קריבה", "ואין", "לי", "לפרש"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehoshua-b-hananyah» then atWords ["רבי", "יהושע"] else
  []

theorem twoReports :
    witness «rabbi-yehoshua-b-hananyah» = [2] ∧
    atWords ["פסח", "קריבה"] = [6] ∧
    atWords ["פסח", "אינה", "קריבה"] = [9] := by decide

theorem reserve :
    witness «rabbi-yehoshua-b-hananyah» = [2] ∧
    atWords ["שמעתי"] = [4] ∧
    atWords ["קריבה"] = [7, 11] ∧
    atWords ["ואין", "לי", "לפרש"] = [12] := by decide

end Talmud.PaschalSubstitutes
