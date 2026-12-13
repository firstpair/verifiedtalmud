import VerifiedTalmud.Catalog
/-! 44b:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.MourningComparison
open Catalog

def words : List String := ["והרי", "הוא", "לאביו", "ולאמו", "ולכל", "קרוביו", "כחתן", "שלם", "למאי", "הלכתא", "אמר", "רב", "פפא", "לענין", "אבלות"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem kin :
    witness «rav-pappa» = [11] ∧
    atWords ["לאביו", "ולאמו", "ולכל", "קרוביו"] = [2] ∧
    atWords ["כחתן", "שלם"] = [6] := by decide

theorem purpose :
    witness «rav-pappa» = [11] ∧
    atWords ["למאי", "הלכתא"] = [8] ∧
    atWords ["לענין", "אבלות"] = [13] := by decide

end Talmud.MourningComparison
