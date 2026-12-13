import VerifiedTalmud.Catalog
/-! 9a:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.FirstbornTiming
open Catalog

def words : List String := ["גמ׳", "מאן", "תנא", "אמר", "ר'", "ירמיה", "דלא", "כרבי", "יוסי", "הגלילי", "דאי", "רבי", "יוסי", "הגלילי", "האמר", "אפשר", "לצמצם"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yirmeyah» then atWords ["ירמיה"] else
  if p = «rabbi-yose-hagelili» then atWords ["יוסי", "הגלילי"] else
  []

theorem proposal :
    witness «rabbi-yirmeyah» = [5] ∧
    witness «rabbi-yose-hagelili» = [8, 12] ∧
    atWords ["מאן", "תנא"] = [1] ∧
    atWords ["דלא", "כרבי", "יוסי", "הגלילי"] = [6] := by decide

theorem precision :
    witness «rabbi-yirmeyah» = [5] ∧
    witness «rabbi-yose-hagelili» = [8, 12] ∧
    atWords ["יוסי", "הגלילי"] = [8, 12] ∧
    atWords ["אפשר", "לצמצם"] = [15] := by decide

end Talmud.FirstbornTiming
