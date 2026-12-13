import VerifiedTalmud.Catalog
/-! 45a:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ConflictingReportsQuestion
open Catalog

def words : List String := ["אמר", "רבא", "דר'", "יהודה", "אדר'", "יהודה", "קשיא", "דרבנן", "אדרבנן", "לא", "קשיא", "אלא", "אמר", "רבא", "דרבי", "יהודה", "אדר'", "יהודה", "לא", "קשיא", "כדשנין"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  if p = «rabbi-yehudah-b-ilai» then atWords ["דרבי", "יהודה"] else
  []

theorem premise :
    witness «rava» = [1, 13] ∧
    witness «rabbi-yehudah-b-ilai» = [14] ∧
    atWords ["קשיא", "דרבנן", "אדרבנן", "לא", "קשיא"] = [6] := by decide

theorem analysis :
    witness «rava» = [1, 13] ∧
    witness «rabbi-yehudah-b-ilai» = [14] ∧
    atWords ["אלא", "אמר", "רבא"] = [11] ∧
    atWords ["לא", "קשיא", "כדשנין"] = [18] := by decide

end Talmud.ConflictingReportsQuestion
