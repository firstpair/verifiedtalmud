import VerifiedTalmud.Catalog
/-! 92a:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoGroupsOfThree
open Catalog

def words : List String := ["אמר", "רבא", "ערל", "הזאה", "ואיזמל", "העמידו", "דבריהן", "במקום", "כרת", "אונן", "ומצורע", "ובית", "הפרס", "לא", "העמידו", "דבריהן", "במקום", "כרת"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem enforced :
    witness «rava» = [1] ∧
    atWords ["ערל", "הזאה", "ואיזמל"] = [2] ∧
    atWords ["העמידו", "דבריהן", "במקום", "כרת"] = [5, 14] := by decide

theorem waived :
    witness «rava» = [1] ∧
    atWords ["אונן", "ומצורע", "ובית", "הפרס"] = [9] ∧
    atWords ["לא", "העמידו", "דבריהן", "במקום", "כרת"] = [13] := by decide

end Talmud.TwoGroupsOfThree
