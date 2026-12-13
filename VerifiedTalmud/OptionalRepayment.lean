import VerifiedTalmud.Catalog
/-! 33b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.OptionalRepayment
open Catalog

def words : List String := ["רבא", "אמר", "אפילו", "תימא", "דברי", "הכל", "גבי", "מודר", "הנאה", "דיהיב", "על", "מנת", "שלא", "לפרוע"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem consensus :
    witness «rava» = [0] ∧
    atWords ["אפילו", "תימא", "דברי", "הכל"] = [2] ∧
    atWords ["גבי", "מודר", "הנאה"] = [6] := by decide

theorem condition :
    witness «rava» = [0] ∧
    atWords ["דיהיב", "על", "מנת"] = [9] ∧
    atWords ["שלא", "לפרוע"] = [12] := by decide

end Talmud.OptionalRepayment
