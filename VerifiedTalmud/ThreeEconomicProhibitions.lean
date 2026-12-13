import VerifiedTalmud.Catalog
/-! 61a:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ThreeEconomicProhibitions
open Catalog

def words : List String := ["אמר", "רבא", "למה", "לי", "דכתב", "רחמנא", "לאו", "ברבית", "לאו", "בגזל", "לאו", "באונאה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem number :
    witness «rava» = [1] ∧
    atWords ["למה", "לי", "דכתב", "רחמנא"] = [2] ∧
    atWords ["לאו"] = [6, 8, 10] := by decide

theorem order :
    witness «rava» = [1] ∧
    atWords ["לאו", "ברבית"] = [6] ∧
    atWords ["לאו", "בגזל"] = [8] ∧
    atWords ["לאו", "באונאה"] = [10] := by decide

end Talmud.ThreeEconomicProhibitions
