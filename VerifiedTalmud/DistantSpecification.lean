import VerifiedTalmud.Catalog
/-! 33a:12. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.DistantSpecification
open Catalog

def words : List String := ["אמר", "אביי", "יטמא", "ז'", "ימים", "מפסיק", "הענין", "הוי", "כלל", "ופרט", "המרוחקין", "זה", "מזה", "וכל", "כלל", "ופרט", "המרוחקין", "זה", "מזה", "אין", "דנין", "אותו", "בכלל", "ופרט"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  []

theorem premise :
    witness «abaye» = [1] ∧
    atWords ["יטמא"] = [2] ∧
    atWords ["ימים", "מפסיק", "הענין"] = [4] := by decide

theorem analysis :
    witness «abaye» = [1] ∧
    atWords ["המרוחקין", "זה", "מזה"] = [10, 16] ∧
    atWords ["אין", "דנין", "אותו", "בכלל", "ופרט"] = [19] := by decide

end Talmud.DistantSpecification
