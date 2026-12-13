import VerifiedTalmud.Catalog
/-! 5b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.GuiltAndPeace
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "זאת", "התורה", "וגו'", "הקישו", "הכתוב", "לשלמים", "מה", "שלמים", "שהן", "קדשים", "ושחטן", "שלא", "לשמן", "כשרים", "ואין", "מרצין", "אף", "אני", "אביא", "אשם", "שהוא", "קודש", "כו'"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem premise :
    witness «rava» = [2] ∧
    atWords ["הקישו", "הכתוב", "לשלמים"] = [6] ∧
    atWords ["מה", "שלמים", "שהן", "קדשים"] = [9] := by decide

theorem analysis :
    witness «rava» = [2] ∧
    atWords ["ושחטן", "שלא", "לשמן", "כשרים", "ואין", "מרצין"] = [13] ∧
    atWords ["אף", "אני", "אביא", "אשם"] = [19] := by decide

end Talmud.GuiltAndPeace
