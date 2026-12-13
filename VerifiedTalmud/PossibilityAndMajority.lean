import VerifiedTalmud.Catalog
/-! 11b:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.PossibilityAndMajority
open Catalog

def words : List String := ["אמר", "רב", "אשי", "אמריתא", "לשמעתא", "קמיה", "דרב", "כהנא", "ואמרי", "לה", "רב", "כהנא", "קמיה", "דרב", "שימי", "ואמר", "ליה", "ודלמא", "היכא", "דאפשר", "אפשר", "היכא", "דלא", "אפשר", "לא", "אפשר"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-ashi» then atWords ["אמר", "רב", "אשי"] else
  []

theorem premise :
    witness «rav-ashi» = [0] ∧
    atWords ["קמיה", "דרב", "כהנא"] = [5] ∧
    atWords ["ואמרי", "לה", "רב", "כהנא", "קמיה", "דרב", "שימי"] = [8] := by decide

theorem analysis :
    witness «rav-ashi» = [0] ∧
    atWords ["ודלמא", "היכא", "דאפשר", "אפשר", "היכא", "דלא", "אפשר", "לא", "אפשר"] = [17] := by decide

end Talmud.PossibilityAndMajority
