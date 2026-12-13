import VerifiedTalmud.Catalog
/-! 73b:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.WidowDegreeQuestion
open Catalog

def words : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "אלמנה", "לכהן", "גדול", "נמי", "קא", "פגים", "לה", "אמר", "ליה", "אפיגמה", "רבה", "קפיד", "רחמנא", "אפיגמה", "זוטא", "לא", "קפיד", "רחמנא:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  if p = «abaye» then atWords ["לאביי"] else
  []

theorem premise :
    witness «rav-pappa» = [2] ∧
    witness «abaye» = [4] ∧
    atWords ["אלמנה", "לכהן", "גדול", "נמי", "קא", "פגים", "לה"] = [5] := by decide

theorem analysis :
    witness «rav-pappa» = [2] ∧
    witness «abaye» = [4] ∧
    atWords ["אפיגמה", "רבה", "קפיד", "רחמנא"] = [14] ∧
    atWords ["אפיגמה", "זוטא", "לא", "קפיד", "רחמנא:"] = [18] := by decide

end Talmud.WidowDegreeQuestion
