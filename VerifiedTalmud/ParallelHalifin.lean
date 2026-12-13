import VerifiedTalmud.Catalog
/-! 45b:11. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ParallelHalifin
open Catalog

def words : List String := ["אמר", "רב", "פפא", "אפילו", "למ\"ד", "אין", "מטבע", "נעשה", "חליפין", "מיעבד", "הוא", "דלא", "עביד", "חליפין", "אקנויי", "מיקנו", "בחליפין", "מידי", "דהוה", "אפירא", "לרב", "נחמן", "פירא", "לרב", "נחמן", "לאו", "אע\"ג", "דאינהו", "לא", "עבדי", "חליפין", "אקנויי", "מקנו", "בחליפין", "טבעא", "נמי", "לא", "שנא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  if p = «rav-nachman-b-yaakov» then atWords ["אפירא", "לרב", "נחמן"] else
  []

theorem roles :
    witness «rav-pappa» = [1] ∧
    atWords ["דלא", "עביד", "חליפין"] = [11] ∧
    atWords ["אקנויי", "מיקנו", "בחליפין"] = [14] := by decide

theorem produce :
    witness «rav-pappa» = [1] ∧
    witness «rav-nachman-b-yaakov» = [19] ∧
    atWords ["לרב", "נחמן"] = [20, 23] ∧
    atWords ["בחליפין"] = [16, 33] ∧
    atWords ["טבעא", "נמי", "לא", "שנא"] = [34] := by decide

end Talmud.ParallelHalifin
