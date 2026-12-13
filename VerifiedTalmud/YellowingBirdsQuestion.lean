import VerifiedTalmud.Catalog
/-! 22b:8. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.YellowingBirdsQuestion
open Catalog

def words : List String := ["אמר", "רבא", "תא", "שמע", "פרט", "לתחילת", "הציהוב", "שבזה", "ושבזה", "שפסול", "אי", "אמרת", "בשלמא", "בריה", "הוי", "שפיר", "אלא", "אי", "אמרת", "ספיקא", "הוי", "איצטריך", "קרא", "למעוטי", "ספיקא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["אמר", "רבא"] else
  []

theorem premise :
    witness «rava» = [0] ∧
    atWords ["פרט", "לתחילת", "הציהוב", "שבזה", "ושבזה", "שפסול"] = [4] ∧
    atWords ["אי", "אמרת", "בשלמא", "בריה", "הוי", "שפיר"] = [10] := by decide

theorem analysis :
    witness «rava» = [0] ∧
    atWords ["אלא", "אי", "אמרת", "ספיקא", "הוי"] = [16] ∧
    atWords ["איצטריך", "קרא", "למעוטי", "ספיקא"] = [21] := by decide

end Talmud.YellowingBirdsQuestion
