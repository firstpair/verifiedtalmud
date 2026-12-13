import VerifiedTalmud.Catalog
/-! 43b:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ImmersionObjection
open Catalog

def words : List String := ["אמר", "רבא", "על", "ידי", "מקוה", "קאמרינן", "מידי", "מקוה", "כתיב", "אלא", "אמר", "רב", "פפא", "בבשר", "שלמים", "עסקינן", "דלא", "חזי", "להקרבה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem premise :
    witness «rava» = [1] ∧
    atWords ["על", "ידי", "מקוה", "קאמרינן"] = [2] ∧
    atWords ["מידי", "מקוה", "כתיב"] = [6] := by decide

theorem analysis :
    witness «rava» = [1] ∧
    witness «rav-pappa» = [11] ∧
    atWords ["אלא", "אמר", "רב", "פפא"] = [9] ∧
    atWords ["בבשר", "שלמים", "עסקינן", "דלא", "חזי", "להקרבה"] = [13] := by decide

end Talmud.ImmersionObjection
