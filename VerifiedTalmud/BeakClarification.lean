import VerifiedTalmud.Catalog
/-! 121a:12. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BeakClarification
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "בחרטום", "תחתון", "תחתון", "נמי", "עץ", "בעלמא", "הוא", "אמר", "רב", "פפא", "תחתון", "של", "עליון"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-elazar-b-pedat» then atWords ["רבי", "אלעזר"] else
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem challenge :
    witness «rabbi-elazar-b-pedat» = [1] ∧
    atWords ["בחרטום", "תחתון"] = [3] ∧
    atWords ["תחתון", "נמי", "עץ", "בעלמא", "הוא"] = [5] := by decide

theorem resolution :
    witness «rabbi-elazar-b-pedat» = [1] ∧
    witness «rav-pappa» = [11] ∧
    atWords ["תחתון"] = [4, 5, 13] ∧
    atWords ["תחתון", "של", "עליון"] = [13] := by decide

end Talmud.BeakClarification
