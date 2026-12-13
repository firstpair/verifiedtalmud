import VerifiedTalmud.Catalog
/-! 86b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.WindAndHumiliation
open Catalog

def words : List String := ["אמר", "מר", "ביישו", "ערום", "חייב", "ערום", "בר", "בושת", "הוא", "אמר", "רב", "פפא", "מאי", "ערום", "דאתא", "זיקא", "כרכינהו", "למאניה", "ואתא", "הוא", "דלינהו", "טפי", "וביישיה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["אמר", "רב", "פפא"] else
  []

theorem premise :
    witness «rav-pappa» = [9] ∧
    atWords ["ערום", "בר", "בושת", "הוא"] = [5] ∧
    atWords ["מאי", "ערום"] = [12] := by decide

theorem analysis :
    witness «rav-pappa» = [9] ∧
    atWords ["דאתא", "זיקא", "כרכינהו", "למאניה"] = [14] ∧
    atWords ["ואתא", "הוא", "דלינהו", "טפי", "וביישיה"] = [18] := by decide

end Talmud.WindAndHumiliation
