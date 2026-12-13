import VerifiedTalmud.Catalog
/-! 71b:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.DivorceInWriting
open Catalog

def words : List String := ["אמר", "אביי", "אף", "אנן", "נמי", "תנינא", "נישטת", "לא", "יוציא", "נתחרש", "הוא", "או", "נשתטה", "לא", "יוציא", "עולמית", "מאי", "עולמית", "לאו", "אע\"ג", "דיכול", "לדבר", "מתוך", "הכתב"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  []

theorem premise :
    witness «abaye» = [1] ∧
    atWords ["נישטת", "לא", "יוציא"] = [6] ∧
    atWords ["לא", "יוציא", "עולמית"] = [13] := by decide

theorem analysis :
    witness «abaye» = [1] ∧
    atWords ["מאי", "עולמית"] = [16] ∧
    atWords ["אע\"ג", "דיכול", "לדבר", "מתוך", "הכתב"] = [19] := by decide

end Talmud.DivorceInWriting
