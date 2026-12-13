import VerifiedTalmud.Catalog
/-! 19a:16. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.GiftAfterDeath
open Catalog

def words : List String := ["אמר", "אביי", "הכי", "קאמר", "איזו", "היא", "מתנת", "בריא", "שהיא", "כמתנת", "שכיב", "מרע", "דלא", "קני", "אלא", "לאחר", "מיתה", "כל", "שכתוב", "בה", "מהיום", "ולאחר", "מיתה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  []

theorem comparison :
    witness «abaye» = [1] ∧
    atWords ["מתנת", "בריא", "שהיא", "כמתנת", "שכיב", "מרע"] = [6] ∧
    atWords ["דלא", "קני", "אלא", "לאחר", "מיתה"] = [12] := by decide

theorem date :
    witness «abaye» = [1] ∧
    atWords ["מהיום", "ולאחר", "מיתה"] = [20] ∧
    atWords ["מיתה"] = [16, 22] := by decide

end Talmud.GiftAfterDeath
