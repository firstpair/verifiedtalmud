import VerifiedTalmud.Catalog
/-! 73a:13. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ScriptureOrReceivedLaw
open Catalog

def words : List String := ["אלמא", "קראי", "נינהו", "לר\"ע", "קראי", "לר'", "אלעזר", "בן", "עזריה", "הלכתא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-akiva» then atWords ["לר\"ע"] else
  if p = «rabbi-elazar-b-azaryah» then atWords ["לר'", "אלעזר", "בן", "עזריה"] else
  []

theorem premise :
    witness «rabbi-akiva» = [3] ∧
    atWords ["אלמא", "קראי", "נינהו"] = [0] ∧
    atWords ["לר\"ע", "קראי"] = [3] := by decide

theorem analysis :
    witness «rabbi-elazar-b-azaryah» = [5] ∧
    witness «rabbi-akiva» = [3] ∧
    atWords ["לר'", "אלעזר", "בן", "עזריה", "הלכתא"] = [5] := by decide

end Talmud.ScriptureOrReceivedLaw
