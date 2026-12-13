import VerifiedTalmud.Catalog
/-! 88b:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ClaimWhenever
open Catalog

def words : List String := ["מתקיף", "לה", "אביי", "האי", "כל", "זמן", "שתובעת", "כתובתה", "אם", "תובעת", "מיבעי", "ליה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  []

theorem objection :
    witness «abaye» = [2] ∧
    atWords ["מתקיף", "לה", "אביי"] = [0] ∧
    atWords ["כל", "זמן", "שתובעת", "כתובתה"] = [4] := by decide

theorem alternative :
    witness «abaye» = [2] ∧
    atWords ["כל", "זמן"] = [4] ∧
    atWords ["אם", "תובעת", "מיבעי", "ליה"] = [8] := by decide

end Talmud.ClaimWhenever
