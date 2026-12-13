import VerifiedTalmud.Catalog
/-! 130b:12. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.PracticalQualification
open Catalog

def words : List String := ["א\"ל", "ר'", "אסי", "לר'", "יוחנן", "כי", "אמר", "לן", "מר", "הלכה", "הכי", "נעביד", "מעשה", "אמר", "לא", "תעבידו", "עד", "דאמינא", "הלכה", "למעשה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yochanan-b-napacha» then atWords ["יוחנן"] else
  []

theorem question :
    witness «rabbi-yochanan-b-napacha» = [4] ∧
    atWords ["הלכה", "הכי"] = [9] ∧
    atWords ["נעביד", "מעשה"] = [11] := by decide

theorem answer :
    witness «rabbi-yochanan-b-napacha» = [4] ∧
    atWords ["הלכה"] = [9, 18] ∧
    atWords ["לא", "תעבידו", "עד", "דאמינא"] = [14] ∧
    atWords ["הלכה", "למעשה"] = [18] := by decide

end Talmud.PracticalQualification
