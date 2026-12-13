import VerifiedTalmud.Catalog
/-! 13a:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.WitnessSignatures
open Catalog

def words : List String := ["אביי", "אמר", "עדיו", "בחתומיו", "זכין", "לו", "ואפילו", "שטרי", "דלאו", "הקנאה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי"] else
  []

theorem signing :
    witness «abaye» = [0] ∧
    atWords ["עדיו", "בחתומיו"] = [2] ∧
    atWords ["זכין", "לו"] = [4] := by decide

theorem scope :
    witness «abaye» = [0] ∧
    atWords ["זכין", "לו"] = [4] ∧
    atWords ["ואפילו", "שטרי", "דלאו", "הקנאה"] = [6] := by decide

end Talmud.WitnessSignatures
