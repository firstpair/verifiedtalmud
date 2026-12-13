import VerifiedTalmud.Catalog
/-! 71b:11. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.EnclosedPurityParallel
open Catalog

def words : List String := ["אמר", "רבא", "תרוייהו", "תננהי", "טומאה", "בלועה", "תנינא", "טהרה", "בלועה", "תנינא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem opposites :
    witness «rava» = [1] ∧
    atWords ["טומאה", "בלועה"] = [4] ∧
    atWords ["טהרה", "בלועה"] = [7] := by decide

theorem parallel :
    witness «rava» = [1] ∧
    atWords ["תרוייהו", "תננהי"] = [2] ∧
    atWords ["בלועה", "תנינא"] = [5, 8] := by decide

end Talmud.EnclosedPurityParallel
