import VerifiedTalmud.Catalog
/-! 88b:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.DustAndAshesReversed
open Catalog

def words : List String := ["אמר", "רבא", "בשכר", "שאמר", "אברהם", "אבינו", "(בראשית", "יח,", "כז)", "ואנכי", "עפר", "ואפר", "זכו", "בניו", "לשתי", "מצות", "אפר", "פרה", "ועפר", "סוטה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  if p = «abraham» then atWords ["אברהם", "אבינו"] else
  []

theorem declaration :
    witness «rava» = [1] ∧
    witness «abraham» = [4] ∧
    atWords ["ואנכי", "עפר", "ואפר"] = [9] ∧
    atWords ["זכו", "בניו", "לשתי", "מצות"] = [12] := by decide

theorem reversal :
    witness «rava» = [1] ∧
    witness «abraham» = [4] ∧
    atWords ["עפר", "ואפר"] = [10] ∧
    atWords ["אפר", "פרה"] = [16] ∧
    atWords ["ועפר", "סוטה"] = [18] := by decide

end Talmud.DustAndAshesReversed
