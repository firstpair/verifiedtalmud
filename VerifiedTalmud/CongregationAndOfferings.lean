import VerifiedTalmud.Catalog
/-! 9b:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.CongregationAndOfferings
open Catalog

def words : List String := ["רב", "אשי", "אמר", "כתיב", "הכא", "עון", "העדה", "עדה", "ולא", "קדשים", "והתם", "כתיב", "עון", "הקדשים", "קדשים", "ולא", "עדה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-ashi» then atWords ["רב", "אשי"] else
  []

theorem terms :
    witness «rav-ashi» = [0] ∧
    atWords ["עון", "העדה"] = [5] ∧
    atWords ["עון", "הקדשים"] = [12] := by decide

theorem inversion :
    witness «rav-ashi» = [0] ∧
    atWords ["עדה", "ולא", "קדשים"] = [7] ∧
    atWords ["קדשים", "ולא", "עדה"] = [14] := by decide

end Talmud.CongregationAndOfferings
