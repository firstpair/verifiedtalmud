import VerifiedTalmud.Catalog
/-! 19b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TitheAndOrdinary
open Catalog

def words : List String := ["אתאן", "לר'", "מאיר", "דאמר", "חולין", "ומעשר", "כהדדי", "נינהו", "רישא", "רבנן", "וסיפא", "ר'", "מאיר", "אין", "רישא", "רבנן", "וסיפא", "ר'", "מאיר"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-meir» then atWords ["מאיר"] else
  []

theorem similarity :
    witness «rabbi-meir» = [2, 12, 18] ∧
    atWords ["לר'", "מאיר"] = [1] ∧
    atWords ["חולין", "ומעשר", "כהדדי", "נינהו"] = [4] := by decide

theorem response :
    witness «rabbi-meir» = [2, 12, 18] ∧
    atWords ["רישא", "רבנן", "וסיפא", "ר'", "מאיר"] = [8, 14] ∧
    atWords ["אין"] = [13] := by decide

end Talmud.TitheAndOrdinary
