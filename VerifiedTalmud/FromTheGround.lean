import VerifiedTalmud.Catalog
/-! 24a:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.FromTheGround
open Catalog

def words : List String := ["אי", "הכי", "הוה", "ליה", "טלי", "גיטך", "מעל", "גבי", "קרקע", "ואמר", "רבא", "טלי", "גיטך", "מעל", "גבי", "קרקע", "לא", "אמר", "כלום"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem challenge :
    witness «rava» = [10] ∧
    atWords ["טלי", "גיטך", "מעל", "גבי", "קרקע"] = [4, 11] := by decide

theorem conclusion :
    witness «rava» = [10] ∧
    atWords ["טלי", "גיטך", "מעל", "גבי", "קרקע", "לא", "אמר", "כלום"] = [11] := by decide

end Talmud.FromTheGround
