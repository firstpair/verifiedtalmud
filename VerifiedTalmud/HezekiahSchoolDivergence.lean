import VerifiedTalmud.Catalog
/-! 79b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.HezekiahSchoolDivergence
open Catalog

def words : List String := ["אמר", "רבא", "האי", "דתנא", "דבי", "חזקיה", "מפקא", "מדרבי", "ומפקא", "מדרבנן", "דתנא", "דבי", "חזקיה", "(ויקרא", "כד,", "כא)", "מכה", "אדם", "ומכה", "בהמה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["אמר", "רבא"] else
  if p = «rabi» then atWords ["מדרבי"] else
  []

theorem premise :
    witness «rava» = [0] ∧
    witness «rabi» = [7] ∧
    atWords ["מפקא", "מדרבי", "ומפקא", "מדרבנן"] = [6] := by decide

theorem analysis :
    witness «rava» = [0] ∧
    atWords ["דתנא", "דבי", "חזקיה"] = [3, 10] ∧
    atWords ["מכה", "אדם", "ומכה", "בהמה"] = [16] := by decide

end Talmud.HezekiahSchoolDivergence
