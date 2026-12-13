import VerifiedTalmud.Catalog
/-! 102b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BetrothalBenefit
open Catalog

def words : List String := ["אמר", "רבא", "מסתברא", "מילתא", "דרב", "בבתו", "נערה", "דקא", "מטי", "הנאה", "לידיה", "אבל", "בוגרת", "דלא", "מטי", "הנאה", "לידיה", "לא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  if p = «rav» then atWords ["דרב"] else
  []

theorem younger :
    witness «rava» = [1] ∧
    witness «rav» = [4] ∧
    atWords ["מסתברא", "מילתא", "דרב"] = [2] ∧
    atWords ["בבתו", "נערה", "דקא", "מטי", "הנאה", "לידיה"] = [5] := by decide

theorem older :
    witness «rava» = [1] ∧
    witness «rav» = [4] ∧
    atWords ["מטי", "הנאה", "לידיה"] = [8, 14] ∧
    atWords ["אבל", "בוגרת", "דלא"] = [11] := by decide

end Talmud.BetrothalBenefit
