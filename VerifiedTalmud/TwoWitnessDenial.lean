import VerifiedTalmud.Catalog
/-! 3b:8. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoWitnessDenial
open Catalog

def words : List String := ["דתנן", "אמרו", "לו", "שנים", "אכלת", "חלב", "והוא", "אומר", "לא", "אכלתי", "רבי", "מאיר", "מחייב", "וחכמים", "פוטרים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-meir» then atWords ["רבי", "מאיר"] else
  []

theorem premise :
    witness «rabbi-meir» = [10] ∧
    atWords ["שנים", "אכלת", "חלב"] = [3] ∧
    atWords ["והוא", "אומר", "לא", "אכלתי"] = [6] := by decide

theorem analysis :
    witness «rabbi-meir» = [10] ∧
    atWords ["רבי", "מאיר", "מחייב"] = [10] ∧
    atWords ["וחכמים", "פוטרים"] = [13] := by decide

end Talmud.TwoWitnessDenial
