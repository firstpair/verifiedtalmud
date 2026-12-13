import VerifiedTalmud.Catalog
/-! 64b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoGoatSources
open Catalog

def words : List String := ["אמר", "רבא", "דיקא", "מתניתין", "כוותיה", "דרב", "וברייתא", "כוותיה", "דר'", "יוחנן", "מתניתין", "כוותיה", "דרב", "דקתני", "אם", "של", "שם", "מת", "זה", "שעלה", "עליו", "הגורל", "לשם", "יתקיים", "תחתיו", "ואידך", "כדקאי", "קאי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  if p = «rav» then atWords ["דרב"] else
  if p = «rabbi-yochanan-b-napacha» then atWords ["יוחנן"] else
  []

theorem premise :
    witness «rava» = [1] ∧
    witness «rav» = [5, 12] ∧
    witness «rabbi-yochanan-b-napacha» = [9] ∧
    atWords ["מתניתין", "כוותיה", "דרב"] = [3, 10] ∧
    atWords ["וברייתא", "כוותיה"] = [6] := by decide

theorem analysis :
    witness «rava» = [1] ∧
    witness «rav» = [5, 12] ∧
    atWords ["אם", "של", "שם", "מת"] = [14] ∧
    atWords ["יתקיים", "תחתיו", "ואידך", "כדקאי", "קאי"] = [23] := by decide

end Talmud.TwoGoatSources
