import VerifiedTalmud.Catalog
/-! 31b:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.HourOfDelay
open Catalog

def words : List String := ["רבי", "יהושע", "בן", "קרחה", "אומר", "גדולה", "מילה", "שלא", "נתלה", "לו", "למשה", "הצדיק", "עליה", "מלוא", "שעה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehoshua-b-korha» then atWords ["רבי", "יהושע", "בן", "קרחה"] else
  if p = «moses» then atWords ["למשה"] else
  []

theorem illustration :
    witness «rabbi-yehoshua-b-korha» = [0] ∧
    witness «moses» = [10] ∧
    atWords ["גדולה", "מילה"] = [5] ∧
    atWords ["למשה", "הצדיק"] = [10] := by decide

theorem delay :
    witness «rabbi-yehoshua-b-korha» = [0] ∧
    witness «moses» = [10] ∧
    atWords ["שלא", "נתלה", "לו"] = [7] ∧
    atWords ["מלוא", "שעה"] = [13] := by decide

end Talmud.HourOfDelay
