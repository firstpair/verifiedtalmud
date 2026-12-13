import VerifiedTalmud.Catalog
/-! 56b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.GreenLiverQuestion
open Catalog

def words : List String := ["בעא", "מיניה", "רב", "יוסף", "בריה", "דרבי", "יהושע", "בן", "לוי", "מריב\"ל", "הוריקה", "כבד", "כנגד", "בני", "מעיים", "מהו", "אמר", "ליה", "טרפה", "ולא", "יהא", "אלא", "ניטלה", "אמר", "רבא", "כיון", "שהוריקה", "כבד", "כנגד", "בני", "מעיים", "בידוע", "שנפלה", "לאור", "ונחמרו", "בני", "מעיים", "וטרפה:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehoshua-b-levi» then atWords ["מריב\"ל"] else
  if p = «rava» then atWords ["רבא"] else
  []

theorem premise :
    witness «rabbi-yehoshua-b-levi» = [9] ∧
    atWords ["הוריקה", "כבד", "כנגד", "בני", "מעיים"] = [10] ∧
    atWords ["מהו", "אמר", "ליה", "טרפה"] = [15] := by decide

theorem analysis :
    witness «rabbi-yehoshua-b-levi» = [9] ∧
    witness «rava» = [24] ∧
    atWords ["ולא", "יהא", "אלא", "ניטלה"] = [19] ∧
    atWords ["ונחמרו", "בני", "מעיים", "וטרפה:"] = [34] := by decide

end Talmud.GreenLiverQuestion
