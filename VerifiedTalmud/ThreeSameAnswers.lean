import VerifiedTalmud.Catalog
/-! 42a:13. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ThreeSameAnswers
open Catalog

def words : List String := ["א\"ל", "רואה", "הויא", "אתא", "שייליה", "לרבא", "א\"ל", "רואה", "הויא", "אתא", "לקמיה", "דרב", "יוסף", "א\"ל", "רואה", "הויא", "הדר", "אתא", "לקמיה", "דאביי", "א\"ל", "כולכו", "ברוקא", "חדא", "תפיתו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["לרבא"] else
  if p = «rav-yosef-b-chiyya» then atWords ["דרב", "יוסף"] else
  if p = «abaye» then atWords ["דאביי"] else
  []

theorem premise :
    witness «rava» = [5] ∧
    witness «rav-yosef-b-chiyya» = [11] ∧
    atWords ["רואה", "הויא"] = [1, 7, 14] ∧
    atWords ["אתא", "שייליה", "לרבא"] = [3] ∧
    atWords ["אתא", "לקמיה", "דרב", "יוסף"] = [9] := by decide

theorem analysis :
    witness «abaye» = [19] ∧
    witness «rava» = [5] ∧
    witness «rav-yosef-b-chiyya» = [11] ∧
    atWords ["הדר", "אתא", "לקמיה", "דאביי"] = [16] ∧
    atWords ["כולכו", "ברוקא", "חדא", "תפיתו"] = [21] := by decide

end Talmud.ThreeSameAnswers
