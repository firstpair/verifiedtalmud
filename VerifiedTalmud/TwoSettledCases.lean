import VerifiedTalmud.Catalog
/-! 78a:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoSettledCases
open Catalog

def words : List String := ["אמר", "רבא", "הכל", "מודים", "בהורג", "את", "הטריפה", "שהוא", "פטור", "בגוסס", "בידי", "שמים", "שהוא", "חייב", "לא", "נחלקו", "אלא", "בגוסס", "בידי", "אדם", "מר", "מדמי", "ליה", "לטריפה", "ומר", "מדמי", "ליה", "לגוסס", "בידי", "שמים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem agreement :
    witness «rava» = [1] ∧
    atWords ["הכל", "מודים"] = [2] ∧
    atWords ["הטריפה", "שהוא", "פטור"] = [6] ∧
    atWords ["בגוסס", "בידי", "שמים", "שהוא", "חייב"] = [9] := by decide

theorem analogy :
    witness «rava» = [1] ∧
    atWords ["לא", "נחלקו", "אלא", "בגוסס", "בידי", "אדם"] = [14] ∧
    atWords ["מדמי", "ליה"] = [21, 25] ∧
    atWords ["לטריפה"] = [23] ∧
    atWords ["לגוסס", "בידי", "שמים"] = [27] := by decide

end Talmud.TwoSettledCases
