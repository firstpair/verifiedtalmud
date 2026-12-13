import VerifiedTalmud.Catalog
/-! 45a:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AltarAndUpkeep
open Catalog

def words : List String := ["אמר", "רבי", "יוסי", "רואה", "אני", "בכולן", "להחמיר", "שנאמר", "בהן", "לה'", "בד\"א", "בקדשי", "מזבח", "אבל", "בקדשי", "בדק", "הבית", "מועלין", "בהן:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yose-b-chalafta» then atWords ["רבי", "יוסי"] else
  []

theorem strict :
    witness «rabbi-yose-b-chalafta» = [1] ∧
    atWords ["רואה", "אני", "בכולן", "להחמיר"] = [3] ∧
    atWords ["שנאמר", "בהן", "לה'"] = [7] := by decide

theorem boundary :
    witness «rabbi-yose-b-chalafta» = [1] ∧
    atWords ["בקדשי", "מזבח"] = [11] ∧
    atWords ["אבל", "בקדשי", "בדק", "הבית", "מועלין", "בהן:"] = [13] := by decide

end Talmud.AltarAndUpkeep
