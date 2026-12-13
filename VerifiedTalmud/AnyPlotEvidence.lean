import VerifiedTalmud.Catalog
/-! 26a:14. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AnyPlotEvidence
open Catalog

def words : List String := ["איבעיא", "להו", "בעינן", "צבורים", "או", "לא", "אמר", "רב", "יוסף", "תא", "שמע", "ר'", "עקיבא", "אומר", "קרקע", "כל", "שהוא", "חייבת", "בפאה", "ובבכורים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yosef-b-chiyya» then atWords ["רב", "יוסף"] else
  if p = «rabbi-akiva» then atWords ["ר'", "עקיבא"] else
  []

theorem question :
    witness «rav-yosef-b-chiyya» = [7] ∧
    witness «rabbi-akiva» = [11] ∧
    atWords ["בעינן", "צבורים", "או", "לא"] = [2] ∧
    atWords ["תא", "שמע"] = [9] ∧
    atWords ["קרקע", "כל", "שהוא"] = [14] := by decide

theorem obligations :
    witness «rav-yosef-b-chiyya» = [7] ∧
    witness «rabbi-akiva» = [11] ∧
    atWords ["קרקע", "כל", "שהוא", "חייבת", "בפאה", "ובבכורים"] = [14] := by decide

end Talmud.AnyPlotEvidence
