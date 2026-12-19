import VerifiedTalmud.Catalog
/-! 47a:9. Recognize. Firstborn. -/
namespace Talmud.RecognizeFirstborn
open Catalog

def words : List String := ["[ומי]", "א\"ר", "יהודה", "אבנים", "לא", "מהימן", "והתניא", "(דברים", "כא,", "יז)", "יכיר", "יכירנו", "לאחרים", "מכאן", "א\"ר", "יהודה", "נאמן", "אדם", "לומר", "זה", "בני", "בכור", "וכשם", "שנאמן", "לומר", "זה", "בני", "בכור", "כך", "נאמן", "לומר", "בני", "זה", "בן", "גרושה", "הוא", "או", "בן", "חלוצה", "הוא", "וחכ\"א", "אינו", "נאמן"]

abbrev believed5569 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 3 = ["יכיר", "יכירנו", "לאחרים"]) ∧
    (believed5569 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 6 = ["נאמן", "אדם", "לומר", "זה", "בני", "בכור"]) ∧
    (believed5569 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RecognizeFirstborn
