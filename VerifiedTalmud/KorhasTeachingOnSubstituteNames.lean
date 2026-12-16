import VerifiedTalmud.Catalog
/-! 60a:6. The heading names Yehoshua ben Korha and abbreviates the ruling from the mishnah. Use the expanded account of the mishnah in the aligned translation. Yosei is a substitute expression here. It has four Hebrew letters, with the same letter at both ends. -/
namespace Talmud.KorhasTeachingOnSubstituteNames
open Catalog

def words : List String := ["א\"ר", "יהושע", "בן", "קרחה", "כו':"]

abbrev substitute149 : String := "יוסי"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 0).take 4 = ["א\"ר", "יהושע", "בן", "קרחה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 0).take 5 = ["א\"ר", "יהושע", "בן", "קרחה", "כו':"]) ∧
    ((words.drop 1).take 3 = ["יהושע","בן","קרחה"] ∧ words.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 1).take 3 = ["יהושע", "בן", "קרחה"]) ∧
    (substitute149.length = 4 ∧ substitute149.toList.head? = substitute149.toList.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KorhasTeachingOnSubstituteNames
