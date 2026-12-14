import VerifiedTalmud.Catalog
/-! 30a:13. The first flag marks his fellow, the second one who is with him in Torah and mitzvot. Rav Yosef reads amitekha as “the people with you”. Strive to judge him favourably; the duty is stated of a fellow in Torah and mitzvot. -/
namespace Talmud.JudgeYourFellowInTorahKindly
open Catalog

def words : List String := ["תני", "רב", "יוסף", "בצדק", "תשפוט", "עמיתך", "עם", "שאתך", "בתורה", "ובמצות", "השתדל", "לדונו", "יפה"]

abbrev strivesToJudgeKindly (fellow inTorahAndMitzvot : Bool) := fellow && inTorahAndMitzvot

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["תני", "רב", "יוסף"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 4 = ["עם", "שאתך", "בתורה", "ובמצות"]) ∧
    (strivesToJudgeKindly true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 3 = ["השתדל", "לדונו", "יפה"]) ∧
    (strivesToJudgeKindly true true = true ∧ strivesToJudgeKindly false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgeYourFellowInTorahKindly
