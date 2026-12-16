import VerifiedTalmud.Catalog
/-! 32a:17. The question concerns division into two. Both cases have that same numerical outcome. The knife case is excluded. The alternative flag represents only the permitted lighting case clarified on 32b. -/
namespace Talmud.TheWickQuestionAtThePageBreak
open Catalog

def words : List String := ["ואין", "חותכין", "את", "הפתילה", "לשנים", "מ\"ש", "בסכין", "דלא"]

abbrev division553 (knife : Bool) := (2, !knife)

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואין", "חותכין", "את", "הפתילה", "לשנים"]) ∧
    ((division553 true).1 = 2 ∧ (division553 false).1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["מ\"ש", "בסכין", "דלא"]) ∧
    ((division553 true).2 = false ∧ (division553 false).2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWickQuestionAtThePageBreak
