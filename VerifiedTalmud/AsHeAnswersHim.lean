import VerifiedTalmud.Catalog
/-! 21a:1. The flag says whether the answer is given below. As Abaye answers him below. -/
namespace Talmud.AsHeAnswersHim
open Catalog

def words : List String := ["קמ\"ל", "כדשני", "ליה"]

abbrev answered2575 (later : Bool) : Bool := later

theorem textualCase  :
    ((words.drop 0).take 1 = ["קמ\"ל"]) ∧
    (answered2575 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["כדשני", "ליה"]) ∧
    (answered2575 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsHeAnswersHim
