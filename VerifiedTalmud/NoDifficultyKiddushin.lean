import VerifiedTalmud.Catalog
/-! 42a:11. None. No. -/
namespace Talmud.NoDifficultyKiddushin
open Catalog

def words : List String := ["לא", "קשיא"]

abbrev difficulty5165 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["לא"]) ∧
    (difficulty5165 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["קשיא"]) ∧
    (difficulty5165 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDifficultyKiddushin
