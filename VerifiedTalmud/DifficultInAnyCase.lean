import VerifiedTalmud.Catalog
/-! 12a:18. Still. Yes. -/
namespace Talmud.DifficultInAnyCase
open Catalog

def words : List String := ["מכל", "מקום", "קשיא"]

abbrev difficult3638 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מכל", "מקום"]) ∧
    (difficult3638 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["קשיא"]) ∧
    (difficult3638 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DifficultInAnyCase
