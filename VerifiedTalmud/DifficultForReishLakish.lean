import VerifiedTalmud.Catalog
/-! 112a:1. Yes. Reish Lakish. -/
namespace Talmud.DifficultForReishLakish
open Catalog

def words : List String := ["קשיא"]

abbrev difficult3451 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["קשיא"]) ∧
    (difficult3451 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["קשיא"]) ∧
    (difficult3451 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DifficultForReishLakish
