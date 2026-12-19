import VerifiedTalmud.Catalog
/-! 81b:14. Asked. Same. -/
namespace Talmud.BothThisAndThat
open Catalog

def words : List String := ["והא", "אידי", "ואידי"]

abbrev same5412 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["והא"]) ∧
    (same5412 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["אידי", "ואידי"]) ∧
    (same5412 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothThisAndThat
