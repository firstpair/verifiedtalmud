import VerifiedTalmud.Catalog
/-! 116b:14. Yes. Asked. -/
namespace Talmud.WhoseViewThen
open Catalog

def words : List String := ["א\"ל", "ואלא", "כמאן"]

abbrev asked5099 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["א\"ל"]) ∧
    (asked5099 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["ואלא", "כמאן"]) ∧
    (asked5099 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoseViewThen
