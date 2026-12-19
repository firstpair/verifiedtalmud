import VerifiedTalmud.Catalog
/-! 14b:1. Unblemished. Not. -/
namespace Talmud.RedeemedUnblemished
open Catalog

def words : List String := ["נפדין", "תמימים", "או", "אין", "נפדין", "תמימין"]

abbrev asked5414 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["נפדין", "תמימים"]) ∧
    (asked5414 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["או", "אין", "נפדין", "תמימין"]) ∧
    (asked5414 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedeemedUnblemished
