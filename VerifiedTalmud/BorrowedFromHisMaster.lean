import VerifiedTalmud.Catalog
/-! 28a:16. Asked. Master borrowed. -/
namespace Talmud.BorrowedFromHisMaster
open Catalog

def words : List String := ["ולא", "והתניא", "לוה", "הימנו", "רבו", "או", "שעשאו", "רבו"]

abbrev asked4938 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ולא"]) ∧
    (asked4938 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 7 = ["והתניא", "לוה", "הימנו", "רבו", "או", "שעשאו", "רבו"]) ∧
    (asked4938 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BorrowedFromHisMaster
