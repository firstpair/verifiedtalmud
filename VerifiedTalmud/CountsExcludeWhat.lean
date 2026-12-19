import VerifiedTalmud.Catalog
/-! 3a:13. Excludes. Excludes. -/
namespace Talmud.CountsExcludeWhat
open Catalog

def words : List String := ["מנינא", "דרישא", "למעוטי", "מאי", "ומנינא", "דסיפא", "למעוטי", "מאי"]

abbrev counts5697 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["מנינא", "דרישא", "למעוטי", "מאי"]) ∧
    (counts5697 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ומנינא", "דסיפא", "למעוטי", "מאי"]) ∧
    (counts5697 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountsExcludeWhat
