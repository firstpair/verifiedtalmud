import VerifiedTalmud.Catalog
/-! 13b:1. The flag says whether the verb has the conjunction. Without “and”. -/
namespace Talmud.TheyBreakWithoutAnd
open Catalog

def words : List String := ["מי", "כתיב", "ופרצו", "פרצו", "כתיב"]

abbrev separately3170 (conjunction : Bool) : Bool := !conjunction

theorem textualCase  :
    ((words.drop 0).take 3 = ["מי", "כתיב", "ופרצו"]) ∧
    (separately3170 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["פרצו", "כתיב"]) ∧
    (separately3170 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheyBreakWithoutAnd
