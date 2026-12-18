import VerifiedTalmud.Catalog
/-! 135b:13. The flag says whether the deed adds a clause that strengthens the recipient. An added clause; without it, no enhancement. -/
namespace Talmud.EnhancingHisPower
open Catalog

def words : List String := ["היכי", "דמי", "מיפה", "את", "כחו"]

abbrev enhancing2490 (extraClause : Bool) : Bool := extraClause

theorem textualCase  :
    ((words.drop 0).take 2 = ["היכי", "דמי"]) ∧
    (enhancing2490 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["מיפה", "את", "כחו"]) ∧
    (enhancing2490 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnhancingHisPower
