import VerifiedTalmud.Catalog
/-! 106b:15. One who went overseas. Disputed. -/
namespace Talmud.WentOverseasDispute
open Catalog

def words : List String := ["מי", "שהלך", "למדינת", "הים:", "איתמר", "רב", "אמר"]

abbrev disputed3547 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["מי", "שהלך", "למדינת", "הים:"]) ∧
    (disputed3547 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["איתמר", "רב", "אמר"]) ∧
    (disputed3547 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WentOverseasDispute
