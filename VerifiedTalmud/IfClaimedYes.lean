import VerifiedTalmud.Catalog
/-! 58b:6. The flag says whether he claims. No. -/
namespace Talmud.IfClaimedYes
open Catalog

def words : List String := ["ואידך", "אי", "טעין", "אין", "ואי", "לא", "טעין", "לא:"]

abbrev claimed4511 (claims : Bool) : Bool := claims

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואידך", "אי", "טעין", "אין"]) ∧
    (claimed4511 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ואי", "לא", "טעין", "לא:"]) ∧
    (claimed4511 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IfClaimedYes
