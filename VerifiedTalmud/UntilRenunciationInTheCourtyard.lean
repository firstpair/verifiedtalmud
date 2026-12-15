import VerifiedTalmud.Catalog
/-! 71a:7–8. Compare both interpretations before any rights have been renounced, holding other residents’ arrangements fixed. Vary the effectiveness of renunciation for this obstacle to carrying. -/
namespace Talmud.UntilRenunciationInTheCourtyard
open Catalog

def paragraph7 : List String := ["קתני", "מיהת", "רישא", "אוסר", "אמאי", "אוסר", "ניבטל"]
def paragraph8 : List String := ["מאי", "אוסר", "דקתני", "עד", "שיבטל"]

def words : List String := paragraph7 ++ paragraph8
abbrev blocks (renounced effective : Bool) := !(renounced && effective)

theorem textualCase (e : Bool) :
    ((words.drop 0).take 7 = ["קתני", "מיהת", "רישא", "אוסר", "אמאי", "אוסר", "ניבטל"]) ∧
    (blocks false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    ((words.drop 7).take 5 = ["מאי", "אוסר", "דקתני", "עד", "שיבטל"]) ∧
    (blocks r true ≠ blocks r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.UntilRenunciationInTheCourtyard
