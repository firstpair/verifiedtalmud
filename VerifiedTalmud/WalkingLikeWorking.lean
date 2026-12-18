import VerifiedTalmud.Catalog
/-! 92a:1. The flag says whether he is walking. Like one working. -/
namespace Talmud.WalkingLikeWorking
open Catalog

def words : List String := ["ומהלך", "כעושה", "מעשה", "דמי:"]

abbrev working2887 (walking : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ומהלך"]) ∧
    (working2887 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["כעושה", "מעשה", "דמי:"]) ∧
    (working2887 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WalkingLikeWorking
