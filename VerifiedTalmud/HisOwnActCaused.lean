import VerifiedTalmud.Catalog
/-! 60a:1. A lamp. His own act caused it. -/
namespace Talmud.HisOwnActCaused
open Catalog

def words : List String := ["סלתא", "שרגא", "דההוא", "ודאי", "מעשה", "דידיה", "גרמו:"]

abbrev liable3518 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["סלתא", "שרגא"]) ∧
    (liable3518 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["דההוא", "ודאי", "מעשה", "דידיה", "גרמו:"]) ∧
    (liable3518 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisOwnActCaused
