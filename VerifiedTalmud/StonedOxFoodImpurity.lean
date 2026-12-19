import VerifiedTalmud.Catalog
/-! 101b:1. Stoned ox. Food. -/
namespace Talmud.StonedOxFoodImpurity
open Catalog

def words : List String := ["ושור", "הנסקל", "ועגלה", "ערופה", "וצפורי", "מצורע", "ופטר", "חמור", "ובשר", "בחלב", "כולם", "מטמאין", "טומאת", "אוכלין"]

abbrev food5486 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ושור", "הנסקל", "ועגלה", "ערופה"]) ∧
    (food5486 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["כולם", "מטמאין", "טומאת", "אוכלין"]) ∧
    (food5486 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StonedOxFoodImpurity
