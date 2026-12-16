import VerifiedTalmud.Catalog
/-! 21a:19. The proposed analogy extends redemption by relatives to a Jewish buyer as well. This remains one horn of the dilemma. The restrictive reading preserves the original case of sale to a gentile alone. -/
namespace Talmud.RedemptionByRelativesAndTheRestrictiveReading
open Catalog

def words : List String := ["כי", "תיבעי", "לך", "אליבא", "דרבנן", "מאי", "ילפינן", "שכיר", "שכיר", "ולא", "דרשי", "יגאלנו", "או", "דילמא", "יגאלנו", "לזה", "ולא", "לאחר"]

abbrev redeem432 (restrictive gentileBuyer : Bool) := gentileBuyer || !restrictive

theorem textualCase (g : Bool) :
    ((words.drop 6).take 6 = ["ילפינן", "שכיר", "שכיר", "ולא", "דרשי", "יגאלנו"]) ∧
    (redeem432 false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 12).take 6 = ["או", "דילמא", "יגאלנו", "לזה", "ולא", "לאחר"]) ∧
    (redeem432 false g ≠ redeem432 true g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RedemptionByRelativesAndTheRestrictiveReading
