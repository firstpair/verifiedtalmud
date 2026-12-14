import VerifiedTalmud.Catalog
/-! 95a:9. The majority of meat eaters in the place; flags: watched throughout, majority Jewish. Then it is permitted whatever the majority. -/
namespace Talmud.MeatWatchedInGentileHands
open Catalog

def words : List String := ["וכי", "תימא", "הכא", "נמי", "בנמצא", "ביד", "עובד", "כוכבים", "מבושל", "הלך", "אחר", "רוב", "אוכלי", "בשר", "ונחזי", "אי", "דעובד", "כוכבים", "נקיט", "ליה", "אי", "דישראל", "נקיט", "ליה", "הכא", "במאי", "עסקינן", "בעומד", "ורואהו"]

abbrev permitted (watched majorityJewish : Bool) : Bool := watched || majorityJewish

theorem textualCase (m : Bool) :
    ((words.drop 9).take 5 = ["הלך", "אחר", "רוב", "אוכלי", "בשר"]) ∧
    (permitted false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 24).take 5 = ["הכא", "במאי", "עסקינן", "בעומד", "ורואהו"]) ∧
    (permitted true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MeatWatchedInGentileHands
