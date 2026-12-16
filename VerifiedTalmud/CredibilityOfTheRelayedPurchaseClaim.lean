import VerifiedTalmud.Catalog
/-! 36a:1. The opening repeats a claim of purchase. Compare the initial proposal with the objection that a bare relay cannot improve an otherwise insufficient report. Under this objection the repetition alone fails. The next paragraph changes to a purchase witnessed in person, outside this comparison. -/
namespace Talmud.CredibilityOfTheRelayedPurchaseClaim
open Catalog

def words : List String := ["לדידי", "אמר", "לי", "עכו\"ם", "דמינך", "זבנה", "מהימן", "מי", "איכא", "מידי", "דאילו", "עכו\"ם", "אמר", "לא", "מהימן", "ואילו", "אמר", "ישראל", "משמיה", "דעכו\"ם", "מהימן"]

abbrev relay479 (original repeated : Bool) := repeated = true → original = true

theorem textualCase  :
    ((words.drop 0).take 7 = ["לדידי", "אמר", "לי", "עכו\"ם", "דמינך", "זבנה", "מהימן"]) ∧
    (¬ relay479 false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 7).take 14 = ["מי", "איכא", "מידי", "דאילו", "עכו\"ם", "אמר", "לא", "מהימן", "ואילו", "אמר", "ישראל", "משמיה", "דעכו\"ם", "מהימן"]) ∧
    (relay479 false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CredibilityOfTheRelayedPurchaseClaim
