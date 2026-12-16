import VerifiedTalmud.Catalog
/-! 21b:6. The disputants share this constraint regardless of their starting deadlines. Track only the interruption obstacle when the congregation reaches kedusha. -/
namespace Talmud.NoPauseForKedusha
open Catalog

def words : List String := ["ודכולי", "עלמא", "מיהת", "מפסק", "לא", "פסיק"]

abbrev respond566 (inPrayer congregation : Bool) := congregation && !inPrayer

theorem textualCase (c : Bool) :
    ((words.drop 0).take 6 = ["ודכולי", "עלמא", "מיהת", "מפסק", "לא", "פסיק"]) ∧
    (respond566 true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    ((words.drop 0).take 6 = ["ודכולי", "עלמא", "מיהת", "מפסק", "לא", "פסיק"]) ∧
    (respond566 p true = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NoPauseForKedusha
