import VerifiedTalmud.Catalog
/-! 26a:13. Without sanctification in a service vessel Rabbi Shimon accepts the handful and the first view rejects it. Two increments preserve the vessel test’s result. The combined predicate models just that case and does not classify other counts. -/
namespace Talmud.ServiceVesselAndTwoIncrements
open Catalog

def words : List String := ["מתני׳", "שלא", "בכלי", "שרת", "פסול", "ורבי", "שמעון", "מכשיר", "הקטיר", "קומצה", "פעמים", "כשרה:"]

abbrev vesselTest (shimon vessel : Bool) := shimon || vessel
abbrev accepted (shimon vessel : Bool) (burnings : Nat) := vesselTest shimon vessel && decide (burnings = 2)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 7 = ["שלא", "בכלי", "שרת", "פסול", "ורבי", "שמעון", "מכשיר"]) ∧
    (vesselTest true false = true ∧ vesselTest false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 4 = ["הקטיר", "קומצה", "פעמים", "כשרה:"]) ∧
    (accepted s v 2 = vesselTest s v) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

end Talmud.ServiceVesselAndTwoIncrements
