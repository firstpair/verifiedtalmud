import VerifiedTalmud.Catalog
/-! 97b:14. Use integral quantities and hold the vessel subordinate. Loss of this ground does not decide other exemptions. Compare a secondary container with an independently significant one, using an amount one unit below the threshold. -/
namespace Talmud.VesselSecondaryToSubthresholdFood
open Catalog

def words : List String := ["המוציא", "אוכלין", "פחות", "מכשיעור", "בכלי", "פטור", "אף", "על", "הכלי", "מפני", "שהכלי", "טפל", "לו"]

abbrev cargoExempt (amount measure : Nat) (secondary : Bool) := amount < measure ∧ secondary = true

theorem textualCase (a m : Nat) :
    ((words.drop 0).take 9 = ["המוציא", "אוכלין", "פחות", "מכשיעור", "בכלי", "פטור", "אף", "על", "הכלי"]) ∧
    (cargoExempt a m true ∧ ¬ cargoExempt (a+1) m true ↔ a+1 = m) := by
  refine ⟨by decide, ?_⟩
  simp [cargoExempt] <;> omega

theorem consequence (n : Nat) :
    ((words.drop 5).take 8 = ["פטור", "אף", "על", "הכלי", "מפני", "שהכלי", "טפל", "לו"]) ∧
    (cargoExempt n (n+1) true ∧ ¬ cargoExempt n (n+1) false) := by
  refine ⟨by decide, ?_⟩
  simp [cargoExempt]

end Talmud.VesselSecondaryToSubthresholdFood
