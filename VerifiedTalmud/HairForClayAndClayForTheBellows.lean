import VerifiedTalmud.Catalog
/-! 80b:1. Measure hair in fixed units with a positive minimum needed to reinforce clay. At that amount the measure is met, one unit below it is insufficient. The second measure concerns the bellows opening of a gold refiner’s crucible. Apply each threshold to its own material, with no conversion between their units. -/
namespace Talmud.HairForClayAndClayForTheBellows
open Catalog

def words : List String := ["ת\"ר", "המוציא", "שיער", "כדי", "לגבל", "בו", "את", "הטיט", "[טיט]", "לעשות", "פי", "כור", "של", "צורפי", "זהב:"]

abbrev enough856 (amount unit : Nat) := unit ≤ amount

theorem textualCase (hair : Nat) :
    ((words.drop 1).take 7 = ["המוציא", "שיער", "כדי", "לגבל", "בו", "את", "הטיט"]) ∧
    (0 < hair → enough856 hair hair ∧ ¬ enough856 (hair-1) hair) := by
  refine ⟨by decide, ?_⟩
  unfold enough856
  omega

theorem consequence (h hair c clay : Nat) :
    ((words.drop 8).take 7 = ["[טיט]", "לעשות", "פי", "כור", "של", "צורפי", "זהב:"]) ∧
    (h ≥ hair → c < clay → enough856 h hair ∧ ¬ enough856 c clay) := by
  refine ⟨by decide, ?_⟩
  unfold enough856
  omega

end Talmud.HairForClayAndClayForTheBellows
