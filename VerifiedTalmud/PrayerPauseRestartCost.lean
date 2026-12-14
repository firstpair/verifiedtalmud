import VerifiedTalmud.Catalog
/-! 23a:1. Use equal time units and a fixed recitation pace. Compare restarting after a full-length pause with always continuing from the interruption. With a pause exactly as long as a full recitation, the additional amount equals the completed portion. -/
namespace Talmud.PrayerPauseRestartCost
open Catalog

def words : List String := ["מר", "סבר", "אם", "שהה", "כדי", "לגמור", "את", "כולה", "חוזר", "לראש", "ומר", "סבר", "למקום", "שפסק"]

def cost (total finished pause : Nat) := if total ≤ pause then total else total - finished

theorem textualCase (t done p : Nat) :
    ((words.drop 2).take 8 = ["אם", "שהה", "כדי", "לגמור", "את", "כולה", "חוזר", "לראש"] ∧
     (words.drop 12).take 2 = ["למקום", "שפסק"]) ∧
    (done ≤ t → (cost t done p > t-done ↔ 0 < done ∧ t ≤ p)) := by
  refine ⟨by decide, ?_⟩
  unfold cost
  split <;> omega

theorem consequence (done t : Nat) :
    ((words.drop 8).take 2 = ["חוזר", "לראש"] ∧
     (words.drop 12).take 2 = ["למקום", "שפסק"]) ∧
    (done ≤ t → cost t done t - (t-done) = done) := by
  refine ⟨by decide, ?_⟩
  unfold cost
  split <;> omega

end Talmud.PrayerPauseRestartCost
