import VerifiedTalmud.Catalog
/-! 16a:21. Set aside the alternative of inspection by lamplight. In the school of Shammai’s per-act count every additional act adds a pair of cloths. The school of Hillel requires a single pair for the whole night. Assume no cloths for an empty night. -/
namespace Talmud.InspectionClothsForOneNight
open Catalog

def words : List String := ["מתני׳", "בית", "שמאי", "אומרים", "צריכה", "ב'", "עדים", "על", "כל", "תשמיש", "ותשמיש", "או", "תשמש", "לאור", "הנר", "בית", "הלל", "אומרים", "דיה", "בשני", "עדים", "כל", "הלילה:"]

def cloths (perAct : Bool) (acts : Nat) :=
  if perAct then 2 * acts else if acts = 0 then 0 else 2

theorem textualCase (k : Nat) :
    ((words.drop 1).take 10 = ["בית", "שמאי", "אומרים", "צריכה", "ב'", "עדים", "על", "כל", "תשמיש", "ותשמיש"] ∧
     (words.drop 11).take 4 = ["או", "תשמש", "לאור", "הנר"]) ∧
    (cloths true (k+1) = cloths true k + 2) := by
  refine ⟨by decide, ?_⟩
  simp [cloths, Nat.mul_add]

theorem consequence (k : Nat) :
    ((words.drop 15).take 8 = ["בית", "הלל", "אומרים", "דיה", "בשני", "עדים", "כל", "הלילה:"]) ∧
    (cloths true k = cloths false k ↔ k ≤ 1) := by
  refine ⟨by decide, ?_⟩
  simp [cloths]
  split <;> omega

end Talmud.InspectionClothsForOneNight
