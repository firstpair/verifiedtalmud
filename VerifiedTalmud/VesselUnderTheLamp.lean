import VerifiedTalmud.Catalog
/-! 47b:3. Allowed. Extinguishes. -/
namespace Talmud.VesselUnderTheLamp
open Catalog

def words : List String := ["מתני׳", "נותנין", "כלי", "תחת", "הנר", "לקבל", "ניצוצות", "ולא", "יתן", "לתוכו", "מים", "מפני", "שהוא", "מכבה:"]

abbrev water4000 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 6 = ["נותנין", "כלי", "תחת", "הנר", "לקבל", "ניצוצות"]) ∧
    (water4000 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 7 = ["ולא", "יתן", "לתוכו", "מים", "מפני", "שהוא", "מכבה:"]) ∧
    (water4000 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselUnderTheLamp
