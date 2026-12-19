import VerifiedTalmud.Catalog
/-! 14a:11. The flag says whether in a vessel. Measure. -/
namespace Talmud.SprinklingFromVessel
open Catalog

def words : List String := ["הניחא", "למ\"ד", "הזאה", "צריכה", "שיעור", "אלא", "למ\"ד", "הזאה", "אין", "צריכה", "שיעור", "מאי", "איכא", "למימר", "אפילו", "למ\"ד", "הזאה", "אין", "צריכא", "שיעור", "הני", "מילי", "אגבא", "דגברא", "אבל", "במנא", "צריכה", "שיעור", "דתנן", "כמה", "יהא", "בהן", "ויהא", "כדי", "הזאה", "כדי", "שיטבול"]

abbrev measure5184 (vessel : Bool) : Bool := vessel

theorem textualCase  :
    ((words.drop 20).take 4 = ["הני", "מילי", "אגבא", "דגברא"]) ∧
    (measure5184 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 4 = ["אבל", "במנא", "צריכה", "שיעור"]) ∧
    (measure5184 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SprinklingFromVessel
