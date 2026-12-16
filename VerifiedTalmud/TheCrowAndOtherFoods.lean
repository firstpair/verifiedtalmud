import VerifiedTalmud.Catalog
/-! 10b:4. Under the first tanna the blood supplies the qualifying liquid. Food status is already present for ordinary food, so no new designation is needed. The crow lacks ordinary food status in the argument. After wetting, intent to eat is still necessary. -/
namespace Talmud.TheCrowAndOtherFoods
open Catalog

def words : List String := ["תנא", "קמא", "סבר", "דמו", "מכשיר", "לעלמא", "אבל", "לגופיה", "בעי", "מחשבה"]

abbrev ready144 (alreadyFood intended wetted : Bool) := (alreadyFood || intended) && wetted

theorem textualCase (i : Bool) :
    ((words.drop 0).take 6 = ["תנא", "קמא", "סבר", "דמו", "מכשיר", "לעלמא"]) ∧
    (ready144 true i true = true ∧ ready144 true i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 6).take 4 = ["אבל", "לגופיה", "בעי", "מחשבה"]) ∧
    (ready144 false i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheCrowAndOtherFoods
