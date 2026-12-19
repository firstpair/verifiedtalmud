import VerifiedTalmud.Catalog
/-! 11a:5. Permitted. The flag says whether fledged; these are others. -/
namespace Talmud.FledgedBirdsAreOthers
open Catalog

def words : List String := ["ואם", "אין", "שם", "אלא", "הן", "הרי", "אלו", "מותרין:", "היכי", "דמי", "אילימא", "במפורחין", "איכא", "למימר", "הנך", "אזלו", "לעלמא", "והני", "אחריני", "נינהו"]

abbrev others3969 (fledged : Bool) : Bool := fledged

theorem textualCase  :
    ((words.drop 0).take 8 = ["ואם", "אין", "שם", "אלא", "הן", "הרי", "אלו", "מותרין:"]) ∧
    (others3969 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 8 = ["איכא", "למימר", "הנך", "אזלו", "לעלמא", "והני", "אחריני", "נינהו"]) ∧
    (others3969 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FledgedBirdsAreOthers
