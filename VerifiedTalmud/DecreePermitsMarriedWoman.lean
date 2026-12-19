import VerifiedTalmud.Catalog
/-! 73a:4. Asked. No. -/
namespace Talmud.DecreePermitsMarriedWoman
open Catalog

def words : List String := ["ומי", "איכא", "מידי", "דמדאורייתא", "לא", "הוי", "גיטא", "ומשום", "גזירה", "שרינן", "אשת", "איש", "לעלמא"]

abbrev permits3841 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 7 = ["ומי", "איכא", "מידי", "דמדאורייתא", "לא", "הוי", "גיטא"]) ∧
    (permits3841 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["ומשום", "גזירה", "שרינן", "אשת", "איש", "לעלמא"]) ∧
    (permits3841 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DecreePermitsMarriedWoman
