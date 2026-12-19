import VerifiedTalmud.Catalog
/-! 68b:14. Asked. Wet only. -/
namespace Talmud.SemenWetAndDry
open Catalog

def words : List String := ["ולטעמיך", "שכבת", "זרע", "תטמא", "לח", "ויבש", "אלמה", "תנן", "מטמאין", "לחין", "ואין", "מטמאין", "יבשין"]

abbrev dryImpure5090 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["ולטעמיך", "שכבת", "זרע", "תטמא", "לח", "ויבש"]) ∧
    (dryImpure5090 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["מטמאין", "לחין", "ואין", "מטמאין", "יבשין"]) ∧
    (dryImpure5090 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SemenWetAndDry
