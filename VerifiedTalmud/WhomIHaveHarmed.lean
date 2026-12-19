import VerifiedTalmud.Catalog
/-! 32a:1. A verse. Whom I have harmed. -/
namespace Talmud.WhomIHaveHarmed
open Catalog

def words : List String := ["דכתיב", "(מיכה", "ד,", "ו)", "ואשר", "הרעותי:"]

abbrev harmed3578 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["דכתיב"]) ∧
    (harmed3578 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["ואשר", "הרעותי:"]) ∧
    (harmed3578 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhomIHaveHarmed
