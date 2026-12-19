import VerifiedTalmud.Catalog
/-! 13b:6. Version. Not harmed. -/
namespace Talmud.MadmanNotHarmed
open Catalog

def words : List String := ["ד\"א", "אין", "שוטה", "נפגע"]

abbrev harmed4534 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["ד\"א"]) ∧
    (harmed4534 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["אין", "שוטה", "נפגע"]) ∧
    (harmed4534 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MadmanNotHarmed
