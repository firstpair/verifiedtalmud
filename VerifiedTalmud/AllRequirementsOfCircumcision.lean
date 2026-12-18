import VerifiedTalmud.Catalog
/-! 133b:1. The flag says whether something more is included. The Gemara asks. -/
namespace Talmud.AllRequirementsOfCircumcision
open Catalog

def words : List String := ["גמ׳", "מכדי", "קתני", "כולהו", "כל", "צורכי", "מילה", "לאתויי", "מאי"]

abbrev includes2640 (extra : Bool) : Bool := extra

theorem textualCase  :
    ((words.drop 1).take 3 = ["מכדי", "קתני", "כולהו"]) ∧
    (includes2640 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["כל", "צורכי", "מילה", "לאתויי", "מאי"]) ∧
    (includes2640 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllRequirementsOfCircumcision
