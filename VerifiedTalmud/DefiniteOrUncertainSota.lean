import VerifiedTalmud.Catalog
/-! 11b:1. The flag says whether her infidelity is definite. An uncertain sota. -/
namespace Talmud.DefiniteOrUncertainSota
open Catalog

def words : List String := ["ולא", "מתייבמת", "[אמר", "לך", "רב]", "אמינא", "לך", "אנא", "סוטה", "ודאי", "ואמרת", "לי", "את", "סוטה", "ספק", "ומ\"ש", "סוטה", "ודאי", "(מ\"ט", "משום", "דכתיב", "בה", "טומאה"]

abbrev bondApplies3119 (definite : Bool) : Bool := !definite

theorem textualCase  :
    ((words.drop 5).take 5 = ["אמינא", "לך", "אנא", "סוטה", "ודאי"]) ∧
    (bondApplies3119 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["ואמרת", "לי", "את", "סוטה", "ספק"]) ∧
    (bondApplies3119 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DefiniteOrUncertainSota
