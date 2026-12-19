import VerifiedTalmud.Catalog
/-! 80b:1. Permitted. Asked. -/
namespace Talmud.BothCausesPermitted
open Catalog

def words : List String := ["אלא", "למ\"ד", "זה", "וזה", "גורם", "מותר", "מאי", "איכא", "למימר"]

abbrev asked4532 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אלא", "למ\"ד", "זה", "וזה", "גורם", "מותר"]) ∧
    (asked4532 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["מאי", "איכא", "למימר"]) ∧
    (asked4532 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothCausesPermitted
