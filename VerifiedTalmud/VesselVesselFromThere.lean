import VerifiedTalmud.Catalog
/-! 64a:1. Analogy. There. -/
namespace Talmud.VesselVesselFromThere
open Catalog

def words : List String := ["כלי", "כלי", "מהתם:"]

abbrev derived4307 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["כלי", "כלי"]) ∧
    (derived4307 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["מהתם:"]) ∧
    (derived4307 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselVesselFromThere
