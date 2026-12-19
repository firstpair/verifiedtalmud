import VerifiedTalmud.Catalog
/-! 6a:1. Yes. Licking his field. -/
namespace Talmud.LickedHisPlowedField
open Catalog

def words : List String := ["לאתויי", "ליחכה", "נירו", "וסכסכה", "אבניו"]

abbrev include4167 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["לאתויי"]) ∧
    (include4167 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["ליחכה", "נירו", "וסכסכה", "אבניו"]) ∧
    (include4167 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LickedHisPlowedField
