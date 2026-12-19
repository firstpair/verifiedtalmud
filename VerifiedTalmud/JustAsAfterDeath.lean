import VerifiedTalmud.Catalog
/-! 85b:1. Analogous. After death. -/
namespace Talmud.JustAsAfterDeath
open Catalog

def words : List String := ["מידי", "דהוה", "לאחר", "מיתה"]

abbrev analogous3560 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מידי", "דהוה"]) ∧
    (analogous3560 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["לאחר", "מיתה"]) ∧
    (analogous3560 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JustAsAfterDeath
