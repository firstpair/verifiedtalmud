import VerifiedTalmud.Catalog
/-! 27b:1. Therefore. Lamb. -/
namespace Talmud.ThisIsLamb
open Catalog

def words : List String := ["הוי", "אומר", "זה", "טלה"]

abbrev lamb5640 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["הוי", "אומר"]) ∧
    (lamb5640 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["זה", "טלה"]) ∧
    (lamb5640 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThisIsLamb
