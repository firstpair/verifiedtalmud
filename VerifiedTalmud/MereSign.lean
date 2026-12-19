import VerifiedTalmud.Catalog
/-! 67a:1. A sign. Merely. -/
namespace Talmud.MereSign
open Catalog

def words : List String := ["סימנא", "בעלמא:"]

abbrev sign3513 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["סימנא"]) ∧
    (sign3513 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["בעלמא:"]) ∧
    (sign3513 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MereSign
