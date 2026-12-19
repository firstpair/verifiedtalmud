import VerifiedTalmud.Catalog
/-! 6b:9. Yes. Extended time. -/
namespace Talmud.ExtendedHerTime
open Catalog

def words : List String := ["לא", "צריכא", "דארווח", "לה", "זימנא:"]

abbrev needed5424 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["לא", "צריכא"]) ∧
    (needed5424 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["דארווח", "לה", "זימנא:"]) ∧
    (needed5424 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExtendedHerTime
