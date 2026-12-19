import VerifiedTalmud.Catalog
/-! 110a:1. Disputed. Fixing in a vessel matters. -/
namespace Talmud.FixedVessel
open Catalog

def words : List String := ["במנא", "מר", "סבר", "קביעות", "מנא", "מילתא", "היא", "ומר", "סבר", "לאו", "מילתא", "היא"]

abbrev disputed3804 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["במנא"]) ∧
    (disputed3804 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 6 = ["מר", "סבר", "קביעות", "מנא", "מילתא", "היא"]) ∧
    (disputed3804 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FixedVessel
