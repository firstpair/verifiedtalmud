import VerifiedTalmud.Catalog

namespace Talmud.DwellingDimensions
open Catalog
set_option autoImplicit false

def large (a b : Nat) := (4≤a ∧ 4≤b)

theorem extensionNeeded (a b k : Nat) : large (a+k) (b+k) ↔ max (4-a) (4-b)≤k := by
  unfold large at *
  grind

theorem area (k : Nat) : ¬large 2 (8+k) ∧ large 4 4 := by
  unfold large at *
  grind

end Talmud.DwellingDimensions
