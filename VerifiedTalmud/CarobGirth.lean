import VerifiedTalmud.Catalog

namespace Talmud.CarobGirth
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:8:7.
MODELING: Read Hanina’s failed encirclement as using both belts together. Use integral lengths and omit overlap. -/

def shortfall (son : Nat) (family : Nat) (girth : Nat) := son+family<girth

theorem individualShortfalls (son : Nat) (family : Nat) (girth : Nat) : shortfall son family girth → son<girth-family ∧ family<girth-son := by
  unfold shortfall at *
  grind

theorem halfwayBound (son : Nat) (family : Nat) (girth : Nat) : shortfall son family girth → 2*son≥girth → 2*family<girth := by
  unfold shortfall at *
  grind

end Talmud.CarobGirth
