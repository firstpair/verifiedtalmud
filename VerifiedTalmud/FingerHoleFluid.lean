import VerifiedTalmud.Catalog

namespace Talmud.FingerHoleFluid
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 3:1:4.
MODELING: Zeira excludes both a dry recess and a full one. Amount in integer units, with the intermediate case modeled as positive but below capacity. -/

def intermediate (p : Person) (amount : Nat) (capacity : Nat) := p=«rav-zera» ∧ 0<amount ∧ amount<capacity

theorem roomForResidue (amount : Nat) (capacity : Nat) : (intermediate «rav-zera» amount capacity → 2≤capacity) ∧ (2≤capacity → intermediate «rav-zera» 1 capacity) := by
  unfold intermediate at *
  grind

theorem uniqueSmallResidue (amount : Nat) (capacity : Nat) : capacity=2 → (intermediate «rav-zera» amount capacity ↔ amount=1) := by
  unfold intermediate at *
  grind

end Talmud.FingerHoleFluid
