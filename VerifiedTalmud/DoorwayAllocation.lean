import VerifiedTalmud.Catalog

namespace Talmud.DoorwayAllocation
open Catalog

/- SOURCE: Bava Batra 11a:10–12.
MODELING: Rav Hisda assigns four cubits per doorway then divides the residue equally. Remainder measures each equal portion in a common allocation unit. -/

def divide (p : Person) (doorsA : Nat) (doorsB : Nat) (shareA : Nat) (shareB : Nat) (remainder : Nat) := p=«rav-chisda» ∧ shareA=4*doorsA+remainder ∧ shareB=4*doorsB+remainder

theorem doorAdvantage (doorsA : Nat) (doorsB : Nat) (shareA : Nat) (shareB : Nat) (remainder : Nat) : divide «rav-chisda» doorsA doorsB shareA shareB remainder → (doorsA=doorsB+1 ↔ shareA=shareB+4) := by
  unfold divide at *
  grind

theorem reconcilingMinimums (doorsA : Nat) (doorsB : Nat) (shareA : Nat) (shareB : Nat) (remainder : Nat) : divide «rav-chisda» doorsA doorsB shareA shareB remainder → doorsA=1 → doorsB=1 → (8≤shareA ∧ 8≤shareB ↔ 4≤remainder) := by
  unfold divide at *
  grind

end Talmud.DoorwayAllocation
