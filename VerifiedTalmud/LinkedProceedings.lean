import VerifiedTalmud.Catalog

namespace Talmud.LinkedProceedings
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 4:4:8.
MODELING: Model the quoted alternatives for the panel hearing the monetary issue and the associated larger court. Test the division attributed to Zeira against the unified reading. No claim about the disputed attribution of the examples. -/

def splitCase (p : Person) (civil : Nat) (panel : Nat) := p=«rav-zera» ∧ civil=3 ∧ panel=23

def unified (p : Person) (civil : Nat) (panel : Nat) := p=«rabbi-abahu» ∧ civil=panel ∧ panel=23

theorem excessSeats (civil : Nat) (panel : Nat) : splitCase «rav-zera» civil panel → panel-civil=20 ∧ ¬unified «rabbi-abahu» civil panel := by
  unfold splitCase unified at *
  grind

theorem identifyingTheModel (civil : Nat) (panel : Nat) : splitCase «rav-zera» civil panel ∨ unified «rabbi-abahu» civil panel → (civil=panel ↔ unified «rabbi-abahu» civil panel) := by
  unfold splitCase unified at *
  grind

end Talmud.LinkedProceedings
