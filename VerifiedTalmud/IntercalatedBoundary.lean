import VerifiedTalmud.Catalog

namespace Talmud.IntercalatedBoundary
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 1:2:7.
MODELING: Model only the calendar logic in Abun’s example. Boundary is the three-years-and-one-day mark before an intercalary extension, with no biological inference. -/

def earlier (p : Person) (elapsed : Nat) (boundary : Nat) (extensionDays : Nat) := p=«rabbi-abun-jerusalem» ∧ elapsed<boundary+extensionDays

theorem reclassification (elapsed : Nat) (boundary : Nat) (extensionDays : Nat) : boundary≤elapsed → (earlier «rabbi-abun-jerusalem» elapsed boundary extensionDays ↔ elapsed-boundary<extensionDays) := by
  unfold earlier at *
  grind

theorem thresholdDate (elapsed : Nat) (boundary : Nat) (extensionDays : Nat) : elapsed=boundary → (¬earlier «rabbi-abun-jerusalem» elapsed boundary 0 ∧ earlier «rabbi-abun-jerusalem» elapsed boundary extensionDays ↔ 0<extensionDays) := by
  unfold earlier at *
  grind

end Talmud.IntercalatedBoundary
