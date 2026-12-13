import VerifiedTalmud.Catalog

namespace Talmud.TwoMessengers
open Catalog

/- SOURCE: Bava Metzia 86b:20.
MODELING: Use singular agency and two arrivals. Count separate tasks exhaustively and assign the remaining arrival to Lot’s rescue as proposed. -/

def mission (p : Person) (arrivals : Nat) (agents : Nat) (rescuers : Nat) := p=«lot» ∧ arrivals=2 ∧ agents=1 ∧ arrivals=agents+rescuers

theorem otherTask (arrivals : Nat) (agents : Nat) (rescuers : Nat) : mission «lot» arrivals agents rescuers → rescuers=1 ∧ agents< arrivals := by
  unfold mission at *
  grind

theorem alternativeAccounting (arrivals : Nat) (agents : Nat) (rescuers : Nat) : mission «lot» arrivals agents rescuers → ∀ rescueSlots : Nat, (arrivals=2+rescueSlots ↔ rescueSlots<rescuers) := by
  unfold mission at *
  grind

end Talmud.TwoMessengers
