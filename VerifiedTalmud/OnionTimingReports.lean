import VerifiedTalmud.Catalog

namespace Talmud.OnionTimingReports
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 6:3:3.
MODELING: Represent the two timings in Yohanan's name by first darkening and rooting. No biological order is assumed. Full tithing refers to the entire onion. -/

def dark (p : Person) (darkAt : Nat) (observed : Nat) := p=«rabbi-yochanan-b-napacha» ∧ darkAt≤observed

def root (p : Person) (rootAt : Nat) (observed : Nat) := p=«rabbi-yochanan-b-napacha» ∧ rootAt≤observed

theorem intervalOfDisagreement (darkAt : Nat) (rootAt : Nat) (observed : Nat) : ¬(dark «rabbi-yochanan-b-napacha» darkAt observed ↔ root «rabbi-yochanan-b-napacha» rootAt observed) ↔ (darkAt≤observed ∧ observed<rootAt) ∨ (rootAt≤observed ∧ observed<darkAt) := by
  unfold dark root at *
  grind

theorem recoveringEqualDates (darkAt : Nat) (rootAt : Nat) : (dark «rabbi-yochanan-b-napacha» darkAt darkAt ↔ root «rabbi-yochanan-b-napacha» rootAt darkAt) → (dark «rabbi-yochanan-b-napacha» darkAt rootAt ↔ root «rabbi-yochanan-b-napacha» rootAt rootAt) → darkAt=rootAt := by
  unfold dark root at *
  grind

end Talmud.OnionTimingReports
