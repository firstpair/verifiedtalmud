import VerifiedTalmud.Catalog

namespace Talmud.SalvagedWine
open Catalog
set_option autoImplicit false

def active (p : Person) (q u : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ q<u

theorem close (q u d : Nat) : (active «rabbi-yehoshua-b-hananyah» q u ∧ ¬active «rabbi-yehoshua-b-hananyah» (q+d) u) ↔ q<u ∧ u-q≤d := by
  unfold active at *
  grind

theorem separate (q u : Nat) : (active «rabbi-yehoshua-b-hananyah» q u ∧ ¬active «rabbi-eliezer-b-hyrcanus» q u) ↔ q<u := by
  have h : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  simp [active,h]

end Talmud.SalvagedWine
