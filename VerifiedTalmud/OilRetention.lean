import VerifiedTalmud.Catalog

namespace Talmud.OilRetention
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 1:3:3.
MODELING: Compare equal starting oil under rain. Use Yohanan’s identification of the named variety and Hanina’s contrast. Leaching modeled as a positive loss. -/

def comparison (p : Person) (initial : Nat) (stored : Nat) (other : Nat) (lost : Nat) := p=«rabbi-yochanan-b-napacha» ∧ stored=initial ∧ other+lost=initial ∧ lost>0

theorem oilGap (initial : Nat) (stored : Nat) (other : Nat) (lost : Nat) : comparison «rabbi-yochanan-b-napacha» initial stored other lost → stored-other=lost ∧ other<stored := by
  unfold comparison at *
  grind

theorem partialLoss (initial : Nat) (stored : Nat) (other : Nat) (lost : Nat) : comparison «rabbi-yochanan-b-napacha» initial stored other lost → (0<other ↔ lost<stored) := by
  unfold comparison at *
  grind

end Talmud.OilRetention
