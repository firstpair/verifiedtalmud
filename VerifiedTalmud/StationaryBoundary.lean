import VerifiedTalmud.Catalog

namespace Talmud.StationaryBoundary
open Catalog

/- SOURCE: Chullin 43b:11.
MODELING: Consider the three described responses one at a time. In Shmuel's report the unchanged region is the gullet itself, whereas the correction reported by Rav Pappi calls it the entrance. Do not extrapolate beyond each description. -/

def firstView (p : Person) (widens : Prop) (stable : Prop) (entrance : Prop) := p=«shmuel-(amora)» ∧ (widens → entrance) ∧ (stable → ¬entrance)

def correction (p : Person) (stable : Prop) (contracts : Prop) (entrance : Prop) := p=«rav-pappi» ∧ (stable → entrance) ∧ (contracts → ¬entrance)

theorem conflictingMidpoint (widens : Prop) (stable : Prop) (contracts : Prop) (entrance : Prop) : stable → ¬(firstView «shmuel-(amora)» widens stable entrance ∧ correction «rav-pappi» stable contracts entrance) := by
  unfold firstView correction at *
  grind

theorem remainingConstraints (widens : Prop) (stable : Prop) (contracts : Prop) (entrance : Prop) : ¬stable → (firstView «shmuel-(amora)» widens stable entrance ∧ correction «rav-pappi» stable contracts entrance ↔ (widens → entrance) ∧ (contracts → ¬entrance)) := by
  unfold firstView correction at *
  grind

end Talmud.StationaryBoundary
