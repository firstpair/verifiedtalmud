import VerifiedTalmud.Catalog

namespace Talmud.GavlaClusters
open Catalog

/- SOURCE: Ketubot 112a:4–5.
MODELING: Treat the visitors’ two size comparisons as measurements in common units for an illustrative inference, without attributing a cause. -/

def earlier (p : Person) (calf : Nat) (first : Nat) := p=«rabbi-yehoshua-b-levi» ∧ first=calf

def later (p : Person) (goat : Nat) (second : Nat) := p=«rabbi-chiyya» ∧ second=goat

theorem comparisonPremise (calf : Nat) (goat : Nat) (first : Nat) (second : Nat) : earlier «rabbi-yehoshua-b-levi» calf first → later «rabbi-chiyya» goat second → (second<first ↔ goat<calf) := by
  unfold earlier later at *
  grind

theorem excessLost (calf : Nat) (goat : Nat) (first : Nat) (second : Nat) : earlier «rabbi-yehoshua-b-levi» calf first → later «rabbi-chiyya» goat second → (second<first-second ↔ goat+goat<calf) := by
  unfold earlier later at *
  grind

end Talmud.GavlaClusters
