import VerifiedTalmud.Catalog

namespace Talmud.OuterChamberLimit
open Catalog

/- SOURCE: Niddah 41b:11–12.
MODELING: Measure discrete positions inward. Rabbi Yohanan's endpoint admits two readings before the clarification assigning the boundary itself to the inside. Compare only the two readings of that endpoint. -/

def inclusive (p : Person) (position : Nat) (edge : Nat) := p=«rabbi-yochanan-b-napacha» ∧ position≤edge

def exclusive (p : Person) (position : Nat) (edge : Nat) := p=«rabbi-yochanan-b-napacha» ∧ position<edge

theorem disputedPoint (position : Nat) (edge : Nat) : inclusive «rabbi-yochanan-b-napacha» position edge ∧ ¬exclusive «rabbi-yochanan-b-napacha» position edge ↔ position=edge := by
  unfold inclusive exclusive at *
  grind

theorem finalExternalPosition (position : Nat) (edge : Nat) : exclusive «rabbi-yochanan-b-napacha» position edge → ¬exclusive «rabbi-yochanan-b-napacha» (position+1) edge → position+1=edge ∧ inclusive «rabbi-yochanan-b-napacha» (position+1) edge := by
  unfold inclusive exclusive at *
  grind

end Talmud.OuterChamberLimit
