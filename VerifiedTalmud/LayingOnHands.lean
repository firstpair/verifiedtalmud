import VerifiedTalmud.Catalog

namespace Talmud.LayingOnHands
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 1:8:3.
MODELING: Restrict candidates to elders, Aaron and an ordinary priest in Jeremiah’s final reading for the specified goats. Assume a rite requires a performer. -/

def coverage (elders : Prop) (aaron : Prop) (ordinary : Prop) (required : Prop) := required → elders ∨ aaron ∨ ordinary

def exclusions (elders : Prop) (aaron : Prop) := ¬elders ∧ ¬aaron

def answer (p : Person) (ordinary : Prop) := p=«rabbi-yirmeyah» ∧ ordinary

theorem residualCandidate (elders : Prop) (aaron : Prop) (ordinary : Prop) (required : Prop) : coverage elders aaron ordinary required → exclusions elders aaron → required → answer «rabbi-yirmeyah» ordinary := by
  unfold coverage exclusions answer at *
  grind

theorem omissionCost (elders : Prop) (aaron : Prop) (ordinary : Prop) (required : Prop) : coverage elders aaron ordinary required → required → ¬elders → ¬answer «rabbi-yirmeyah» ordinary → aaron := by
  unfold coverage answer at *
  grind

end Talmud.LayingOnHands
