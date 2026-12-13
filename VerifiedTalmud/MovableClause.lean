import VerifiedTalmud.Catalog

namespace Talmud.MovableClause
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 6:6:5.
MODELING: Compare Ammi’s ordinary reservation with Mana’s express language concerning lack of court enforcement. Distinguish the ordinary clause alone. -/

def simple (p : Person) (ordinary : Prop) (waiver : Prop) (recover : Prop) := p=«rabbi-ammi» ∧ (ordinary ∧ ¬waiver → ¬recover)

def express (waiver : Prop) (recover : Prop) := waiver → recover

theorem contractResult (ordinary : Prop) (waiver : Prop) (recover : Prop) : ordinary → (simple «rabbi-ammi» ordinary waiver recover ∧ express waiver recover ↔ (recover ↔ waiver)) := by
  unfold simple express at *
  grind

theorem overextension (ordinary : Prop) (waiver : Prop) (recover : Prop) : simple «rabbi-ammi» ordinary waiver recover ∧ express waiver recover ∧ ¬(ordinary → ¬recover) ↔ ordinary ∧ waiver ∧ recover := by
  unfold simple express at *
  grind

end Talmud.MovableClause
