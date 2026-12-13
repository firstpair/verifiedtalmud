import VerifiedTalmud.Catalog

namespace Talmud.ReconsideredScope
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 1:2:4.
MODELING: Jonah limits the case to betrothal. Compare Yose's initial broader response with his reported change. The two stages are treated as alternatives. -/

def limited (p : Person) (betrothed : Prop) := p=«rabbi-yonah» ∧ betrothed

def initial (betrothed : Prop) (married : Prop) := betrothed ∨ married

theorem lostApplication (betrothed : Prop) (married : Prop) : initial betrothed married ∧ ¬limited «rabbi-yonah» betrothed ↔ married ∧ ¬betrothed := by
  unfold limited initial at *
  grind

theorem inconclusiveEvidence (betrothed : Prop) : betrothed → limited «rabbi-yonah» betrothed ∧ initial betrothed False ∧ initial betrothed True := by
  unfold limited initial at *
  grind

end Talmud.ReconsideredScope
