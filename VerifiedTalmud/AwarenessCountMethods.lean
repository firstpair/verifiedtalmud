import VerifiedTalmud.Catalog

namespace Talmud.AwarenessCountMethods
open Catalog

/- SOURCE: Shevuot 14b:8–10.
MODELING: Generalize the two temporal stages to any positive count. Rav Pappa merges impurity across the two objects while Abaye's objection counts it separately in each. -/

def pappa (p : Person) (stages : Nat) (merged : Nat) := p=«rav-pappa» ∧ merged=3*stages

def challenge (p : Person) (stages : Nat) (split : Nat) := p=abaye ∧ split=4*stages

theorem costOfSeparation (stages : Nat) (merged : Nat) (split : Nat) : pappa «rav-pappa» stages merged → challenge abaye stages split → split=merged+stages ∧ 4*merged=3*split := by
  unfold pappa challenge at *
  grind

theorem diagnosingThePair (stages : Nat) (merged : Nat) (split : Nat) : pappa «rav-pappa» stages merged → challenge abaye stages split → (split=merged+2 ↔ merged=6 ∧ split=8) := by
  unfold pappa challenge at *
  grind

end Talmud.AwarenessCountMethods
