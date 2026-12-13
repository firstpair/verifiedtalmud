import VerifiedTalmud.Catalog

namespace Talmud.SpringReadings
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 14:3:4.
MODELING: Compare only the two kinds of proposed etymological support. Neither proves a vocalization by itself. -/

def reading (p : Person) (palms : Prop) := p=«rabbi-yonah» ∧ palms

def other (p : Person) (pierces : Prop) := p=«rabbi-yirmeyah» ∧ pierces

theorem uniqueGround (palms : Prop) (pierces : Prop) : palms → (reading «rabbi-yonah» palms ∧ ¬other «rabbi-yirmeyah» pierces ↔ ¬pierces) := by
  unfold reading other at *
  grind

theorem concurrentGrounds (palms : Prop) (pierces : Prop) : reading «rabbi-yonah» palms ∧ other «rabbi-yirmeyah» pierces ↔ ¬(¬palms ∨ ¬pierces) := by
  unfold reading other at *
  grind

end Talmud.SpringReadings
