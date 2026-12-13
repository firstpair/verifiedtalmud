import VerifiedTalmud.Catalog

namespace Talmud.LampSupervision
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:3:5.
MODELING: Shmuel’s pair can monitor each other. Restrict his permission to that stated case. Elazar’s prohibition extends even to many. -/

def pair (p : Person) (readers : Nat) (monitoring : Prop) := p=«shmuel-(amora)» ∧ readers=2 ∧ monitoring

def bar (p : Person) (readers : Nat) := p=«rabbi-elazar-b-pedat» ∧ readers≥1

theorem companionDifference (readers : Nat) (monitoring : Prop) : readers=1 → (pair «shmuel-(amora)» (readers+1) monitoring ∧ bar «rabbi-elazar-b-pedat» (readers+1) ↔ monitoring) := by
  unfold pair bar at *
  grind

theorem noNumericalEscape (readers : Nat) (extra : Nat) : bar «rabbi-elazar-b-pedat» readers → bar «rabbi-elazar-b-pedat» (readers+extra) := by
  unfold bar at *
  grind

end Talmud.LampSupervision
