import VerifiedTalmud.Catalog

namespace Talmud.JudgmentGroups
open Catalog

/- SOURCE: Sanhedrin 107b:18–19.
MODELING: Track standing in judgment for the two named groups independently of having a share in the world to come. -/

def first (sodom : Prop) (flood : Prop) := sodom ∧ ¬flood

def second (p : Person) (sodom : Prop) (flood : Prop) := p=«rabbi-nehemiyah» ∧ ¬sodom ∧ ¬flood

theorem sharedExclusion (sodom : Prop) (flood : Prop) : first sodom flood ∨ second «rabbi-nehemiyah» sodom flood ↔ ¬flood := by
  unfold first second at *
  grind

theorem discriminatingCase (sodom : Prop) (flood : Prop) : (first sodom flood ∨ second «rabbi-nehemiyah» sodom flood) → (second «rabbi-nehemiyah» sodom flood ↔ ¬sodom) ∧ (first sodom flood ↔ sodom) := by
  unfold first second at *
  grind

end Talmud.JudgmentGroups
