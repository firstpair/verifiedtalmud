import VerifiedTalmud.Catalog

namespace Talmud.RevivalParable
open Catalog

/- SOURCE: Sanhedrin 92b:4.
MODELING: Nehemiah’s exclusive reading versus the claim to descent. Literal descent from revived persons presupposes an actual revival. -/

def reading (p : Person) (literal : Prop) (parable : Prop) := p=«rabbi-nehemiyah» ∧ parable ∧ ¬literal

theorem descentObjection (literal : Prop) (parable : Prop) (descended : Prop) : reading «rabbi-nehemiyah» literal parable → (descended → literal) → ¬descended := by
  unfold reading at *
  grind

theorem pointOfConflict (literal : Prop) (parable : Prop) (descended : Prop) : descended → (descended → literal) → parable → ¬reading «rabbi-nehemiyah» literal parable ∧ (literal ∧ parable) := by
  unfold reading at *
  grind

end Talmud.RevivalParable
