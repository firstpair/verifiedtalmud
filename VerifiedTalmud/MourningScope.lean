import VerifiedTalmud.Catalog

namespace Talmud.MourningScope
open Catalog

/- SOURCE: Zevachim 101b:8–9.
MODELING: Keep only the mourning ground discussed for Nehemiah. The special occasion exception applies while evening alone does not release the regular offering. -/

def day (p : Person) (special : Prop) (evening : Prop) (blocked : Prop) := p=«rabbi-nehemiyah» ∧ (¬evening → (blocked ↔ ¬special))

def night (p : Person) (special : Prop) (evening : Prop) (blocked : Prop) := p=«rabbi-nehemiyah» ∧ (evening → (blocked ↔ ¬special))

theorem twoAnswersCombined (special : Prop) (evening : Prop) (blocked : Prop) : day «rabbi-nehemiyah» special evening blocked → night «rabbi-nehemiyah» special evening blocked → (blocked ↔ ¬special) := by
  unfold day night at *
  grind

theorem postponementCannotHelp (special : Prop) (evening : Prop) (blocked : Prop) : day «rabbi-nehemiyah» special evening blocked → ¬evening → blocked → ∀ b : Prop, night «rabbi-nehemiyah» special True b → b := by
  unfold day night at *
  grind

end Talmud.MourningScope
