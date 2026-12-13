import VerifiedTalmud.Catalog

namespace Talmud.AlternateConcerns
open Catalog
set_option autoImplicit false

def reason (p : Person) (a b : Prop) := p=«rava» ∧ (a ∨ b)

theorem common (a b : Prop) : (reason «rava» a b ∧ ¬(a ∧ b)) ↔ (a ↔ ¬b) := by
  unfold reason at *
  grind

theorem eliminate (a b : Prop) : (reason «rava» a b ∧ ¬ reason «rava» False b) ↔ a ∧ ¬b := by
  unfold reason at *
  grind

end Talmud.AlternateConcerns
