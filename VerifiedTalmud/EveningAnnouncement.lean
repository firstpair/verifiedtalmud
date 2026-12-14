import VerifiedTalmud.Catalog

namespace Talmud.EveningAnnouncement
open Catalog
set_option autoImplicit false

def objection (p : Person) (f a g d : Prop) := p=«rabbi-ammi» ∧ ((f ∧ a → d) ∧ (g → d))

theorem both (f a g d : Prop) (x : objection «rabbi-ammi» f a g d) (k : ¬d) : ¬g ∧ (f → ¬a) := by
  unfold objection at *
  grind

theorem saturday (a g : Prop) : (objection «rabbi-ammi» False a g False ↔ ¬g) ∧ objection «rabbi-ammi» False a g True := by
  unfold objection at *
  grind

end Talmud.EveningAnnouncement
