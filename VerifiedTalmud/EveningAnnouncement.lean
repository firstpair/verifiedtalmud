import VerifiedTalmud.Catalog

namespace Talmud.EveningAnnouncement
open Catalog
set_option autoImplicit false

def objection (p : Person) (f a g d : Prop) := p=«rebbi-immi» ∧ ((f ∧ a → d) ∧ (g → d))

theorem both (f a g d : Prop) (x : objection «rebbi-immi» f a g d) (k : ¬d) : ¬g ∧ (f → ¬a) := by
  unfold objection at *
  grind

theorem saturday (a g : Prop) : (objection «rebbi-immi» False a g False ↔ ¬g) ∧ objection «rebbi-immi» False a g True := by
  unfold objection at *
  grind

end Talmud.EveningAnnouncement
