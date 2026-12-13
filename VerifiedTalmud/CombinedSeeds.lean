import VerifiedTalmud.Catalog

namespace Talmud.CombinedSeeds
open Catalog
set_option autoImplicit false

def joint (p : Person) (w b g : Prop) := p=«rabbi-yoshiah» ∧ w ∧ b ∧ g

theorem extension (w b : Prop) : joint «rabbi-yoshiah» w b True ∧ ¬joint «rabbi-yoshiah» w b False ↔ w ∧ b := by
  unfold joint at *
  grind

theorem missing (w b g : Prop) (a : w) : ¬joint «rabbi-yoshiah» w b g ↔ ¬b ∨ ¬g := by
  unfold joint at *
  grind

end Talmud.CombinedSeeds
