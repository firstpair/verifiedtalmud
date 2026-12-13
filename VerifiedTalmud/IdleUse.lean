import VerifiedTalmud.Catalog

namespace Talmud.IdleUse
open Catalog
set_option autoImplicit false

def loss (p : Person) (o l a : Prop) := p=«rav» ∧ ((o ∧ l → a))

theorem reconcile (o l a : Prop) (x : loss «rav» o l a) (y : o) (z : ¬a) : ¬l := by
  unfold loss at *
  grind

theorem scope (o l : Prop) : (loss «rav» o l False ∧ loss «rav» o l True) ↔ ¬o ∨ ¬l := by
  unfold loss at *
  grind

end Talmud.IdleUse
