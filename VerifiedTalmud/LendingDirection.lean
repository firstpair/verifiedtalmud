import VerifiedTalmud.Catalog

namespace Talmud.LendingDirection
open Catalog
set_option autoImplicit false

def direction (p : Person) (t b e : Prop) := p=«rava» ∧ ((t → ¬b) ∧ (b → e))

theorem pay (t b e : Prop) (h : direction «rava» t b e) (x : b) : e ∧ ¬t := by
  unfold direction at *
  grind

theorem redundancy (t b : Prop) (h : ¬t) : direction «rava» t b False ↔ ¬b := by
  unfold direction at *
  grind

end Talmud.LendingDirection
