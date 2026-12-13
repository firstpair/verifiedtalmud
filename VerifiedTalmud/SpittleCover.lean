import VerifiedTalmud.Catalog

namespace Talmud.SpittleCover
open Catalog
set_option autoImplicit false

def covered (p : Person) (t h : Prop) := p=«rava» ∧ (t ∨ h)

theorem twoRoutes (t h : Prop) : (covered «rava» t h ∧ ¬covered «rava» False h) ↔ t ∧ ¬h := by
  unfold covered at *
  grind

theorem unsettled (t h : Prop) (x : ¬t) (y : ¬h) (s : Prop) : ¬covered «rava» t h ∧ ((s → covered «rava» t h) ↔ ¬s) := by
  unfold covered at *
  grind

end Talmud.SpittleCover
