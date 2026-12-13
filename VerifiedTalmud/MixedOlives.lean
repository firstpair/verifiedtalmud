import VerifiedTalmud.Catalog

namespace Talmud.MixedOlives
open Catalog
set_option autoImplicit false

def group (p : Person) (a b v : Prop) := p=«rabbi-yonah» ∧ ((a → b) ∧ (v → a))

theorem dependency (a b v : Prop) (x : group «rabbi-yonah» a b v) (h : ¬b) : ¬a ∧ ¬v := by
  unfold group at *
  grind

theorem independence (a b v : Prop) (x : group «rabbi-yonah» a b v) : (v → b) ∧ group «rabbi-yonah» False True False := by
  unfold group at *
  grind

end Talmud.MixedOlives
